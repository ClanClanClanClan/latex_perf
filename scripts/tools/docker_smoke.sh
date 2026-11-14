#!/usr/bin/env bash
# docker_smoke.sh IMAGE — assert that a built LaTeX Perfectionist image RUNS.
#
# Why this exists: the published ghcr.io/.../latex_perf:v27.1.63 image shipped
# a validators_cli that exits 2 (Rule_contracts_missing) on EVERY input,
# because the Dockerfile never copied specs/rules/rule_contracts.json. Nothing
# ran the image before it was pushed. docker-push.yml now runs this script
# between the build and the push; a non-zero exit blocks the push.
#
# Each check pins an exit code AND a content property, so neither a crash
# (rc 2) nor a silently degraded run (rc 0, empty output) passes:
#   1. lint a small real article        -> rc 0, >=1 finding row, TYPO-005 row
#   2. --compile-check the same article -> rc 0, a READY row
#   3. --compile-check a failing doc    -> rc 1, NOT-READY + the T2 reason
#   4. --explain TYPO-005               -> rc 0, catalogue message (rules_v3.yaml)
#                                          and the curated remediation
#                                          (rule_remediation.yaml), not the
#                                          generic fallback
#   5. the entrypoint (REST), default   -> HTTP 200 on POST /tokenize, then 10
#      pool and a two-worker pool          more in a row, then 4 clients x 5
#                                          concurrently; macro catalogue loaded
#   6. README.md's Docker quick-start   -> run exactly as documented (image
#      (readme_docker_smoke.sh)            swapped for IMAGE): exits, rc 0,
#                                          finding rows, TYPO-005 (C-175)
#
# Usage: scripts/tools/docker_smoke.sh ghcr.io/clanclanclanclan/latex_perf:vX
#        (DOCKER_SMOKE_PLATFORM=linux/amd64 to run an amd64 image elsewhere)
set -u

IMAGE="${1:?usage: docker_smoke.sh IMAGE}"
HERE="$(cd "$(dirname "$0")" && pwd)"
FIX="${HERE}/docker_smoke"
PLATFORM_ARGS=()
if [ -n "${DOCKER_SMOKE_PLATFORM:-}" ]; then
  PLATFORM_ARGS=(--platform "${DOCKER_SMOKE_PLATFORM}")
fi
OUT="$(mktemp -d)"
trap 'rm -rf "${OUT}"' EXIT
FAILS=0

# run NAME ENTRYPOINT ARGS... : stdout+stderr -> $OUT/NAME.out, rc -> $OUT/NAME.rc
run() {
  local name="$1" entry="$2"; shift 2
  docker run --rm ${PLATFORM_ARGS[@]+"${PLATFORM_ARGS[@]}"} --network none \
    -v "${FIX}:/work:ro" -w /work --entrypoint "${entry}" \
    "${IMAGE}" "$@" > "${OUT}/${name}.out" 2>&1
  echo $? > "${OUT}/${name}.rc"
}

fail() { echo "SMOKE FAIL [$1]: $2"; echo "---- output ----"; cat "${OUT}/$1.out"; echo "----------------"; FAILS=$((FAILS + 1)); }
rc_is() { [ "$(cat "${OUT}/$1.rc")" = "$2" ] || { fail "$1" "exit code $(cat "${OUT}/$1.rc"), expected $2"; return 1; }; }
has() { grep -qE -- "$2" "${OUT}/$1.out" || { fail "$1" "no line matching /$2/"; return 1; }; }
lacks() { ! grep -qE -- "$2" "${OUT}/$1.out" || { fail "$1" "unexpected line matching /$2/"; return 1; }; }

# 1. lint
run lint validators_cli article.tex
rc_is lint 0 && has lint $'^[A-Z]+-[0-9]+\t(error|warning|info)\t' \
  && has lint $'^TYPO-005\t' && lacks lint 'Fatal error|Rule_contracts_missing'

# 2. compile-check, compiling document
run ready validators_cli --compile-check article.tex
rc_is ready 0 && has ready $'^READY\t' && lacks ready 'NOT-READY'

# 3. compile-check, failing document
run notready validators_cli --compile-check missing_input.tex
rc_is notready 1 && has notready $'^NOT-READY\t' \
  && has notready 'T2 project not closed: missing file'

# 4. explain: catalogue + remediation data present
run explain validators_cli --explain TYPO-005
rc_is explain 0 && has explain 'message: +Ellipsis' \
  && has explain 'remediation: ' \
  && lacks explain 'remediation: +No auto-fix is available'

# 5. The entrypoint (lp-serve: main_service + REST) answers POST /tokenize
#    with HTTP 200 — once to come up (up to 20 attempts), then SEQ more times
#    in a row, then CONC_CLIENTS concurrent clients x CONC_EACH requests, all
#    200 — and loaded the macro catalogue. Run twice: the image default, and a
#    two-worker pool (L0_POOL_CORES=0,1).
#    The two-worker run is what catches OPEN-125: forked workers inherited the
#    parent's end of earlier workers' sockets, so retiring a worker hung the
#    request that retired it, and a units bug retired a worker after every
#    request — with two workers about one request in three got no response.
#    The concurrent part catches the unserialised broker (concurrent calls
#    decoded each other's frames).
#    The status line is read with bash's `read -t`: a `timeout head`/`cat`
#    reader loses its buffered output when it is killed, because the server
#    keeps the connection open after answering.
SEQ=10
CONC_CLIENTS=4
CONC_EACH=5
BODY='{"latex":"\\documentclass{article}\\begin{document}Hello $x^2$\\end{document}"}'
post() {  # post CID : print the HTTP status line of one POST /tokenize
  docker exec -e BODY="${BODY}" "$1" bash -c '
      exec 3<>/dev/tcp/127.0.0.1/8080 || exit 1
      printf "POST /tokenize HTTP/1.1\r\nHost: localhost\r\nContent-Type: application/json\r\nContent-Length: %d\r\nConnection: close\r\n\r\n%s" "${#BODY}" "${BODY}" >&3
      IFS= read -r -t 20 line <&3 && printf "%s\n" "${line%$(printf "\r")}"' 2>&1
}
rest_check() {  # rest_check NAME [docker run -e ...]
  local name="$1"; shift
  local cid up=0 ok=0 cok=0 i j
  cid="$(docker run -d ${PLATFORM_ARGS[@]+"${PLATFORM_ARGS[@]}"} --network none "$@" "${IMAGE}")"
  : > "${OUT}/${name}.out"; echo 1 > "${OUT}/${name}.rc"
  for _ in $(seq 1 30); do
    docker logs "${cid}" 2>&1 | grep -q 'REST API Server listening' && break
    sleep 2
  done
  for _ in $(seq 1 20); do
    if post "${cid}" | tee -a "${OUT}/${name}.out" | grep -q '^HTTP/1\.[01] 200'; then up=1; break; fi
    sleep 2
  done
  if [ "${up}" -eq 1 ]; then
    for _ in $(seq 1 "${SEQ}"); do
      post "${cid}" | tee -a "${OUT}/${name}.out" | grep -q '^HTTP/1\.[01] 200' && ok=$((ok + 1))
    done
    for i in $(seq 1 "${CONC_CLIENTS}"); do
      ( for j in $(seq 1 "${CONC_EACH}"); do post "${cid}"; done ) \
        > "${OUT}/${name}.conc${i}" 2>&1 &
    done
    wait
    for i in $(seq 1 "${CONC_CLIENTS}"); do
      cat "${OUT}/${name}.conc${i}" >> "${OUT}/${name}.out"
      cok=$((cok + $(grep -c '^HTTP/1\.[01] 200' "${OUT}/${name}.conc${i}")))
    done
  fi
  echo "${name}: up=${up}, ${ok}/${SEQ} consecutive and ${cok}/$((CONC_CLIENTS * CONC_EACH)) concurrent requests answered 200" >> "${OUT}/${name}.out"
  [ "${up}" -eq 1 ] && [ "${ok}" -eq "${SEQ}" ] \
    && [ "${cok}" -eq $((CONC_CLIENTS * CONC_EACH)) ] && echo 0 > "${OUT}/${name}.rc"
  docker logs "${cid}" >> "${OUT}/${name}.out" 2>&1
  docker rm -f "${cid}" > /dev/null 2>&1
  rc_is "${name}" 0 && has "${name}" '^HTTP/1\.[01] 200' \
    && has "${name}" 'Loaded macro catalogue: [1-9][0-9]* symbols'
}
rest_check rest
rest_check rest2w -e L0_POOL_CORES=0,1

# 6. The README's quick-start command, exactly as documented (C-175).
bash "${HERE}/readme_docker_smoke.sh" "${IMAGE}" > "${OUT}/readme.out" 2>&1
echo $? > "${OUT}/readme.rc"
rc_is readme 0 && has readme '^README DOCKER SMOKE: passed'

for n in lint ready notready explain rest rest2w readme; do
  echo "smoke ${n}: rc=$(cat "${OUT}/${n}.rc") lines=$(wc -l < "${OUT}/${n}.out" | tr -d ' ')"
done
if [ "${FAILS}" -ne 0 ]; then
  echo "DOCKER SMOKE: ${FAILS} check(s) FAILED for ${IMAGE}"
  exit 1
fi
echo "DOCKER SMOKE: all checks passed for ${IMAGE}"
