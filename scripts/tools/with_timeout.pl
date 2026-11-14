#!/usr/bin/env perl
# with_timeout.pl SECS CMD [ARGS...] -- run CMD with a wall-clock limit, and
# on expiry stop CMD's WHOLE process group, not just CMD (C-204).
#
# Why not `perl -e 'alarm shift; exec @ARGV' SECS CMD` (the idiom this
# project used): exec keeps the alarm, so SIGALRM reaches CMD alone. Anything
# CMD started keeps running. Measured 2026-11-09: after two timed-out
# `dune build @fmt` runs, an ocamlformat with ppid 1 was still formatting a
# 7.5 MB file in the removed worktree's _build, at load 100.
#
# This wrapper forks; the child makes itself a process-group leader and execs
# CMD, so CMD and everything it starts share that group (a descendant that
# calls setsid itself escapes, as it would any group signal). On expiry it
# sends SIGINT to the group, then SIGTERM after GRACE seconds and SIGKILL
# after twice GRACE, and exits 124 (GNU timeout's code). A SIGINT, SIGTERM or
# SIGHUP sent to the wrapper is passed on to the group. Otherwise it exits
# with CMD's status (128+N if CMD died of signal N).
#
# Env: WITH_TIMEOUT_GRACE  seconds between escalations (default 30).
# check_gate_selftests.py handles SIGINT/SIGTERM/SIGHUP/SIGALRM by removing
# its lock and isolated copies; run it under this wrapper locally.
use strict;
use warnings;
use POSIX qw(:sys_wait_h setpgid);

die "usage: with_timeout.pl SECS CMD [ARGS...]\n" unless @ARGV >= 2;
my $secs = shift @ARGV;
die "with_timeout.pl: SECS must be a positive integer\n"
    unless $secs =~ /^[1-9][0-9]*$/;
my $grace = $ENV{WITH_TIMEOUT_GRACE} // 30;
die "with_timeout.pl: WITH_TIMEOUT_GRACE must be a positive integer\n"
    unless $grace =~ /^[1-9][0-9]*$/;

my $pid = fork();
die "with_timeout.pl: fork failed: $!\n" unless defined $pid;
if ($pid == 0) {
    setpgid(0, 0) or die "with_timeout.pl: setpgid failed: $!\n";
    exec { $ARGV[0] } @ARGV or die "with_timeout.pl: exec $ARGV[0] failed: $!\n";
}
setpgid($pid, $pid);    # also from the parent, so no signal can beat it

my $status;
my $reap = sub {
    my $r = waitpid($pid, WNOHANG);
    $status = $? if $r == $pid;
    return $r == $pid;
};
for my $sig (qw(INT TERM HUP)) {
    $SIG{$sig} = sub { kill $sig, -$pid; };
}
my $deadline = time + $secs;
until ($reap->()) {
    if (time >= $deadline) {
        print STDERR "with_timeout.pl: $secs s elapsed: SIGINT to process group $pid\n";
        for my $step ([INT => $grace], [TERM => $grace], [KILL => 0]) {
            my ($sig, $wait) = @$step;
            kill $sig, -$pid;
            my $until = time + $wait;
            while (time < $until) {
                last if $reap->();
                select(undef, undef, undef, 0.2);
            }
            last if defined $status;
            print STDERR "with_timeout.pl: group $pid still running: SIG$sig did not stop it\n"
                if $sig ne 'KILL';
        }
        $reap->() or waitpid($pid, 0);
        # The leader is gone; sweep what is left of its group.
        kill 'KILL', -$pid;
        exit 124;
    }
    select(undef, undef, undef, 0.2);
}
exit(WIFEXITED($status) ? WEXITSTATUS($status) : 128 + WTERMSIG($status));
