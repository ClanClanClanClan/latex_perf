/* The original C functions behind the commands of cases.py (standard input), one answer per
   line on standard output: the reference side of the direct tests (README.md).
     S HEX        a new string of the string pool (its number: the next one, from 0)
     P T KEY OBJ  avlputobj: objtab[OBJ].int0 = KEY, then avlputobj(OBJ, T)
     F T I B      avlfindobj(T, I, B)
     D T          the tree T, node by node from the root: (key obj balance left right)
     X A N D      extxnoverd(A, N, D), or "warn" if it calls pdftex_warn
     Z BITS       zround of the double with these 64 bits (16 hexadecimal digits)
   avl.c, avlstuff.c, zround.c and extxnoverd's text come from the pinned source tree (run.sh). */
#include "ptexlib.h"
#include "avlstuff.c"
#include "extxnoverd.inc"
#include "zround.c"
static objentry tab[1000001];
objentry *objtab = tab;
static poolpointer st[200001];
poolpointer *strstart = st;
static packedASCIIcode pool[10000000];
packedASCIIcode *strpool = pool;
static int warned, nstr;
void *xmalloc(size_t n) { void *p = malloc(n); if (!p) abort(); return p; }
void pdftex_fail(const char *f, ...) { printf("fail %s\n", f); exit(1); }
void pdftex_warn(const char *f, ...) { warned = 1; }
static void dump(const struct avl_node *n)
{
    if (n == NULL) { printf(" ."); return; }
    printf(" (%d %d %d", ((oentry *) n->avl_data)->int0, ((oentry *) n->avl_data)->objptr, n->avl_balance);
    dump(n->avl_link[0]); dump(n->avl_link[1]); printf(")");
}
int main(void)
{
    static char line[300000]; int a, b, c; unsigned long long u;
    while (fgets(line, sizeof line, stdin)) {
        switch (line[0]) {
        case 'S': { char *p = line + 2; int k = strstart[nstr];
                    while (sscanf(p, "%2x", &a) == 1 && *p != '\n') { pool[k++] = (packedASCIIcode) a; p += 2; }
                    strstart[++nstr] = k; printf("%d\n", nstr - 1); break; }
        case 'P': sscanf(line + 2, "%d %d %d", &a, &b, &c); objtab[c].int0 = b; avlputobj(c, a); printf("put\n"); break;
        case 'F': sscanf(line + 2, "%d %d %d", &a, &b, &c); printf("%d\n", avlfindobj(a, b, c)); break;
        case 'D': sscanf(line + 2, "%d", &a); dump(PdfObjTree[a] ? PdfObjTree[a]->avl_root : NULL); printf("\n"); break;
        case 'X': sscanf(line + 2, "%d %d %d", &a, &b, &c); warned = 0; a = extxnoverd(a, b, c);
                  if (warned) printf("warn\n"); else printf("%d\n", a); break;
        case 'Z': { double r; sscanf(line + 2, "%llx", &u); memcpy(&r, &u, 8); printf("%d\n", zround(r)); break; }
        default: printf("bad line\n"); return 1;
        }
    }
    return 0;
}
