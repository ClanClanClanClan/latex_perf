/* What avlstuff.c and extxnoverd (pdftexdir/utils.c) need of pdfTeX's headers, and nothing
   else, so that ref.c can include the original files unchanged. Types and macros as in web2c's
   config.h, ptexlib.h and ptexmac.h of the pinned source. */
#ifndef UNIT_PTEXLIB_H
#define UNIT_PTEXLIB_H
#include <assert.h>
#include <float.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef int integer;
typedef int scaled;
typedef int boolean;
typedef int strnumber;
typedef int poolpointer;
typedef unsigned char packedASCIIcode;
typedef int internalfontnumber;
typedef struct { integer int0, int1; } objentry;
#define pdfobjtypemax 10
#define maxinteger 0x7FFFFFFF
#define cmp_return(a, b) if (a > b) return 1; if (a < b) return -1
#define xfree(p) do { if (p != NULL) free(p); p = NULL; } while (0)
#define xtalloc(n, t) ((t *) xmalloc((n) * sizeof(t)))
extern void *xmalloc(size_t);
extern void pdftex_fail(const char *, ...);
extern void pdftex_warn(const char *, ...);
extern objentry *objtab;
extern poolpointer *strstart;
extern packedASCIIcode *strpool;
#endif
