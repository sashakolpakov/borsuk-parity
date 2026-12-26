"""Verify the small-radius extension given Xiang's unpacked release."""
import gzip
import hashlib
import os
from pathlib import Path
from subprocess import run
import argparse
from tempfile import TemporaryDirectory


def read_checked(path, digest):
    if path.name == 'small.tree' and not path.exists():
        data = gzip.decompress(path.with_suffix('.tree.gz').read_bytes())
    else:
        data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected input file {path}")
    return data.decode()


def tree(source, numerator):
    rows = source.splitlines()
    parents = {}

    def visit(i, parent):
        parents[i] = parent
        if rows[i].startswith("S "):
            return visit(visit(i + 1, i), i)
        return i + 1

    if visit(1, 0) != len(rows):
        raise ValueError("Unexpected tree shape")
    remove = set()
    for i in (
        30504, 33911, 33926, 33933, 141002, 141007, 141008,
        145328, 145337, 145341, 145345, 145360, 145367, 145371,
        145521, 178167, 178171, 178172, 178173, 178187, 178191,
        178192, 178193, 178502, 178504, 178508, 178509, 178526,
        178528, 178532, 178533,
    ):
        if rows[i] != 'I':
            raise ValueError(i)
        remove.update([i, parents[i]])
    for i in (178110, 178475):
        if rows[i] != 'S 0 1 445897':
            raise ValueError(i)
        rows[i] = 'S 0 1 447000'
    rows[0] = rows[0].replace("30922 100000 ", f"{numerator} 10000000 ")
    rows[0] = rows[0].replace("178617", "178555")
    return ''.join(row + '\n' for i, row in enumerate(rows) if i not in remove)


def verifier(source, numerator, elementary):
    def replace(old, new):
        nonlocal source
        if source.count(old) != 1:
            raise ValueError(old)
        source = source.replace(old, new)

    replace("C.rn=rn; C.rd=rd;", """
    if (rn!=3092203 || rd!=10000000 || h0!=13962 || be!=11200 ||
        de!=2762 || qa!=100000 || a2!=17500 || b!=150000)
        fail("wrong header");
    C.rn=rn; C.rd=rd;""")
    replace("t3 * t3 - BOX_U2)", "t3 * t3 - BOX_U2 + 660000000)")
    replace("for (int k = 0; k < 4; k++) verify_3d(C, b[k]", """
        s128 add=(660*(s128)l1+330*(s128)l2+330*(s128)l3)/CERT_D;
        if (l1 < 10000) {
            mv[0]+=add/6; mv[1]+=add/6;
            mv[2]+=add/3; mv[3]+=add/3;
        } else {
            mv[0]+=add*4/10; mv[1]+=add*4/10;
            mv[2]+=add/10;   mv[3]+=add/10;
        }
        if (!((s128)mv[0]+mv[1]+mv[2]+mv[3]+ct < add)) fail("sum too large");
        for (int k = 0; k < 4; k++) verify_3d(C, b[k]""")
    replace("/* Build S_int", """
static int subdivide_d(const Ctx *C,B3 x,B3 y,int depth){
    if (check_d13(C,x,y)) return 1;
    if (depth>18) return 0;
    E3 xx=eval3(C,x),yy=eval3(C,y);
    if (!xx.feas || !yy.feas) return 1;
    B3 l,r;
    if (depth%2==0) {
        bisect3(xx.b,&l,&r);
        return subdivide_d(C,l,yy.b,depth+1) && subdivide_d(C,r,yy.b,depth+1);
    }
    bisect3(yy.b,&l,&r);
    return subdivide_d(C,xx.b,l,depth+1) && subdivide_d(C,xx.b,r,depth+1);
}
/* Build S_int""")
    replace("if (!check_d13(C, b[0], b[1]))", "if (!subdivide_d(C,b[0],b[1],0))")
    # Faster exact square root for the common case, using integer Newton steps.
    replace("    u128 un = (u128)n;", """
    if (n < ((s128)1 << 61)) {
        uint64_t a=(uint64_t)n;
        int bits=64-__builtin_clzll(a);
        uint64_t x=1ULL<<((bits+1)/2);
        for (;;) {
            uint64_t y=(x+a/x)/2;
            if (y>=x) break;
            x=y;
        }
        if (x*x>a || (x+1)*(x+1)<=a) fail("integer root");
        return x;
    }
    u128 un = (u128)n;""")
    replace('rn!=3092203', f'rn!={numerator}')
    if elementary:
        replace('BOX_U2 + 660000000)', 'BOX_U2 + 180000000)')
        replace('660*(s128)l1+330*(s128)l2+330*(s128)l3',
                '180*(s128)l1+90*(s128)l2+90*(s128)l3')
        replace('if (l1 < 10000)', 'if (0)')
        return source
    replace("static void verify_outer(", """
static s128 excess = 0;
static void verify_outer(""")
    replace("tb * tb - BOX_U2)", "tb * tb - BOX_U2 - excess)")
    replace("verify_outer(&C, rp, rp, 0);", """
    verify_outer(&C,rp,rp,0);
    uint64_t a=g_out;
    excess = 5900000000000LL;
    C.k_out_lo = 900000000000LL; C.l_out_hi = 430000000000LL;
    verify_outer(&C,rp,rp,0);
    uint64_t bcount=g_out;
    C.k_out_lo = 836000000000LL; C.l_out_hi = 42000000000LL;
    verify_outer(&C,rp,rp,0);
    printf("outer %llu, robust %llu and %llu\\n", (unsigned long long)a,
           (unsigned long long)(bcount-a),(unsigned long long)(g_out-bcount));""")
    return source


def main(root, elementary):
    numerator = 3092201 if elementary else 3092204
    source = read_checked(root / 'verification/pullagurla/cleanroom_verify_cert_c99.c',
                          '10d391bab797ca44435f28fdfc77afb0192cbf432630aebdb6abdc830265cd68')
    data = read_checked(root / 'certificates/small.tree',
                        '148010071fa3218f843d618617a2c024aba1a72fdbec5f9442250b23dc01bee7')
    with TemporaryDirectory(dir=Path(__file__).resolve().parent) as tmp:
        folder = Path(tmp)
        (folder / 'new.c').write_text(verifier(source, numerator, elementary))
        (folder / 'new.tree').write_text(tree(data, numerator))
        run([os.environ.get('CC', 'clang'), '-O3', '-ftrapv', '-std=c99', 'new.c',
             '-o', 'check'], cwd=folder, check=True)
        run(['./check', 'new.tree'], cwd=folder, check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path, nargs='?', default=Path(__file__).resolve().parent, help="Xiang v1.0.0 unpacked root")
    parser.add_argument('--elementary', action='store_true',
                        help="Use the weaker threshold without the sphere argument")
    args = parser.parse_args()
    main(args.root, args.elementary)
