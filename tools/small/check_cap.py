"""Rational checks of the signed-axis saving in all dimensions n ≥ 10."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import prod
def check(k, a, h, p, b, c, verbose=False):
    two = [1,1]+[0]*(k-2)
    uniform = [1]*k
    neg = [-1]+[1]*(k-1)
    def high(u):
        return [u]+[1]*(k-1)
    def highneg(u):
        return [u,-1]+[1]*(k-2)
    # Metrics in these coordinates are 2 t t' + ordinary dot product in z.
    A = [(-a,uniform),(-1,two),(-h,high(p))]
    P = [(1,[0]*k),(Q(1,2),[1]+[0]*(k-1)),(0,two),(0,uniform),(0,high(c)),
         (1,neg),(1,highneg(b))]
    M = [(-a,neg),(-1,two),(-h,highneg(p)),(0,two),(0,neg),(0,highneg(c)),
         (1,uniform),(1,high(b))]
    Z = [(-1,two),(0,two),(Q(1,2),[1]+[0]*(k-1)),(-h,high(p)),(0,high(c)),(1,highneg(b))]
    # On a spin face, the fixed signs have been reflected out.
    def ordinary(x,y):
        return sum(i*j for i,j in zip(sorted(x),sorted(y,reverse=True)))
    def signed(x,y):
        u=sorted(map(abs,x),reverse=True)
        v=sorted(map(abs,y),reverse=True)
        total=-sum(i*j for i,j in zip(u,v))
        if prod(x+y)*((-1)**len(x))<0:
            total+=2*u[-1]*v[-1]
        return total
    def minimum(kind,r,s):
        t,x=r
        w,y=s
        if kind=='A':
            z=signed(x,y)
        elif kind=='Z':
            z=x[0]*y[0]+signed(x[1:],y[1:])
        else:
            z=ordinary(x,y)
        return Q(2)*t*w+z
    results={}
    for kind, rows in zip('APMZ',[A,P,M,Z]):
        results[kind]=[minimum(kind,r,s) for r,s in combinations_with_replacement(rows,2)]
        if verbose: print(kind, min(results[kind]), ','.join(map(str,results[kind])))
    return results

def evaluate(k):
    a = Q(k - 1, 4)
    h = Q(k - 3, 2)
    p = Q(2*k - 5, 4)
    b = Q(k - 1, 2)
    return check(k, a, h, p, b, p)


def verify():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    # Fix parity. In every pair the locations of the exceptional entries
    # after sorting are fixed from k=9 onward, and each exceptional entry
    # is affine in k. All repeated entries are constant (zero or one).
    # Hence every minimum is a quadratic or lower degree polynomial.
    for initial in (9, 10):
        data = [evaluate(initial + 2*i) for i in range(4)]
        pairs = 0
        for group in data[0]:
            for u, v, w, t in zip(*(d[group] for d in data)):
                # The polynomial is u + linear*i + quadratic*i**2.
                quadratic = (w - 2*v + u) / 2
                linear = v - u - quadratic
                assert u >= 0 and linear >= 0 and quadratic >= 0
                assert t == u + 3*linear + 9*quadratic
                pairs += 1
        assert pairs == 91
        print(f"PASS {pairs} generator products at k = {initial} + 2i for all i ≥ 0")


if __name__ == "__main__":
    verify()
