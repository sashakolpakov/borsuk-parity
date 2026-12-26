"""Integer certificate for the chord bounds. Python 3.10+, standard library only."""
from fractions import Fraction as F
from functools import lru_cache
from math import floor, ceil, isqrt, prod
from pathlib import Path
import csv
import sys


# The code has no floating-point input. Higher precision only improves the bound.
S = 10**80
RADII = dict(enumerate([
    1950000, 1719261, 1584287, 1466466, 1362890, 1271261,
    1189736, 1116821, 1051298, 992158, 938564, 889814,
    845317, 804569, 767142, 732668, 700829, 671350], 14))
RADII.update({40:480967, 50:359873, 62:272797, 75:214025, 100:149041, 200:63821})


def down(x):
    return F(floor(S*x), S)


def up(x):
    return F(ceil(S*x), S)


def root(x):
    t = isqrt(floor(x*S**2))
    return F(t,S), F(t+1,S)


def atan_inv(n):
    terms = [F((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(64)]
    return sum(terms), sum(terms[:-1])


@lru_cache(None)
def circle():
    a, b = atan_inv(5)
    c, d = atan_inv(239)
    return down(16*a-4*d), up(16*b-4*c)


def beta_upper(d):
    j = 2 if d % 2 == 0 else 3
    first = circle()[1] if j == 2 else F(2)
    return up(first*prod(F(i-1,i) for i in range(j,d,2)))


def rho_upper(d):
    j = 2 if d % 2 == 0 else 3
    first = circle()[1]/2 if j == 2 else 4/circle()[0]
    return up(first*prod(1-F(1,i*i) for i in range(j,d,2)))


def cap_lower(d, s):
    """Lower bound for I_s((d-1)/2,1/2), s the squared sine radius."""
    assert 0 < s < 1
    m = d-1
    z = down(s)
    term = F(1)
    total = F(0)
    for k in range(230):
        total += down(term/(m+2*k))
        term = down(term*z*F(2*k+1,2*k+2))
    lead = z**(m//2)
    if m % 2:
        lead *= root(z)[0]
    return lead*(2*total/beta_upper(d))


@lru_cache(None)
def log_core(y):
    """Enclose log y for 1 <= y <= 2 using the atanh expansion."""
    assert 1 <= y <= 2
    v = (y-1)/(y+1)
    lo, hi = down(v), up(v)
    a, b = lo, hi
    l = h = F(0)
    for k in range(90):
        l += down(2*a/(2*k+1))
        h += up(2*b/(2*k+1))
        a, b = down(a*lo**2), up(b*hi**2)
    return l, h+up(2*b/(181*(1-hi**2)))


def log_upper(z):
    assert z > 1
    k = z.numerator.bit_length()-z.denominator.bit_length()
    if 2**k > z:
        k -= 1
    return k*log_core(F(2))[1] + log_core(up(z/2**k))[1]


def success(d, r, single=False):
    m = d-1
    assert m >= 13
    t = root(2*m/(3*m-6+root(F(9*m*m-20*m+36))[1]))[0]
    assert F(1,3) <= t*t <= F(2,5) and 4*t**4+(3*m-6)*t*t <= m
    q = root(1-(r+root(F(m,2*d))[1])**2)[0]
    H = F(1,2)+up(rho_upper(d)*r/root(F(2))[0])
    M = F(1,2)+r
    if single:
        H = M
    c = 1-(1+2*r)**2/2
    cstar = 1-(1+root(2+2*t)[1]*r)**2/2
    delta = c-q*q + q*q*(cstar-c) + t*H*H
    assert 0 < c <= cstar and 0 < q < 1 and 0 < delta
    assert 0 < t < 1
    assert 0 <= r < F(1,4) and 0 < H <= M
    # All derivatives below are multiplied by B(m/2,1/2)/2.
    def slope(x):
        a = q*q/(q*q+x*x)
        b = a**(d//2)/q
        if d % 2:
            return down(b*root(a)[0]), up(b*root(a)[1])
        return down(b), up(b)
    l0, l1 = slope(H)
    fac = d*M/(q*q+M*M)
    lo, hi = slope(M)
    f2lo, f2hi = lo*fac, hi*fac
    D = (d+2)*M/(q*q+M*M)-1/M
    assert D > 0
    # G''(x) = f''(M) [1+D(M-x)]. alpha = f''(M)/(2m).
    al, ah = f2lo/(2*m), f2hi/(2*m)
    pl, ph = l0-2*t*H*ah, l1-2*t*H*al
    assert pl > 0
    b = up(2*c*ah/pl)
    assert 0 < b < H and (d+1)*b*b >= 3*q*q
    assert pl*b >= 2*c*ah
    assert F(3,25) <= 1/q-1 <= 1 and 1-q <= F(2,5)
    for x, loss in ((F(0),0), (b/5,1), (3*b/5,1), (4*b/5,1/q-1), (9*b/10,F(3,25)),
                    (19*b/20,F(11,200)), (b,F(27,1000))):
        # J'(x) = f'(x)-G'(x), J=f-G.
        upper = -slope(x)[0]+l1+f2hi*((1+D*(M-H))*(H-x)+D*(H-x)**2/2)
        assert upper + loss*ph <= 0, (d, x, -upper/ph)
    bound = down(cap_lower(d, q*q/(q*q+H*H)) + 2*al*delta/beta_upper(d))
    return bound/2 if single else bound


def row(d, radius):
    r = F(radius,10**8)
    C = cap_lower(d, r*r)
    p = success(d,r)
    assert 0 < C < p < 1
    lam = down(sum(p**i/i for i in range(1,18)))
    A = log_upper(lam/(2*C))
    n = ceil(A/lam)
    extra = n*lam-A
    centers = floor(2/(lam*(1+extra)))
    a = (1-4*r)**2
    delta = (1-a)**2/(4*a)
    assert d*delta < 1
    left = floor((d+1)/(2*(1-d*delta)))
    residual = min(centers, (centers+left)//2)
    return d, radius, n, residual, n+residual+1


def main():
    if not __debug__:
        raise SystemExit('Run without -O so all certificate checks are active.')
    rows = [row(d, radius) for d, radius in RADII.items()]
    if sys.argv[1:] == ['--csv']:
        writer = csv.writer(sys.stdout,lineterminator='\n')
        writer.writerow(['dimension','radius_times_1e8','directions','cleanup','bound'])
        writer.writerows(rows)
    else:
        with Path(__file__).with_name('chords.csv').open() as file:
            expected = [tuple(map(int,x)) for x in list(csv.reader(file))[1:]]
        assert rows == expected
        for d, _, n, extra, bound in rows:
            print(f'd={d:3d}   {n:,} + {extra:,} + 1 = {bound:,}')
        print(f'All {len(rows)} chord bounds passed.')


if __name__ == '__main__':
    main()
