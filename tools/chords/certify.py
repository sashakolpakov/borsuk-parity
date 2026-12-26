"""Integer certificate for the chord bounds. Python 3.10+, standard library only."""
from fractions import Fraction as F
from functools import lru_cache
from math import floor, ceil, comb, isqrt, prod
from pathlib import Path
import csv


# The code has no floating-point input. Higher precision only improves the bound.
S = 10**80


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


SCALE = 10**500


def ceildiv(x, y):
    assert x >= 0 and y > 0
    return (x+y-1)//y


def powers_up(a, b, n):
    """Integer upper bound on SCALE*(a/b)^n by rounded squaring."""
    v = SCALE
    x = ceildiv(SCALE*a, b)
    while n:
        if n & 1:
            v = ceildiv(v*x, SCALE)
        x = ceildiv(x*x, SCALE)
        n //= 2
    return v


def probabilities(n, p, k):
    """Integer upper bounds on SCALE*Pr(Bin(n,p)=i) for 0<=i<=k."""
    a = p.numerator
    b = p.denominator
    assert 0 < a < b and 0 <= k <= n
    value = powers_up(b-a, b, n)
    yield value
    for i in range(1, k+1):
        value = ceildiv(value*(n-i+1)*a, i*(b-a))
        yield value


@lru_cache(None)
def balanced(s):
    return tuple(F(sum(comb(i, h) for h in range(max(0, i+1-s), min(s, i+1))), 2**i)
                 for i in range(2*s-1))


def rank_cutoff(d, r):
    a = (1-4*r)**2
    assert 0 < r < F(1, 4) and d*(1-a)**2 < 4*a
    return floor((d+1)/(2*(1-d*(1-a)**2/(4*a))))


def geometry(d, r, single):
    m = d - 1
    assert m >= 13 and 0 <= r and (1+2*r)**2 < 2
    t = root(2*m/(3*m-6+root(F(9*m*m-20*m+36))[1]))[0]
    assert F(1,3) <= t*t <= F(2,5) and 4*t**4+(3*m-6)*t*t <= m
    q = root(1-(r+root(F(m,2*d))[1])**2)[0]
    M = F(1,2) + r
    H = M if single else F(1,2) + up(rho_upper(d)*r/root(F(2))[0])
    assert 0 < q < 1 and 0 < H <= M
    c = 1-(1+2*r)**2/2
    cstar = 1-(1+root(2+2*t)[1]*r)**2/2
    assert 0 < c <= cstar
    delta = c-q*q + q*q*(cstar-c) + t*H*H
    return q, H, M, t, c, delta


def scaled(x):
    assert (S*x).denominator == 1
    return int(S*x)


def slope(d, Q, X):
    """Lower bound on S times -F'(X/S), with Q=S*q, F=f*B/2."""
    z = Q*Q*S // (Q*Q+X*X)
    value = isqrt(z*S) if d % 2 else S
    n = d//2
    while n:
        if n % 2:
            value = value*z//S
        z = z*z//S
        n //= 2
    return value*S//Q


def mesh_bound(d, q, H, M, t, c, delta, alpha, R):
    """Lower bound from the triangular mesh, in units of f*B/2."""
    assert alpha > 0 and R > 0
    n = 8192
    step = scaled(2*M/n)
    Q, center = scaled(q), scaled(H)
    assert max(H, 2*M-H) < 1
    L = floor(S*(R+2*alpha*t*H))
    Rint = scaled(R)
    a = scaled(alpha)*(d-1)
    b = ceil(S*2*c*alpha)
    assert step % 2 == 0
    # Integrate the decreasing slope from 2M down to zero.
    # Add the omitted tail later. Each cell uses its right tangent.
    integral = tangent = 0
    z = [0]*(n+1)
    for j in range(n, -1, -1):
        x = j*step
        y = x-center
        # Lower bound at this vertex valid for either adjacent cell.
        loss = max(0, isqrt(b*S)+1-isqrt(Rint*x))**2
        # |x-H| < 1, so rounding the linear coefficient costs less than 1.
        z[j] = tangent + (-a*y*y)//(S*S) + L*y//S + (-loss)//S - 1
        if j:
            right = slope(d, Q, x)
            tangent = integral + right*step//S
            if (d+1)*(x-step)**2 >= Q*Q:
                mid = slope(d, Q, x-step//2)
                integral += mid*step//S
            else:
                integral = tangent
    prefix = z[0]
    minimum = 2*z[0]
    for i, value in enumerate(z):
        prefix = min(prefix, value)
        minimum = min(minimum, prefix+z[n-i])
    return F(minimum, 2*S) + alpha*delta


@lru_cache(None)
def success(d, r, single, A, B):
    q, H, M, t, c, delta = geometry(d, r, single)
    # A and B are positive integer parameters, scaled against the slope at M.
    unit = F(slope(d, scaled(q), scaled(M)), S*10**6)
    alpha, R = down(A*unit), down(B*unit)
    bound = mesh_bound(d, q, H, M, t, c, delta, alpha, R)
    assert bound > 0
    tail = cap_lower(d, q*q/(q*q+4*M*M))
    p = down((bound*2/beta_upper(d)+tail)/(2 if single else 1))
    assert 0 < p < F(1,2)
    return p


def balanced_success(d, r):
    """Lower bound on the sum of the two polar probabilities."""
    m = d-1
    c = 1-(1+2*r)**2/2
    assert m >= 13 and 0 <= r and F(9,20) <= c <= F(1,2)
    tl, th = root(c+(1-c)/m)
    sl = (tl+c)/(1+tl)
    sh = (th+c)/(1+th)
    q = root(1-(r+root(F(m,2*d))[1])**2)[0]
    return down(q * cap_lower(d, sl) / root(sh)[1])


def trial_row(d, radius, p, C, n, D, bound):
    """Round the two probability inputs down to the denominators used in Lean."""
    success_num = floor(10**50 * p)
    cap = floor(10**960 * C)
    shift = max(0, len(str(cap)) - 30)
    # Largest packing budget that the paired estimate can use for this count.
    packed = 2*(bound-n-1) + 1 - D
    return d, radius, success_num, cap // 10**shift, shift, n, D, packed, bound


def verify(d, kind, radius, A, B, n, *, trial_rows=None, light_rows=None, multi_rows=None):
    r = F(radius,10**8)
    if d >= 40:
        assert kind == '1' and A == B == 0
        p = balanced_success(d, r)
    else:
        p = success(d, r, kind in ('limit','light'), A, B)
    if kind == 'limit':
        assert r == 0 and n == 0
        return ceil(1000/p)
    if kind == 'light':
        assert r > 0 and (1+4*r)**2 < 2 and n > 0
        mass = (1+1/(2*r))**d
        tail = next(probabilities(n, 2*p, 0))
        bound = 2*n + floor(mass*tail/SCALE)
        if light_rows is not None:
            light_rows.append((d, radius, floor(2*10**50*p), n, bound))
        return bound
    s = int(kind)
    assert n >= 2*s-2 and s >= 1
    C = cap_lower(d, r*r)
    assert 0 < 2*C < p
    D = rank_cutoff(d,r)
    if s == 1:
        # Large dimensions can have C < 1/SCALE. Use the logarithmic bound.
        lam = down(sum(p**i/i for i in range(1,18)))
        extra = n*lam-log_upper(lam/(2*C))
        assert extra >= 0
        count = floor(2/(lam*(1+extra)))
        bound = n+1+min(count,(count+D)//2)
        if trial_rows is not None:
            trial_rows.append(trial_row(d, radius, p, C, n, D, bound))
        return bound
    total = mass = F(0)
    for prob, weight in zip(probabilities(n, p, 2*s-2), balanced(s)):
        mass += F(prob,SCALE)*weight
        x = mass/C
        total += min(x,(x+D)/2)
    packed = floor(total)
    bound = n+s+packed
    if multi_rows is not None:
        cap = floor(10**960 * C)
        shift = max(0, len(str(cap)) - 40)
        multi_rows.append((s, d, radius, floor(10**50*p), cap // 10**shift,
                           shift, n, D, packed, bound))
    return bound


def check_lean_rows(file, declaration, expected):
    source = Path(__file__).resolve().parents[2] / 'BorsukParity' / file
    table = source.read_text().split(declaration, 1)[1].split(']', 1)[0]
    actual = [tuple(map(int, row.strip().strip('⟨⟩').split(',')))
              for row in table.strip().split('⟩,')]
    assert actual == expected, f'{file} inputs differ from the chord certificates'
    print(f'All {len(expected)} rows in {file} match the exact probability inputs.')


def main():
    if not __debug__:
        raise SystemExit('Run without -O to keep all assertions active.')
    results = {}
    trials = []
    lights = []
    multiples = []
    limits = []
    with (Path(__file__).with_name('chords.csv')).open() as f:
        for d, kind, radius, A, B, n, bound in list(csv.reader(f))[1:]:
            d = int(d)
            assert (d, kind) not in results
            result = verify(d, kind, *map(int,(radius,A,B,n)),
                            trial_rows=trials, light_rows=lights, multi_rows=multiples)
            assert result == int(bound), (d, kind)
            results[d,kind] = int(bound)
            if kind == 'limit':
                # A fixed positive radius suffices for Lean's rounding proof.
                p = success(d, F(1, 10**12), True, int(A), int(B))
                limits.append((d, floor(10**50*p), int(bound)))
    check_lean_rows('TrialData.lean', 'def rows : List Row := [', trials)
    check_lean_rows('MultiData.lean', 'def multiRows : List Multiple := [', multiples)
    check_lean_rows('LightData.lean', 'def lightRows : List LightRow := [', lights)
    check_lean_rows('Limit.lean', 'def limitRows : List LimitRow := [', limits)
    kinds = ['1','2','3','10','100','light','limit']
    print('d', *kinds)
    dims = [*range(14,32),40,50,62,75,100,200]
    for d in dims:
        print(d, *(results.pop((d,k)) for k in (kinds if d<=24 else kinds[:1])))
    assert not results
    print('All 90 bounds passed. Limit column in thousandths.')


if __name__ == '__main__':
    main()
