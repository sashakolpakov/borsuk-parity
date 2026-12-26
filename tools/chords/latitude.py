"""Rational checks for the last two derivative tests in the latitude argument."""
from fractions import Fraction as F


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    tau, k, C = F('0.773'), F('0.093'), F('1.18468')
    lo, hi = F('0.635'), F('0.643595')
    a, b = F('1.27'), F('1.415')
    beta = k*k/(1-tau*tau)
    assert (1+hi**2)**2 > 2 and 1+lo**2 < C*C
    assert a == 2*lo and b*b > 2 and k*b < 1
    assert F('.021') < beta < F('.022')
    assert F('.6') < lo+k*(1-hi*b) < hi+k*(1-lo*a) < F('.7')
    assert 1 < 1+2*k*tau*hi+k*k*(b*b-1) < F('1.2')
    assert 1 < 1+beta*(a*a-1-hi*hi) < 1+beta*(b*b-1-lo*lo) < F('1.1')
    # Upper bounds on P_mu and on the two positive terms in P_yy.
    assert 2*beta*hi*(F('1.2')+F('.7')**2)+2*k*tau*(C*C-1) < 2*F('.6')*(1-k*b)
    assert 2*k*k*(C*C-1)+8*beta*b*k*hi*F('.7') < F('.018') < 2*beta
    for y, low in [(a, 2366), (b, 3861)]:
        H = hi+k*(1-hi*y)
        D = 1+2*k*tau*hi+k*k*(y*y-1)
        G = 1+beta*(y*y-1-hi*hi)
        P = (C*C-G)*D-G*H*H
        assert low < 10**8*P < low+1, P
    print("Latitude bound 1.18468 passed both derivative tests and both endpoint checks.")


if __name__ == "__main__":
    main()
