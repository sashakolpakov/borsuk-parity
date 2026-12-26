"""A quadratic embedding of RP^3 in R^5. Run with Python 3 and SymPy.

The four-parameter family below is a linear subspace W of the traceless
real symmetric matrices. Every nonzero member has rank at least three.
Consequently orthogonal projection onto W-perp (inside the traceless
space) is injective on centered rank-one projectors. Its differential
is injective there too, since the tangent matrices have rank at most two.

Proof. Suppose M is nonzero of rank at most two.

If w = 0, the two diagonal blocks on indices 13 and 24 are nonzero.
Each must be singular. For x = 0 this first forces z = 0 and then
y = 0. Otherwise scale so x = 1 and put t = -y. Singularity gives

    t = z^2 - z + 1 > 0,        z = (t+1)^2/t = t+2+1/t > t.

But then t-z = (z-1)^2 >= 0 while z > t. This is impossible.

If w != 0, the principal minors on 123 and 124 imply that if either
x or y vanishes, so does the other. With x = y = 0 we have det M = w^4.
Hence xy != 0, and we can scale so x = 1. The Schur complement of
the first two coordinates must vanish. Its off-diagonal gives yz = 1.
Its bottom diagonal gives -1 = y w^2 + (y-1)^2. Hence t = -y > 0.
Use z = -1/t and t w^2 = 1 + (t+1)^2 in its top diagonal, multiplied
by t^2, to obtain t^3 + t + 1 = 0. This is impossible.

The program verifies all algebraic identities by exact polynomial
arithmetic and checks the sign certificates by coefficient comparison.
"""

import sympy as sp


def verify():
    x, y, z, w, t = sp.symbols("x y z w t", real=True)
    matrix = sp.Matrix([
        [x, 0, -z, w],
        [0, y, -w, y - x],
        [-z, -w, z - x - y, -w],
        [w, y - x, -w, -z],
    ])
    if matrix != matrix.T or matrix.trace() != 0:
        raise ArithmeticError("The family must be traceless symmetric")
    if matrix.reshape(16, 1).jacobian([x, y, z, w]).rank() != 4:
        raise ArithmeticError("The span must have dimension four")

    def equal(a, b):
        if sp.cancel(a - b) != 0:
            raise ArithmeticError(f"Failed identity {a} = {b}")

    # With w = 0 both 2-by-2 blocks are injective functions of x,y,z.
    perm = [0, 2, 1, 3]
    block = matrix.extract(perm, perm).subs(w, 0)
    if block[:2, 2:] != sp.zeros(2):
        raise ArithmeticError("Expected block diagonal matrix")
    a, b = block[:2, :2], block[2:, 2:]
    for part in (a, b):
        if part.reshape(4, 1).jacobian([x, y, z]).rank() != 3:
            raise ArithmeticError("Unexpected zero block")
    equal(a.det().subs(x, 0), -z**2)
    equal(b.det().subs({x: 0, z: 0}), -y**2)
    q = z**2 - z + 1
    equal(a.det().subs({x: 1, y: -t}), t - q)
    equal(b.det().subs({x: 1, y: -t}), t*z - (t+1)**2)
    equal(q, (z-sp.Rational(1, 2))**2 + sp.Rational(3, 4))
    equal(q-z, (z-1)**2)
    equal((t+1)**2-t*t, 2*t+1)

    # With w != 0 the leading 2-by-2 diagonal block is invertible.
    equal(matrix[:3, :3].det().subs(y, 0), -x*w**2)
    equal(matrix.extract([0, 1, 3], [0, 1, 3]).det().subs(x, 0), -y*w**2)
    equal(matrix.det().subs({x: 0, y: 0}), w**4)
    scaled = matrix.subs(x, 1)
    schur = scaled[2:, 2:] - scaled[2:, :2] * scaled[:2, :2].inv() * scaled[:2, 2:]
    equal(y * schur[0, 1], w * (y*z-1))
    equal(y * schur[1, 1].subs(z, 1/y), -1-y*w**2-(y-1)**2)
    bottom = (y * schur[1, 1]).subs({y: -t, z: -1/t})
    top = (t**2 * schur[0, 0]).subs({y: -t, z: -1/t})
    equal(bottom, t*w**2 - 1 - (t+1)**2)
    equal(top - bottom, t**3 + t + 1)
    for expression in [2*t+1, 1+(t+1)**2, t**3+t+1]:
        polynomial = sp.Poly(expression, t)
        if polynomial.nth(0) <= 0 or min(polynomial.all_coeffs()) < 0:
            raise ArithmeticError("Expected strict positivity for t > 0")
    print("PASS. The traceless 4-plane contains no nonzero matrix of rank at most two.")


if __name__ == "__main__":
    verify()
