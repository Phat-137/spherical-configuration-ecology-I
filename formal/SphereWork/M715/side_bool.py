"""Dyadic side tests corresponding to SphereWork.M715.Sides."""
from dataclasses import dataclass
from math import isqrt

S = 1 << 36


@dataclass(frozen=True)
class R:
    lo: int
    hi: int

    def __neg__(self):
        return R(-self.hi, -self.lo)

    def __add__(self, q):
        return R(self.lo + q.lo, self.hi + q.hi)

    def __sub__(self, q):
        return self + -q

    def __mul__(self, q):
        z = [x*y for x in (self.lo, self.hi) for y in (q.lo, q.hi)]
        return R(min(z)//S, -(-max(z)//S))

    def __truediv__(self, q):
        assert q.lo > 0
        return self * R(S*S//q.hi, -(-S*S//q.lo))

    def sq(self):
        return R(max(0, self.lo, -self.hi)**2//S, -(-max(abs(self.lo), abs(self.hi))**2//S))

    def sqrt(self):
        return R(isqrt(max(self.lo, 0)*S), isqrt(max(self.hi, 0)*S)+1)


one, two, quarter = R(S, S), R(2*S, 2*S), R(S//4, S//4)


def side_check(l, u, code, large):
    if code != 1:
        return None
    a, b, m, H, L, w = [R(i, j) for i, j in zip(l, u)]
    K = one-L
    k, d = K*H, L*H
    h = two*w*k
    X, Y = b+d, b-d
    r = (one-a.sq()-h.sq()).sqrt()
    U = (one-X.sq()-(m-k).sq()).sqrt()
    V = (one-Y.sq()-(m+k).sq()).sqrt()
    P = -a*X+h*(m-k)+r*U
    M = -a*Y-h*(m+k)+r*V
    Z = b.sq()-d.sq()-m.sq()+k.sq()+U*V
    if (42 if large else 30)*S < 100*max(P.lo, M.lo, Z.lo):
        return 'side_sound'
    center = m*(two*w*K)-a*L
    if center.hi > 0 or (a-two*w*(b+quarter)).lo <= 0 or (a-a*b-h*k+H*center).lo < 0:
        return None
    if P.hi <= M.lo:
        return 'angle_sound'
    if (U+V).lo > 0 and (center+r*(two*(m*K-b*L)/(U+V))).hi <= 0:
        return 'pc_sound'
    return None

