"""Exact dyadic filters shared with Sphere.M715.BasicBool."""
S = 1 << 36


def check(l, u, code, large):
    if code != 1 or min(l) < 0 or u[4] > S:
        return False
    a, b, m, H, R, w = l
    k = H * (S - u[4])
    d = H * R
    h = 2 * w * k
    return (
        (a*w + b*S)*(S-u[4]) >= u[2]*u[4]*S
        or 100*(b*S + d) > (42 if large else 30)*S**2
        or 100*max(k,d) > (12 if large else 20)*S**2
        or 100*h > (16 if large else 26)*S**3
        or 100*(m*S+k)**2 > (71 if large else 65)*S**4
        or 100*((a*S**2)**2+h**2) > (76 if large else 65)*S**6
    )

