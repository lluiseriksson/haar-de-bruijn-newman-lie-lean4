#!/usr/bin/env python3
"""numerics_mp50.py -- ORO #1 category-(ii) numerics.

[mp50] = mpmath, 50 significant digits (Newton on the double-zero system H = H_y = 0, using the
         heat-equation identity H_yy = -H_t; quadrature by tanh-sinh on [0,1]).
[fp64] = numpy double precision (group Laplace transforms via Bessel determinants).

S1 [mp50] Lambda(nu) and collision point y*(nu) for the Bessel / sphere family
          H_t(y) = int_{-1}^1 e^{t x^2} (1-x^2)^{nu-1/2} cos(yx) dx  (nu = (d-2)/2 for S^{d-1}).
          Derived: Lambda(U(1)) = Lambda(0), Lambda(SO(2)) = Lambda(0)/4, Lambda(SU(2)) = Lambda(1)/4,
          Vandermonde-deformed SU(2), weight (4 - Tr^2)^m: Lambda_m = Lambda(m+1)/4.
S2 [mp50] nu = 1/2: y* = 2 pi exactly and Lambda(1/2) = -a*, Re erf(sqrt(a*) + i pi/sqrt(a*)) = 0.
S3 [fp64] global zero count (argument principle on |y| = R vs sign changes) for nu = 1 just above and
          below Lambda(1): exactly one conjugate pair leaves the real axis.
S4 [fp64] t = 0 Lee-Yang classification of the Haar law of Re Tr U for 23 groups (sign changes and
          extremum test on [0, 30]).
S5 [mp25] large-nu continuation (optional, --large): Lambda(nu)/nu and (Lambda + nu/8)/nu^(1/3).
Run: python3 verify/numerics_mp50.py [--large]
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp
import numpy as np
from dbn_mp import collide

SEEDS = {'-0.45': (-3.9608, 3.8244), '-0.4': (-3.4287, 4.0315), '-0.25': (-2.8255, 4.5120), '0': (-2.49768, 5.16156),
         '0.25': (-2.37336, 5.74052), '0.5': (-2.32124, 6.28319), '0.75': (-2.30403, 6.80245), '1': (-2.306534, 7.304853),
         '1.25': (-2.32124, 7.79429), '1.5': (-2.344, 8.27331), '2': (-2.40461, 9.20678), '3': (-2.55650, 11.00305),
         '5': (-2.90115, 14.42163), '8': (-3.43485, 19.30668)}


def hdr(s):
    print("\n" + "=" * 90 + "\n" + s + "\n" + "=" * 90, flush=True)


def S1():
    hdr("S1 [mp50] Lambda(nu), y*(nu)")
    mp.mp.dps = 50
    out = {}
    for k, (t, y) in SEEDS.items():
        T, Y = collide(mp.mpf(k), t, y)
        out[k] = (T, Y)
        print("nu = %5s  Lambda = %s   y* = %s" % (k, mp.nstr(T, 50), mp.nstr(Y, 30)), flush=True)
    T1, T0 = out['1'][0], out['0'][0]
    print("\nLambda(SU(2)) = Lambda(1)/4 = %s" % mp.nstr(T1 / 4, 50))
    print("Lambda(U(1))  = Lambda(0)   = %s" % mp.nstr(T0, 50))
    print("Lambda(SO(2)) = Lambda(0)/4 = %s" % mp.nstr(T0 / 4, 50))
    for m in [0, 1, 2, 4, 7]:
        k = str(m + 1)
        if k in out:
            print("Vandermonde SU(2), m = %d:  Lambda_m = Lambda(%d)/4 = %s" % (m, m + 1, mp.nstr(out[k][0] / 4, 30)))
    vals = [(mp.mpf(k), out[k][0]) for k in out]
    vals.sort()
    imax = max(range(len(vals)), key=lambda i: vals[i][1])
    print("\nmax over grid at nu = %s; monotone decreasing for nu >= 1: %s" %
          (vals[imax][0], all(vals[i][1] > vals[i + 1][1] for i in range(len(vals) - 1) if vals[i][0] >= 1)))
    return out


def S2(out):
    hdr("S2 [mp50] nu = 1/2 closed-form characterisation")
    mp.mp.dps = 50
    T, Y = out['0.5']
    print("y*(1/2) - 2 pi = %s" % mp.nstr(Y - 2 * mp.pi, 5))
    f = lambda a: mp.re(mp.erf(mp.sqrt(a) + 1j * mp.pi / mp.sqrt(a)))
    a = mp.findroot(f, -T)
    print("root a* of Re erf(sqrt a + i pi/sqrt a) = 0 : %s" % mp.nstr(a, 50))
    print("-Lambda(1/2) - a* = %s" % mp.nstr(-T - a, 5))
    g = mp.quad(lambda x: mp.exp(T * x * x) * mp.cos(2 * mp.pi * x), [0, 0.5, 1])
    print("int_0^1 e^{Lambda x^2} cos(2 pi x) dx = %s" % mp.nstr(g, 5))


def S3():
    hdr("S3 [fp64] argument-principle zero count, nu = 1, R = 40")
    from scipy.special import roots_jacobi
    x, w = roots_jacobi(400, 0.5, 0.5)
    H = lambda t, y: (w[None, :] * np.exp(t * x[None, :] ** 2) * np.cos(np.asarray(y)[:, None] * x[None, :])).sum(1)
    R = 40.0
    for t in [-2.2, -2.30, -2.31, -2.5, -3.0]:
        ph = np.linspace(0, 2 * np.pi, 60001)
        g = H(t, R * np.exp(1j * ph))
        tot = int(np.round(np.sum(np.diff(np.unwrap(np.angle(g)))) / (2 * np.pi)))
        ys = np.linspace(-R, R, 200001)
        h = H(t, ys).real
        real = int(np.sum(np.sign(h[1:]) != np.sign(h[:-1])))
        print("t = %6.3f   zeros in |y|<%g: %d   real: %d   non-real: %d" % (t, R, tot, real, tot - real), flush=True)


def S4():
    hdr("S4 [fp64] t = 0 Lee-Yang classification, y in [0, 30]")
    from groups_fp64 import check
    for G, N in [('U', 1), ('U', 2), ('U', 3), ('U', 4), ('U', 5), ('U', 6), ('SU', 2), ('SU', 4), ('SU', 6), ('Sp', 1),
                 ('Sp', 2), ('Sp', 3), ('Sp', 4), ('SO', 2), ('SO', 4), ('SO', 6), ('SO', 8), ('O', 2), ('O', 3),
                 ('O', 4), ('O', 5), ('O', 6), ('O', 7)]:
        sc, viol, imr = check(G, N, 0.0, Y=30, n=6001)
        print("%s(%d): sign changes on (0,30] = %2d, extremum violations: %s" % (G, N, sc, "none" if not viol else viol[:2]), flush=True)


def S5():
    hdr("S5 [mp25] large nu")
    mp.mp.dps = 25
    prev = [(12, mp.mpf('-4.13600695667851'), mp.mpf('25.572304138032')),
            (16, mp.mpf('-4.81972124848025'), mp.mpf('31.6702929539578'))]
    for nu in [20, 32, 48, 64]:
        (n1, t1, y1), (n2, t2, y2) = prev[-2], prev[-1]
        t0 = t2 + (t2 - t1) * (nu - n2) / (n2 - n1)
        y0 = y2 + (y2 - y1) * (nu - n2) / (n2 - n1)
        T, Y = collide(nu, t0, y0, tol=mp.mpf(10) ** -15)
        prev.append((nu, T, Y))
        print("nu = %d  Lambda = %s  y* = %s  Lambda/nu = %s  (Lambda+nu/8)/nu^(1/3) = %s" %
              (nu, mp.nstr(T, 12), mp.nstr(Y, 12), mp.nstr(T / nu, 6), mp.nstr((T + mp.mpf(nu) / 8) / mp.cbrt(nu), 6)), flush=True)


if __name__ == '__main__':
    out = S1()
    S2(out)
    S3()
    S4()
    if '--large' in sys.argv:
        S5()
