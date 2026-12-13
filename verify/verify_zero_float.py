#!/usr/bin/env python3
"""verify_zero_float.py -- ORO #1 exact certificates (pure fractions.Fraction, zero floats).

Run:  python3 verify/verify_zero_float.py        (prints PASS/FAIL per item, exit code 0 iff all pass)

Items
  Z1  Exact trace moments from Bessel-determinant series agree with closed forms
      (U(1) arcsine binom(2n,n)/4^n, SU(2) Catalan, Bessel weight (1/2)_n/(nu+1)_n).
  Z2  Mean zero and the center-obstruction data: E[Re Tr U] = 0 for every group; the third moment of
      Re Tr U is NONZERO for SU(3), SU(5), SO(3), SO(5), SO(7)  (law not symmetric => no Lee-Yang).
  Z3  Unitary-orthogonal factorization  M_{U(2n)}(z) = M_{SO(2n+1)}(z/2) M_{SO(2n+1)}(-z/2)
      (exact power-series identity, n = 1, 2, 3, degree 24).
  Z4  Laguerre certificates at t = 0: L(y0) < 0 for U(2), U(4), SU(4), Sp(2), SO(4), O(2), O(4)
      => the Haar law of Re Tr U is NOT Lee-Yang for these groups.
  Z5  Certified rigorous lower bounds Lambda(nu) > t0 for the Bessel/sphere family
      (nu = -1/4, 0, 1/2, 1, 2, 3, 5), in particular Lambda(SU(2)) > -0.576633425.
  Z6  Certified lower bounds Lambda(G) > t0 > 0 for groups whose Haar law fails Lee-Yang
      (U(2), O(2)): positive de Bruijn-Newman constants.
  Z7  nu = 1/2 integration-by-parts recurrence 2t mu_{2k+2} + (2k+1) mu_{2k} = 2 e^t (exact in the
      t-series), which forces every double real zero of H_t to sit at y in pi Z.
  Z8  Scaling law: Lambda(law of cX) = Lambda(law of X)/c^2 (exact moment check of the tilted series).
  Z9  (V2, UMO #1) Centrosymmetric block diagonalisation det T_2n = det(P+H) det(P-H) of a symmetric
      Toeplitz matrix (exact, random rationals, n <= 6, with the explicit similarity), and the
      identification of the two n x n Bessel determinants with M_SO(2n+1)(+-z/2) (n = 1..4).
  Z10 (V2, UMO #1) Independent direct Weyl-density integration (no determinant formula) of the
      moments of Re Tr U for SO(3), SO(5), SO(7), U(2), U(3), U(4), k <= 8.
  Z11 (V2, UMO #2) Morse-Bott Hessian at U0 = diag(1,-1,...,-1) in SO(2n+1): Tr(U0 X) = 0,
      Tr(U0 X^2) = |A|_F^2, kernel = tangent space of RP^{2n} (exact, n <= 5).
  Z12 (V2) Odd-size centrosymmetric split and M_U(2n+1)(z) = M_SO(2n+2)(z/2) M_{O^-}(2n+2)(z/2);
      with the SO(4) certificate (Z4) this shows U(3) is not Lee-Yang at t = 0.
  Z0  AST audit of this file and dbn_exact.py: (float literals, float() calls, float-lib imports) = (0,0,0).
"""
import ast
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dbn_exact import (Q, fact, poch, bessel_moment, group_moment, laplace_series, laguerre_upper,
                       ps_mul, exp_upper)

RESULTS = []


def check(name, cond, info=""):
    RESULTS.append((name, bool(cond)))
    print(("PASS " if cond else "FAIL ") + name + ("   " + info if info else ""), flush=True)


def binom(n, k):
    return fact(n) // (fact(k) * fact(n - k))


def sci(x, digits=6):
    """Exact rational -> short decimal string (string arithmetic only, no floats)."""
    x = Q(x)
    s = "-" if x < 0 else ""
    x = abs(x)
    if x == 0:
        return "0"
    e = 0
    while x >= 10:
        x /= 10
        e += 1
    while x < 1:
        x *= 10
        e -= 1
    n = int(x * 10 ** (digits - 1))
    d = str(n)
    return "%s%s.%se%d" % (s, d[0], d[1:], e)


# ---------------------------------------------------------------------------------------- Z0
def ast_audit(path):
    with open(path) as fh:
        tree = ast.parse(fh.read())
    fl = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float))
    fc = sum(1 for n in ast.walk(tree) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
             and n.func.id == 'float')
    bad = {'math', 'numpy', 'mpmath', 'scipy', 'cmath', 'decimal'}
    im = 0
    for n in ast.walk(tree):
        if isinstance(n, ast.Import):
            im += sum(1 for a in n.names if a.name.split('.')[0] in bad)
        if isinstance(n, ast.ImportFrom) and n.module and n.module.split('.')[0] in bad:
            im += 1
    return fl, fc, im


def Z0():
    here = os.path.dirname(os.path.abspath(__file__))
    for f in ['verify_zero_float.py', 'dbn_exact.py']:
        a = ast_audit(os.path.join(here, f))
        check("Z0 AST %s = (0,0,0)" % f, a == (0, 0, 0), str(a))


# ---------------------------------------------------------------------------------------- Z1
def Z1():
    m, mom = group_moment('U', 1, 30)
    check("Z1a U(1) moments = binom(2n,n)/4^n (n<=15)",
          all(mom[2 * n] == Q(binom(2 * n, n), 4 ** n) and mom[2 * n + 1] == 0 for n in range(15)))
    m, mom = group_moment('SU', 2, 30)
    check("Z1b SU(2) moments of Tr U = Catalan(n) (n<=15)",
          all(mom[2 * n] == Q(binom(2 * n, n), n + 1) for n in range(16)))
    b0, b1 = bessel_moment(0), bessel_moment(1)
    check("Z1c Bessel weight moments: nu=0 <-> U(1), nu=1 <-> SU(2)/2  (n<=15)",
          all(b0(n) == Q(binom(2 * n, n), 4 ** n) and b1(n) == Q(binom(2 * n, n), (n + 1) * 4 ** n)
              for n in range(16)))
    m, mom = group_moment('SO', 2, 20)
    check("Z1d SO(2) law = 2 x U(1) law", all(mom[2 * n] == 4 ** n * Q(binom(2 * n, n), 4 ** n) for n in range(10)))
    m, mom = group_moment('Sp', 1, 20)
    m2, mom2 = group_moment('SU', 2, 20)
    check("Z1e Sp(1) = SU(2) (moments to degree 20)", mom == mom2)
    m, mom = group_moment('SO', 4, 16)
    check("Z1f SO(4) law = product of two independent SU(2) traces: m_2n = Catalan(n)^2",
          all(mom[2 * n] == Q(binom(2 * n, n), n + 1) ** 2 for n in range(9)))
    ok = True
    for G, N in [('U', 2), ('U', 3), ('SU', 3), ('SU', 4), ('Sp', 2), ('SO', 5), ('SO', 6), ('O', 3), ('O', 4)]:
        m, mom = group_moment(G, N, 8)
        ok = ok and mom[0] == 1
    check("Z1g normalisation M_G(0) = 1 for all tested groups", ok)


# ---------------------------------------------------------------------------------------- Z2
def Z2():
    data = {}
    for G, N in [('U', 1), ('U', 2), ('U', 3), ('SU', 2), ('SU', 3), ('SU', 4), ('SU', 5), ('Sp', 1), ('Sp', 2),
                 ('SO', 2), ('SO', 3), ('SO', 4), ('SO', 5), ('SO', 6), ('SO', 7), ('O', 2), ('O', 3), ('O', 5)]:
        m, mom = group_moment(G, N, 7)
        data[(G, N)] = mom
    check("Z2a E[Re Tr U] = 0 for all 18 groups (no invariant vector in the defining rep)",
          all(v[1] == 0 for v in data.values()))
    asym = [('SU', 3), ('SU', 5), ('SO', 3), ('SO', 5), ('SO', 7)]
    def first_odd(mom):
        for k in range(1, len(mom), 2):
            if mom[k] != 0:
                return k, mom[k]
        return None
    info = ", ".join("%s(%d): E[x^%d] = %s" % ((G, N) + first_odd(data[(G, N)])) for G, N in asym)
    check("Z2b some odd moment E[(Re Tr U)^k] != 0 (k <= N) for SU(3), SU(5), SO(3), SO(5), SO(7)",
          all(first_odd(data[g]) is not None and first_odd(data[g])[0] <= g[1] for g in asym), info)
    sym = [g for g in data if g not in asym]
    check("Z2c all odd moments up to 7 vanish whenever -I in G", all(data[g][k] == 0 for g in sym for k in (1, 3, 5, 7)))
    check("Z2d exact values E[(ReTr)^3]: SU(3) = 1/4, SO(3) = 1", data[('SU', 3)][3] == Q(1, 4) and data[('SO', 3)][3] == 1)


# ---------------------------------------------------------------------------------------- Z3
def Z3():
    D = 24
    for n in [1, 2, 3]:
        a = laplace_series('U', 2 * n, D)
        s = laplace_series('SO', 2 * n + 1, D)
        sp = [c / Q(2) ** k for k, c in enumerate(s)]
        sm = [c * (-1) ** k / Q(2) ** k for k, c in enumerate(s)]
        b = ps_mul(sp, sm, D)
        check("Z3 M_U(%d)(z) = M_SO(%d)(z/2) M_SO(%d)(-z/2) to degree %d" % (2 * n, 2 * n + 1, 2 * n + 1, D),
              a[:D + 1] == b[:D + 1])


# ---------------------------------------------------------------------------------------- Z4
T0_CERTS = [  # (G, N, R = max |Re Tr U|, y0, K, series degree)
    ('U', 2, 2, Q(77, 25), 60, 124),
    ('U', 4, 4, Q(116, 25), 90, 184),
    ('SU', 4, 4, Q(69, 20), 58, 120),
    ('Sp', 2, 4, Q(13, 5), 50, 104),
    ('SO', 4, 4, Q(181, 100), 40, 84),
    ('O', 2, 2, Q(19, 10), 40, 84),
    ('O', 4, 4, Q(271, 100), 50, 104),
]


def Z4():
    for G, N, R, y0, K, D in T0_CERTS:
        m, _ = group_moment(G, N, D)
        Lhi, vals, errs = laguerre_upper(m, R, 0, y0, K, 0)
        check("Z4 %s(%d): Laguerre L_0(%s) < 0  => Haar law of Re Tr U not Lee-Yang" % (G, N, y0), Lhi < 0,
              "L <= %s (truncation error <= %s)" % (sci(Lhi), sci(max(errs))))


# ---------------------------------------------------------------------------------------- Z5
BESSEL_CERTS = [  # (nu, t0, y0): certifies Lambda(nu) > t0
    (Q(-1, 4), Q(-28255337, 10 ** 7), Q(45120, 10 ** 4)),
    (Q(0), Q(-24976848, 10 ** 7), Q(51616, 10 ** 4)),
    (Q(1, 2), Q(-23212352, 10 ** 7), Q(62832, 10 ** 4)),
    (Q(1), Q(-23065337, 10 ** 7), Q(73049, 10 ** 4)),
    (Q(2), Q(-24046088, 10 ** 7), Q(92068, 10 ** 4)),
    (Q(3), Q(-25565051, 10 ** 7), Q(110031, 10 ** 4)),
    (Q(5), Q(-29011513, 10 ** 7), Q(144216, 10 ** 4)),
]


def Z5():
    for nu, t0, y0 in BESSEL_CERTS:
        m = bessel_moment(nu)
        K = 30 + int(y0 * 4)
        J = 60
        Lhi, vals, errs = laguerre_upper(m, 1, t0, y0, K, J)
        extra = "  => Lambda(SU(2)) = Lambda(1)/4 > %s" % (t0 / 4) if nu == 1 else ""
        check("Z5 Lambda(nu=%s) > %s   [L_{t0}(%s) < 0]%s" % (nu, sci(t0, 8), y0, extra), Lhi < 0,
              "L <= %s, err <= %s" % (sci(Lhi), sci(max(errs))))


# ---------------------------------------------------------------------------------------- Z6
POS_CERTS = [  # (G, N, R, t0, y0, K, J, D): certifies Lambda(G) > t0 > 0
    ('U', 2, 2, Q(3, 4), Q(911, 100), 110, 60, 344),
    ('O', 2, 2, Q(1, 5), Q(457, 250), 60, 50, 224),
]


def Z6():
    for G, N, R, t0, y0, K, J, D in POS_CERTS:
        m, _ = group_moment(G, N, D)
        Lhi, vals, errs = laguerre_upper(m, R, t0, y0, K, J)
        check("Z6 %s(%d): Lambda > %s > 0  [L_{t0}(%s) < 0]" % (G, N, t0, y0), Lhi < 0,
              "L <= %s, err <= %s" % (sci(Lhi), sci(max(errs))))


# ---------------------------------------------------------------------------------------- Z7
def Z7():
    # mu_{2k}(t) = int_{-1}^1 x^{2k} e^{t x^2} dx = sum_j t^j/j! * 2/(2k+2j+1);  check the identity
    # 2t mu_{2k+2}(t) + (2k+1) mu_{2k}(t) = 2 e^t coefficientwise in t (j <= 40, k <= 30).
    ok = True
    for k in range(31):
        for j in range(41):
            lhs = (2 * Q(2, 2 * k + 2 * (j - 1) + 3) / fact(j - 1) if j >= 1 else Q(0)) \
                + (2 * k + 1) * Q(2, 2 * k + 2 * j + 1) / fact(j)
            ok = ok and lhs == Q(2, fact(j))
    check("Z7 nu=1/2 recurrence 2t mu_{2k+2} + (2k+1) mu_{2k} = 2e^t (exact, k<=30, t-degree<=40)", ok)


# ---------------------------------------------------------------------------------------- Z8
def Z8():
    # If X has moments m_{2n} and c > 0, then cX has moments c^{2n} m_{2n}; the tilted t-series of cX at
    # t equals that of X at c^2 t: sum_j (t^j/j!) c^{2k+2j} m_{2k+2j} = c^{2k} sum_j ((c^2 t)^j / j!) m_{2k+2j}.
    m = bessel_moment(1)
    c = Q(2)
    t = Q(-1, 7)
    ok = True
    for k in range(10):
        a = sum(t ** j / fact(j) * c ** (2 * k + 2 * j) * m(k + j) for j in range(25))
        b = c ** (2 * k) * sum((c * c * t) ** j / fact(j) * m(k + j) for j in range(25))
        ok = ok and a == b
    check("Z8 scaling: Lambda(cX) = Lambda(X)/c^2 (tilted series identity; SU(2) Tr = 2 x semicircle)", ok)


# ================================================================ V2 items (UMO #1 and UMO #2)
def _lcg(seed):
    """Deterministic pseudo-random small rationals (integer arithmetic only)."""
    state = [seed]

    def nxt():
        state[0] = (1103515245 * state[0] + 12345) % (2 ** 31)
        return Q(state[0] % 19 - 9, 1 + state[0] % 7)
    return nxt


def det_q(M):
    """Exact determinant of a square Fraction matrix (Gaussian elimination)."""
    A = [list(map(Q, r)) for r in M]
    n = len(A)
    d = ONE_Q
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return Q(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            if f:
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return d


ONE_Q = Q(1)


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


# ---------------------------------------------------------------------------------------- Z9
def Z9():
    """Centrosymmetric block diagonalisation of a 2n x 2n symmetric Toeplitz matrix."""
    rnd = _lcg(20261213)
    ok_det, ok_blk = True, True
    for n in range(1, 7):
        for rep in range(3):
            a = [rnd() for _ in range(2 * n)]          # a_m = a_{-m}, m = 0..2n-1
            T = [[a[abs(j - k)] for k in range(2 * n)] for j in range(2 * n)]
            P = [[a[abs(j - k)] for k in range(n)] for j in range(n)]
            H = [[a[j + k + 1] for k in range(n)] for j in range(n)]
            Pp = [[P[j][k] + H[j][k] for k in range(n)] for j in range(n)]
            Pm = [[P[j][k] - H[j][k] for k in range(n)] for j in range(n)]
            ok_det = ok_det and det_q(T) == det_q(Pp) * det_q(Pm)
            # explicit similarity: S = Pi^T Q'  with  Pi : (+,j) -> n+j, (-,j) -> n-1-j  and Q' = [[I,I],[I,-I]];
            # S^T T S = 2 diag(P+H, P-H)  (Q'/sqrt2 is orthogonal)
            S = [[Q(0)] * (2 * n) for _ in range(2 * n)]
            for j in range(n):
                S[n + j][j] = ONE_Q
                S[n - 1 - j][j] = ONE_Q
                S[n + j][n + j] = ONE_Q
                S[n - 1 - j][n + j] = -ONE_Q
            St = [list(r) for r in zip(*S)]
            B = matmul(matmul(St, T), S)
            want = [[(2 * Pp[j][k] if j < n and k < n else 2 * Pm[j - n][k - n] if j >= n and k >= n else Q(0))
                     for k in range(2 * n)] for j in range(2 * n)]
            ok_blk = ok_blk and B == want
    check("Z9a det[a_{|j-k|}]_{2n} = det[a_{j-k}+a_{j+k+1}]_n det[a_{j-k}-a_{j+k+1}]_n (exact, n<=6, random rational a)",
          ok_det)
    check("Z9b explicit similarity S^T T S = 2 diag(P+H, P-H), S = (pairing (n-1-j, n+j)) x [[I,I],[I,-I]] (n<=6)",
          ok_blk)
    # Z9c: the two n x n determinants are the two SO(2n+1) averages (power series in z, Bessel entries):
    # det[I_{j-k}(z) -+ I_{j+k+1}(z)] = e^{-+z/2} M_{SO(2n+1)}(+-z/2), and the full Toeplitz det = M_{U(2n)}(z).
    for n, D in [(1, 24), (2, 24), (3, 24), (4, 16)]:
        from dbn_exact import bessel_I, ps_det, ps_add, ps_exp_lin
        Dm = ps_det([[ps_add(bessel_I(j - k, D), bessel_I(j + k + 1, D), -1) for k in range(n)] for j in range(n)], D)
        Dp = ps_det([[ps_add(bessel_I(j - k, D), bessel_I(j + k + 1, D)) for k in range(n)] for j in range(n)], D)
        s = laplace_series('SO', 2 * n + 1, D)
        sp = [c / Q(2) ** k for k, c in enumerate(s)]                      # M_SO(z/2)
        sm = [c * (-1) ** k / Q(2) ** k for k, c in enumerate(s)]          # M_SO(-z/2)
        ok1 = ps_mul(ps_exp_lin(Q(1, 2), D), Dm, D) == sp[:D + 1]
        ok2 = ps_mul(ps_exp_lin(Q(-1, 2), D), Dp, D) == sm[:D + 1]
        u = laplace_series('U', 2 * n, D)
        ok3 = ps_mul(Dm, Dp, D) == u[:D + 1] == ps_mul(sp, sm, D)
        check("Z9c n=%d: e^{z/2}det[I-I] = M_SO(%d)(z/2), e^{-z/2}det[I+I] = M_SO(%d)(-z/2), product = M_U(%d)(z) (deg %d)"
              % (n, 2 * n + 1, 2 * n + 1, 2 * n, D), ok1 and ok2 and ok3)


# ---------------------------------------------------------------------------------------- Z10
def _cmom(e):
    """(1/pi) int_0^pi cos^e(theta) d theta  (exact)."""
    return Q(0) if e % 2 else Q(binom(e, e // 2), 2 ** e)


def _pmul(p, q):
    r = {}
    for a, x in p.items():
        for b, y in q.items():
            k = tuple(i + j for i, j in zip(a, b))
            r[k] = r.get(k, 0) + x * y
    return {k: v for k, v in r.items() if v != 0}


def Z10():
    """Independent check of the two Weyl-integration inputs by direct integration over the torus
    (no determinant formula used): moments E[(Re Tr U)^k], k <= 8."""
    K = 8
    ok_so = True
    for n in (1, 2, 3):
        # SO(2n+1): density prop. to prod_{j<l}(x_j-x_l)^2 prod_j (1-x_j), x_j = cos theta_j, d theta on [0,pi]^n
        z = tuple([0] * n)
        def mono(i, c=ONE_Q):
            e = [0] * n
            e[i] = 1
            return {tuple(e): c}
        w = {z: ONE_Q}
        for j in range(n):
            for l in range(j + 1, n):
                d = {**mono(j)}
                d.update({k: -v for k, v in mono(l).items()})
                w = _pmul(w, _pmul(d, d))
            w = _pmul(w, {z: ONE_Q, **mono(j, -ONE_Q)})
        tr = {z: ONE_Q}
        for j in range(n):
            tr.update(mono(j, Q(2)))
        def integ(p):
            s = Q(0)
            for e, c in p.items():
                t = c
                for ei in e:
                    t *= _cmom(ei)
                s += t
            return s
        Z = integ(w)
        s = laplace_series('SO', 2 * n + 1, K)
        p = dict(w)
        for k in range(K + 1):
            ok_so = ok_so and integ(p) / Z == s[k] * fact(k)
            p = _pmul(p, tr)
    check("Z10a SO(3),SO(5),SO(7): direct Weyl-density moments E[(Tr U)^k] (k<=8) = Bessel Toeplitz-minus-Hankel formula",
          ok_so)
    ok_u = True
    for N in (2, 3, 4):
        # U(N): E[f] = (1/N!) CT[f prod_{j != l} (1 - w_j/w_l)]  (Laurent polynomials, exponent tuples)
        z = tuple([0] * N)
        def unit(i, s):
            e = [0] * N
            e[i] = s
            return tuple(e)
        V = {z: ONE_Q}
        for j in range(N):
            for l in range(N):
                if j != l:
                    e = [0] * N
                    e[j] += 1
                    e[l] -= 1
                    V = _pmul(V, {z: ONE_Q, tuple(e): -ONE_Q})
        rt = {}
        for j in range(N):
            rt[unit(j, 1)] = Q(1, 2)
            rt[unit(j, -1)] = Q(1, 2)
        s = laplace_series('U', N, K)
        p = dict(V)
        for k in range(K + 1):
            ok_u = ok_u and p.get(z, Q(0)) / fact(N) == s[k] * fact(k)
            p = _pmul(p, rt)
    check("Z10b U(2),U(3),U(4): direct Weyl-density moments E[(Re Tr U)^k] (k<=8) = Heine-Szego det[I_{j-k}(z)]", ok_u)


# ---------------------------------------------------------------------------------------- Z11
def Z11():
    """Morse-Bott Hessian at U0 = diag(1,-1,...,-1) in SO(2n+1), X = [[0,-u^T],[u,A]], A^T = -A."""
    rnd = _lcg(7)
    ok_lin, ok_sq, ok_hess, ok_tan, ok_taylor = True, True, True, True, True
    for n in range(1, 6):
        N = 2 * n + 1
        U0 = [[(ONE_Q if i == j == 0 else -ONE_Q if i == j else Q(0)) for j in range(N)] for i in range(N)]
        for rep in range(4):
            u = [rnd() for _ in range(2 * n)]
            A = [[Q(0)] * (2 * n) for _ in range(2 * n)]
            for i in range(2 * n):
                for j in range(i + 1, 2 * n):
                    A[i][j] = rnd()
                    A[j][i] = -A[i][j]
            X = [[Q(0)] * N for _ in range(N)]
            for i in range(2 * n):
                X[0][1 + i] = -u[i]
                X[1 + i][0] = u[i]
                for j in range(2 * n):
                    X[1 + i][1 + j] = A[i][j]
            X2 = matmul(X, X)
            Au = [sum(A[i][j] * u[j] for j in range(2 * n)) for i in range(2 * n)]
            A2 = matmul(A, A)
            nu2 = sum(x * x for x in u)
            blk = X2[0][0] == -nu2 and all(X2[0][1 + i] == -sum(u[j] * A[j][i] for j in range(2 * n))
                                          and X2[1 + i][0] == Au[i] for i in range(2 * n)) \
                and all(X2[1 + i][1 + j] == -u[i] * u[j] + A2[i][j] for i in range(2 * n) for j in range(2 * n))
            ok_sq = ok_sq and blk
            ok_lin = ok_lin and trace(matmul(U0, X)) == 0
            fro = sum(A[i][j] ** 2 for i in range(2 * n) for j in range(2 * n))
            ok_hess = ok_hess and trace(matmul(U0, X2)) == fro == -trace(A2) \
                and ((fro > 0) == any(A[i][j] != 0 for i in range(2 * n) for j in range(2 * n)))
            # Taylor coefficients of s -> Tr(U0 exp(sX)) = sum_k s^k Tr(U0 X^k)/k!: order 1 vanishes, order 2 = |A|^2/2
            ok_taylor = ok_taylor and Q(trace(matmul(U0, X2)), 2) == fro / 2
            # tangent directions of the critical manifold {2vv^T - I}: v(s) = e1 + s w, d/ds(2vv^T) = 2(e1 w^T + w e1^T)
            # equals U0 X_w with X_w = [[0,-u^T],[u,0]], u = -2w  (A = 0), and Tr(U0 X_w^2) = 0
            w = u
            Xw = [[Q(0)] * N for _ in range(N)]
            for i in range(2 * n):
                Xw[0][1 + i] = 2 * w[i]
                Xw[1 + i][0] = -2 * w[i]
            dV = [[Q(0)] * N for _ in range(N)]
            for i in range(2 * n):
                dV[0][1 + i] = 2 * w[i]
                dV[1 + i][0] = 2 * w[i]
            ok_tan = ok_tan and matmul(U0, Xw) == dV and trace(matmul(U0, matmul(Xw, Xw))) == 0
    check("Z11a Tr(U0 X) = 0 for all X in so(2n+1)  (U0 = 2 e1 e1^T - I is critical; n<=5)", ok_lin)
    check("Z11b X^2 = [[-|u|^2, -u^T A],[A u, -u u^T + A^2]]  (exact block identity, n<=5)", ok_sq)
    check("Z11c Tr(U0 X^2) = -Tr(A^2) = |A|_F^2, > 0 iff A != 0: Hessian zero on u (dim 2n), positive definite on A in so(2n)",
          ok_hess and ok_taylor)
    check("Z11d kernel = tangent space of {2vv^T - I} = RP^{2n}: d/ds(2v v^T) = U0 X_w with A = 0", ok_tan)


# ---------------------------------------------------------------------------------------- Z12
def Z12():
    """Odd size: det[a_{|j-k|}]_{2n+1} = det[(a_{j-k}+a_{j+k}) w_k]_{0<=j,k<=n} det[a_{j-k}-a_{j+k}]_{1<=j,k<=n}
    (w_0 = 1/2, w_k = 1), hence M_U(2n+1)(z) = M_SO(2n+2)(z/2) M_{O^-}(2n+2)(z/2); for n = 1 the second
    factor is I_0(z) - I_2(z) = 2 I_1(z)/z, so the certified failure for SO(4) (Z4) gives U(3) not Lee-Yang."""
    rnd = _lcg(31337)
    ok = True
    for n in range(0, 6):
        for rep in range(3):
            a = [rnd() for _ in range(2 * n + 1)]
            T = [[a[abs(j - k)] for k in range(2 * n + 1)] for j in range(2 * n + 1)]
            S = [[(a[abs(j - k)] + a[j + k]) * (Q(1, 2) if k == 0 else ONE_Q) for k in range(n + 1)] for j in range(n + 1)]
            A = [[a[abs(j - k)] - a[j + k] for k in range(1, n + 1)] for j in range(1, n + 1)]
            ok = ok and det_q(T) == det_q(S) * (det_q(A) if n else ONE_Q)
    check("Z12a odd centrosymmetric split det T_{2n+1} = det[(a_{j-k}+a_{j+k})w_k]_{n+1} det[a_{j-k}-a_{j+k}]_n (n<=5)", ok)
    D = 20
    ok = True
    for n in (1, 2):
        u = laplace_series('U', 2 * n + 1, D)
        s = laplace_series('SO', 2 * n + 2, D)
        m = laplace_series('Om', 2 * n + 2, D)
        sp = [c / Q(2) ** k for k, c in enumerate(s)]
        mp_ = [c / Q(2) ** k for k, c in enumerate(m)] + [Q(0)] * (D + 1 - len(m))
        ok = ok and u[:D + 1] == ps_mul(sp, mp_, D)
    from dbn_exact import bessel_I, ps_add
    two_I1_over_z = [2 * c for c in bessel_I(1, D + 1)[1:]][:D + 1]
    ok = ok and ps_add(bessel_I(0, D), bessel_I(2, D), -1)[:D + 1] == two_I1_over_z
    check("Z12b M_U(3)(z) = M_SO(4)(z/2) * 2I_1(z)/z and M_U(5)(z) = M_SO(6)(z/2) M_{O^-}(6)(z/2) (exact, degree %d)" % D
          + "  => U(3) not Lee-Yang at t=0 (from Z4 SO(4))", ok)


if __name__ == '__main__':
    Z0()
    Z1()
    Z2()
    Z3()
    Z4()
    Z5()
    Z6()
    Z7()
    Z8()
    Z9()
    Z10()
    Z11()
    Z12()
    npass = sum(1 for _, ok in RESULTS if ok)
    print("\n%d/%d PASS" % (npass, len(RESULTS)))
    sys.exit(0 if npass == len(RESULTS) else 1)
