"""dbn_exact.py -- zero-float exact-rational engine for ORO #1 (de Bruijn-Newman constants of
Haar trace laws and of the Bessel / sphere family).

Everything here is pure fractions.Fraction arithmetic.  No float literal, no float() call, no
math / numpy / mpmath import (checked by verify_zero_float.py through the AST).

Objects
-------
* A symmetric probability law mu on [-R, R] is given by its exact even moments m_{2n}.
* F_t(y) = int e^{t x^2} cos(y x) dmu(x)   (Fourier transform of the Gaussian-tilted law; the
  normalisation Z_t > 0 is irrelevant for zeros and for the sign of the Laguerre expression).
* Laguerre expression L_t(y) = F'(y)^2 - F(y) F''(y).  Every function of the Laguerre-Polya class
  satisfies L >= 0 on the real line, so L_t(y0) < 0 at one rational y0 certifies that F_t has a
  non-real zero.  By de Bruijn (1950) real-rootedness is inherited upward in t, hence
  L_{t0}(y0) < 0 certifies the rigorous lower bound Lambda > t0.
"""
from fractions import Fraction as Q

ONE = Q(1)


# ----------------------------------------------------------------------------- small utilities
def fact(n):
    r = 1
    for k in range(2, n + 1):
        r *= k
    return r


def poch(a, n):
    r = ONE
    for k in range(n):
        r *= (a + k)
    return r


def exp_upper(a, J):
    """Rational upper bound for e^a (a >= 0) and the Taylor remainder bound tau_J >= sum_{j>J} a^j/j!."""
    a = Q(a)
    s = Q(0)
    term = ONE
    for j in range(J + 1):
        if j > 0:
            term = term * a / j
        s += term
    nxt = term * a / (J + 1)
    assert a < J + 2
    tau = nxt / (1 - a / (J + 2))
    return s + tau, tau


# ----------------------------------------------------------------------------- moment sources
def bessel_moment(nu):
    """Even moments of the normalised weight (1-x^2)^(nu-1/2) on [-1,1]:  m_{2n} = (1/2)_n/(nu+1)_n.
    nu = 0: arcsine law (Re Tr U, U in U(1));  nu = 1: semicircle (Tr U / 2, U in SU(2));
    nu = (d-2)/2: coordinate projection of the uniform law on the sphere S^{d-1}."""
    nu = Q(nu)
    cache = {}

    def m(n):
        if n not in cache:
            cache[n] = poch(Q(1, 2), n) / poch(nu + 1, n)
        return cache[n]
    return m


# truncated power series in z, as lists of Fractions (index = degree)
def ps_mul(a, b, D):
    c = [Q(0)] * (D + 1)
    for i, ai in enumerate(a):
        if ai == 0 or i > D:
            continue
        for j in range(min(len(b), D + 1 - i)):
            bj = b[j]
            if bj:
                c[i + j] += ai * bj
    return c


def ps_add(a, b, s=1):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + s * (b[i] if i < len(b) else 0) for i in range(n)]


def bessel_I(n, D, scale=ONE):
    """Series of I_n(scale*z) up to degree D (n any integer; I_{-n} = I_n)."""
    n = abs(n)
    c = [Q(0)] * (D + 1)
    j = 0
    while 2 * j + n <= D:
        c[2 * j + n] = (scale / 2) ** (2 * j + n) / (fact(j) * fact(j + n))
        j += 1
    return c


def ps_det(Mx, D):
    """Determinant of a matrix of power series (Laplace expansion along the first row)."""
    n = len(Mx)
    if n == 0:
        return [ONE]
    if n == 1:
        return Mx[0][0][:D + 1]
    out = [Q(0)] * (D + 1)
    for k in range(n):
        minor = [row[:k] + row[k + 1:] for row in Mx[1:]]
        term = ps_mul(Mx[0][k], ps_det(minor, D), D)
        out = ps_add(out, term, 1 if k % 2 == 0 else -1)
    return out[:D + 1]


def ps_exp_lin(c, D):
    """Series of exp(c z)."""
    return [Q(c) ** k / fact(k) for k in range(D + 1)]


def laplace_series(G, N, D):
    """Exact power series (degree <= D) of M_G(z) = int_G exp(z Re Tr U) dU  (Weyl integration
    formula + Andreief / Gessel identities; I_n = modified Bessel functions).
      U(N)   : det[I_{j-k}(z)]                                    (Gross-Witten / Gessel)
      SU(N)  : sum_l det[I_{j-k+l}(z)]
      Sp(n)  : det[I_{j-k}(2z) - I_{j+k+2}(2z)]_{j,k<n}           (here N = n, U in Sp(2n) subset U(2n))
      SO(2n) : det[(I_{j-k}(2z) + I_{j+k}(2z)) c_j c_k / 2], c_0 = 1, c_j^2 = 2
      SO(2n+1): e^z det[I_{j-k}(2z) - I_{j+k+1}(2z)]
      O(N)   : (M_SO(N) + M_{O^-}(N))/2,
               M_{O^-}(2n) = det[I_{j-k}(2z) - I_{j+k+2}(2z)]_{j,k<n-1},
               M_{O^-}(2n+1) = e^{-z} det[I_{j-k}(2z) + I_{j+k+1}(2z)]_{j,k<n}
    """
    two = Q(2)
    if G == 'U':
        return ps_det([[bessel_I(j - k, D) for k in range(N)] for j in range(N)], D)
    if G == 'SU':
        out = [Q(0)] * (D + 1)
        L = D // N + 1
        for l in range(-L, L + 1):
            out = ps_add(out, ps_det([[bessel_I(j - k + l, D) for k in range(N)] for j in range(N)], D))
        return out[:D + 1]
    if G == 'Sp':
        n = N
        return ps_det([[ps_add(bessel_I(j - k, D, two), bessel_I(j + k + 2, D, two), -1)
                        for k in range(n)] for j in range(n)], D)
    if G == 'SO' and N % 2 == 0:
        n = N // 2
        # c_j c_k / 2 with c_0 = 1, c_j = sqrt2: entries are rational after a similarity:
        # use c_j c_k/2 -> d_jk with d_00 = 1, d_0k = d_j0 = 1/2 * (sqrt2) ... avoid sqrt2 by the
        # similarity diag(c) -- determinant equals det[(I_{j-k}+I_{j+k}) w_k] with w_0 = 1/2, w_k = 1.
        return ps_det([[[x * (Q(1, 2) if k == 0 else ONE) for x in
                         ps_add(bessel_I(j - k, D, two), bessel_I(j + k, D, two))]
                        for k in range(n)] for j in range(n)], D)
    if G == 'SO':
        n = N // 2
        d = ps_det([[ps_add(bessel_I(j - k, D, two), bessel_I(j + k + 1, D, two), -1)
                     for k in range(n)] for j in range(n)], D)
        return ps_mul(ps_exp_lin(1, D), d, D)
    if G == 'Om':  # O^-(N)
        if N % 2 == 0:
            n = N // 2
            return ps_det([[ps_add(bessel_I(j - k, D, two), bessel_I(j + k + 2, D, two), -1)
                            for k in range(n - 1)] for j in range(n - 1)], D)
        n = N // 2
        d = ps_det([[ps_add(bessel_I(j - k, D, two), bessel_I(j + k + 1, D, two))
                     for k in range(n)] for j in range(n)], D)
        return ps_mul(ps_exp_lin(-1, D), d, D)
    if G == 'O':
        a = laplace_series('SO', N, D)
        b = laplace_series('Om', N, D)
        a = a + [Q(0)] * (D + 1 - len(a))
        b = b + [Q(0)] * (D + 1 - len(b))
        return [(x + y) / 2 for x, y in zip(a, b)]
    raise ValueError(G)


def group_moment(G, N, D):
    """Exact moments m_k = E[(Re Tr U)^k] = k! [z^k] M_G(z), returned as m(n) -> m_{2n}."""
    s = laplace_series(G, N, D)
    mom = [s[k] * fact(k) for k in range(len(s))]

    def m(n):
        if 2 * n >= len(mom):
            raise IndexError("moment degree %d beyond series degree %d" % (2 * n, len(mom) - 1))
        return mom[2 * n]
    return m, mom


# ----------------------------------------------------------------------------- interval Laguerre
def laguerre_upper(m, R, t, y, K, J):
    """Rigorous upper bound for L_t(y) = F'^2 - F F'' of F_t(y) = int e^{t x^2} cos(yx) dmu,
    mu symmetric on [-R, R] with even moments m(n) = m_{2n} (|m_{2n}| <= R^{2n}).
    Truncations: k <= K in the y-series, j <= J in the t-series.  Returns (Lhi, (F, F', F''), errors)."""
    R = Q(R)
    t = Q(t)
    y = Q(y)
    a = abs(t) * R * R
    if J == 0 and t == 0:
        E, tau = ONE, Q(0)
    else:
        E, tau = exp_upper(a, J)
    mu = []
    for k in range(K + 1):
        s = Q(0)
        tj = ONE
        for j in range(J + 1):
            if j > 0:
                tj = tj * t / j
            s += tj * m(k + j)
        mu.append(s)
    vals, errs = [], []
    for d in range(3):
        v = Q(0)
        e = Q(0)
        for k in range(K + 1):
            if 2 * k < d:
                continue
            c = y ** (2 * k - d) / fact(2 * k - d)
            sgn = -1 if k % 2 else 1
            v += sgn * c * mu[k]
            e += c * R ** (2 * k) * tau
        # tail k > K
        k0 = K + 1
        q0 = (R * y) ** (2 * k0 - d) / fact(2 * k0 - d)
        rho = (R * y) ** 2 / ((2 * k0 - d + 1) * (2 * k0 - d + 2))
        assert rho < 1
        e += R ** d * q0 / (1 - rho) * E
        vals.append(v)
        errs.append(e)
    (F, F1, F2), (eF, e1, e2) = vals, errs
    # interval arithmetic
    lo1, hi1 = F1 - e1, F1 + e1
    sq_hi = max(lo1 * lo1, hi1 * hi1)
    prods = [(F + s1 * eF) * (F2 + s2 * e2) for s1 in (-1, 1) for s2 in (-1, 1)]
    Lhi = sq_hi - min(prods)
    return Lhi, vals, errs


def F_interval(m, R, t, y, K, J):
    """Rigorous enclosure [lo, hi] of F_t(y) (same truncation scheme)."""
    Lhi, vals, errs = laguerre_upper(m, R, t, y, K, J)
    return vals[0] - errs[0], vals[0] + errs[0]
