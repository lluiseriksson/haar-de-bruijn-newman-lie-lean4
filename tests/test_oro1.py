"""pytest -W error tests for ORO #1 (run from the deliverable root: python3 -m pytest -W error -q tests)."""
import os
import sys
import subprocess
from fractions import Fraction as Q

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'verify'))

from dbn_exact import bessel_moment, group_moment, laplace_series, laguerre_upper, ps_mul  # noqa: E402


def test_catalan_su2():
    _, mom = group_moment('SU', 2, 16)
    cat = [1, 1, 2, 5, 14, 42, 132, 429, 1430]
    assert [mom[2 * n] for n in range(9)] == cat


def test_bessel_weight_matches_groups():
    b1 = bessel_moment(1)
    _, mom = group_moment('SU', 2, 12)
    assert all(mom[2 * n] == 4 ** n * b1(n) for n in range(7))
    b0 = bessel_moment(0)
    _, mom = group_moment('U', 1, 12)
    assert all(mom[2 * n] == b0(n) for n in range(7))


def test_center_obstruction_moments():
    _, su3 = group_moment('SU', 3, 3)
    _, so3 = group_moment('SO', 3, 3)
    assert su3[1] == 0 and su3[3] == Q(1, 4)
    assert so3[1] == 0 and so3[3] == 1


def test_symmetric_groups_odd_moments_vanish():
    for G, N in [('U', 3), ('SU', 4), ('Sp', 2), ('SO', 6), ('O', 3)]:
        _, mom = group_moment(G, N, 7)
        assert all(mom[k] == 0 for k in (1, 3, 5, 7))


def test_unitary_orthogonal_factorization():
    D = 16
    for n in (1, 2):
        a = laplace_series('U', 2 * n, D)
        s = laplace_series('SO', 2 * n + 1, D)
        sp = [c / Q(2) ** k for k, c in enumerate(s)]
        sm = [c * (-1) ** k / Q(2) ** k for k, c in enumerate(s)]
        assert a[:D + 1] == ps_mul(sp, sm, D)


def test_laguerre_violation_u2_t0():
    m, _ = group_moment('U', 2, 124)
    Lhi, _, _ = laguerre_upper(m, 2, 0, Q(77, 25), 60, 0)
    assert Lhi < 0


def test_su2_lower_bound_certificate():
    m = bessel_moment(1)
    Lhi, _, errs = laguerre_upper(m, 1, Q(-23065337, 10 ** 7), Q(73049, 10 ** 4), 60, 60)
    assert Lhi < 0 and max(errs) < Q(1, 10 ** 40)


def test_laguerre_nonnegative_for_real_rooted_example():
    # at t = 0 and nu = 1, F = J_1(y)/y-type function is Laguerre-Polya: L >= 0 at sample points
    m = bessel_moment(1)
    for y in (Q(1), Q(3), Q(73049, 10 ** 4)):
        Lhi, (F, F1, F2), errs = laguerre_upper(m, 1, 0, y, 60, 0)
        assert F1 * F1 - F * F2 > max(errs) * 10


def test_mp50_su2_value():
    import mpmath as mp
    from dbn_mp import collide
    mp.mp.dps = 30
    t, y = collide(1, -2.30653, 7.3048)
    assert abs(t / 4 - mp.mpf('-0.576633401208941533683151184018')) < mp.mpf(10) ** -25


def test_half_integer_collision_at_two_pi():
    import mpmath as mp
    from dbn_mp import collide
    mp.mp.dps = 30
    t, y = collide(mp.mpf(1) / 2, -2.3212, 6.2832)
    assert abs(y - 2 * mp.pi) < mp.mpf(10) ** -25
    a = mp.findroot(lambda a: mp.re(mp.erf(mp.sqrt(a) + 1j * mp.pi / mp.sqrt(a))), -t)
    assert abs(a + t) < mp.mpf(10) ** -25


def test_verifier_ast_clean():
    from verify_zero_float import ast_audit
    for f in ('verify_zero_float.py', 'dbn_exact.py'):
        assert ast_audit(os.path.join(ROOT, 'verify', f)) == (0, 0, 0)


# ------------------------------------------------------------------ V2: UMO #1 and UMO #2
def test_centrosymmetric_toeplitz_split():
    from verify_zero_float import det_q
    for n in range(1, 5):
        a = [Q((7 * m * m + 3 * m + 1) % 11 - 5, m + 1) for m in range(2 * n)]
        T = [[a[abs(j - k)] for k in range(2 * n)] for j in range(2 * n)]
        Pp = [[a[abs(j - k)] + a[j + k + 1] for k in range(n)] for j in range(n)]
        Pm = [[a[abs(j - k)] - a[j + k + 1] for k in range(n)] for j in range(n)]
        assert det_q(T) == det_q(Pp) * det_q(Pm)


def test_factorization_n4():
    D = 12
    a = laplace_series('U', 8, D)
    s = laplace_series('SO', 9, D)
    sp = [c / Q(2) ** k for k, c in enumerate(s)]
    sm = [c * (-1) ** k / Q(2) ** k for k, c in enumerate(s)]
    assert a[:D + 1] == ps_mul(sp, sm, D)


def test_morse_bott_hessian_so5():
    from verify_zero_float import matmul, trace
    u = [Q(1), Q(-2), Q(3, 2), Q(1, 3)]
    A = [[Q(0), Q(1), Q(-2), Q(1, 2)], [Q(-1), Q(0), Q(3), Q(0)], [Q(2), Q(-3), Q(0), Q(5)], [Q(-1, 2), Q(0), Q(-5), Q(0)]]
    X = [[Q(0)] + [-x for x in u]] + [[u[i]] + A[i] for i in range(4)]
    U0 = [[Q(1) if i == j == 0 else Q(-1) if i == j else Q(0) for j in range(5)] for i in range(5)]
    assert trace(matmul(U0, X)) == 0
    assert trace(matmul(U0, matmul(X, X))) == sum(x * x for r in A for x in r) > 0
    Xu = [[Q(0)] + [-x for x in u]] + [[u[i]] + [Q(0)] * 4 for i in range(4)]
    assert trace(matmul(U0, matmul(Xu, Xu))) == 0


def test_verifier_v2_items_pass():
    import verify_zero_float as v
    v.RESULTS.clear()
    v.Z9()
    v.Z11()
    assert v.RESULTS and all(ok for _, ok in v.RESULTS)
