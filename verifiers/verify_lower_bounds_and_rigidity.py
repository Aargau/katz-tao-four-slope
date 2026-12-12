"""Standalone pure-stdlib zero-float verifier for lower bounds, domain separation,
finite-support non-attainment, and all-k product chi-square curvature rigidity on C_3c.

Dependencies: Python >= 3.11 standard library ONLY (zero floats, zero numpy/scipy/mpmath).
Encloses natural-logarithm Shannon entropies via outward-rounded integer atanh series at
SCALE = 2^180 (interval width < 10^-50) and certifies positive-definiteness via exact
fraction-free Bareiss symmetric elimination.

Usage:
  python -I -B verifiers/verify_lower_bounds_and_rigidity.py
  python -I -B verifiers/verify_lower_bounds_and_rigidity.py --selftest
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
from functools import cache
import hashlib
import json
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SCALE = 1 << 180
TERMS = 70

EXPECTED_Z_SHA256_PREFIX = "8099f6cc5766ec10"
EXPECTED_FINAB_SHA256_PREFIX = "bd451f8b76a2b4f8"

# Benchmarks from teorth/optimizationproblems constants/3c.md (Dec 2026):
TARGET_J2026_16D = Fraction("1.674894211307116")
TARGET_T2026B_REPLAY = Fraction("1.67489421130711622876434373706")
TARGET_R7_43X43 = Fraction("1.67489421130711623021689017522058245")
TARGET_PIN2026C = Fraction("1.67489421130711623021689080542677732350599601649868588113")
TARGET_OUR_Z_50D_LO = Fraction("1.67489421130711623021689080542677732350600341673185")

TARGET_FINAB_LO = Fraction("1.6780073994137329")
TARGET_FINAB_HI = Fraction("1.6780073994137330")
TARGET_KT_WEIGHTED_Z_LO = Fraction("1.692215021624965802606186076107")
TARGET_KT_WEIGHTED_Z_HI = Fraction("1.692215021624965802606186076108")
TARGET_NONATTAINMENT = Fraction(1707036313, 10**9)

# Stationary dual weights w* = (w_x, w_y, w_s, w_t) for the 73+75-atom curvature certificate:
W_STAR = [
    Fraction("0.437657727194554280664241462969369085218634377088657729609416102851116527297144"),
    Fraction("0.567962654558584917548197095439502186169396389292909182654773591140895454492024"),
    Fraction("0.417401296717554119630287572961152066977235245744096575569092585569199874185339"),
    Fraction("0.251872532836422912374164674056753985140737404606239672536402592576428564440351"),
]
DELTA_GAP = Fraction(1, 256)

# Exact 13-atom Z^2 witness (integer masses summing to 1,000, differences -10..2)
# for normalized Katz-Tao weights lambda_KT = (2/7, 2/7, 2/7, 1/7):
KT_WEIGHTED_13ATOM_Z = [
    (-5, 5, 40),
    (-5, 4, 15),
    (-3, 5, 64),
    (-3, 4, 47),
    (-3, 3, 210),
    (-3, 2, 47),
    (-1, 3, 195),
    (-1, 2, 80),
    (-1, 1, 162),
    (-1, 0, 18),
    (1, 1, 89),
    (1, 0, 21),
    (1, -1, 12),
]


@cache
def _atanh_series(a: int, b: int) -> tuple[int, int]:
    """Outward integer bounds over SCALE for 2 * atanh(a / b), 0 <= a/b <= 1/3."""
    if not (0 <= 3 * a <= b):
        raise ValueError("atanh argument out of range [0, 1/3]")
    num, den = a, b
    acc = 0
    for j in range(TERMS):
        acc += (2 * SCALE * num) // ((2 * j + 1) * den)
        num *= a * a
        den *= b * b
    t = 2 * TERMS + 1
    tail_denom = 4 * t * (3**t)
    tail = (9 * SCALE + tail_denom - 1) // tail_denom
    return acc, acc + TERMS + tail


@cache
def _ln_int(n: int) -> tuple[int, int]:
    """Outward integer bounds over SCALE for ln(n), n >= 1."""
    if n < 1:
        raise ValueError("ln(n) requires n >= 1")
    k = n.bit_length() - 1
    p2 = 1 << k
    lo, hi = _atanh_series(n - p2, n + p2)
    l2_lo, l2_hi = _atanh_series(1, 3)
    return k * l2_lo + lo, k * l2_hi + hi


def entropy_ln_interval(counts: list[int]) -> tuple[Fraction, Fraction]:
    """Outward rational interval [lo, hi] for natural-log Shannon entropy H_ln(counts)."""
    positive = [int(c) for c in counts if int(c) > 0]
    if not positive:
        raise ValueError("empty distribution")
    total = sum(positive)
    lo_tot, hi_tot = _ln_int(total)
    lo = total * lo_tot
    hi = total * hi_tot
    for c in positive:
        c_lo, c_hi = _ln_int(c)
        lo -= c * c_hi
        hi -= c * c_lo
    return Fraction(lo, total * SCALE), Fraction(hi, total * SCALE)


def format_fraction_floor(val: Fraction, digits: int = 50) -> str:
    sc = 10**digits
    q = (val.numerator * sc) // val.denominator
    return f"{q // sc}.{q % sc:0{digits}d}"


def format_fraction_ceil(val: Fraction, digits: int = 50) -> str:
    sc = 10**digits
    q = -((-val.numerator * sc) // val.denominator)
    return f"{q // sc}.{q % sc:0{digits}d}"


def verify_z_73x75_witness(spec: dict, mutant: str | None = None) -> tuple[Fraction, Fraction]:
    """Certify 1D Freiman embedding, d-injectivity, and 50-digit outward enclosure on Z."""
    factors = spec["points"]
    mults = [int(m) for m in spec["multiplicities"]]
    if len(factors) != 2 or any(m <= 0 for m in mults):
        raise AssertionError("invalid multi-factor spec")

    lows = [Fraction(0)] * 5
    highs = [Fraction(0)] * 5
    max_label_abs = 0

    for idx, (pts, mult) in enumerate(zip(factors, mults)):
        hists = [Counter() for _ in range(5)]
        d_seen = set()
        for row in pts:
            x, y, w = int(row[0]), int(row[1]), int(row[2])
            if mutant == "m1_corrupt_z_weight" and idx == 0 and x == 0 and y == 0:
                w *= 10
            if w <= 0:
                raise AssertionError("atom weights must be positive integers")
            d = x - y
            if d in d_seen:
                raise AssertionError(f"factor {idx} is not difference-injective at d={d}")
            d_seen.add(d)
            vals = (x, y, x + y, x + 2 * y, d)
            for v in vals:
                max_label_abs = max(max_label_abs, abs(v))
            for bag, v in zip(hists, vals):
                bag[v] += w
        for k, bag in enumerate(hists):
            lo, hi = entropy_ln_interval(list(bag.values()))
            lows[k] += mult * lo
            highs[k] += mult * hi

    # Verify base-256 single-integer packing separates all signed projection digits (< 128)
    if max_label_abs >= 128:
        raise AssertionError(f"max label magnitude {max_label_abs} exceeds base-256 half-width 128")

    ratio_lo = lows[4] / max(highs[:4])
    ratio_hi = highs[4] / max(lows[:4])
    if not (ratio_lo > TARGET_J2026_16D and ratio_lo > TARGET_T2026B_REPLAY and ratio_lo > TARGET_R7_43X43):
        raise AssertionError("failed to exceed J2026 / T2026b / R7 baselines")
    if not (ratio_lo > TARGET_PIN2026C and ratio_lo >= TARGET_OUR_Z_50D_LO):
        raise AssertionError("failed to exceed Pin2026c 56-digit benchmark")
    return ratio_lo, ratio_hi


def _mod_add(u, v, mod, sign: int = 1, scale_v: int = 1):
    if isinstance(mod, list):
        return tuple((int(a) + sign * scale_v * int(b)) % int(m) for a, b, m in zip(u, v, mod))
    m = int(mod)
    return (int(u) + sign * scale_v * int(v)) % m


def verify_finab_separation_and_weighted_floors(finab_spec: dict, mutant: str | None = None) -> tuple[Fraction, Fraction, Fraction]:
    """Certify finite-abelian 1.6780073994 witness, 2-torsion ray, and Z KT-weighted floor > 1.6913."""
    lows = [Fraction(0)] * 5
    highs = [Fraction(0)] * 5
    for key, power_key in (("a", "n"), ("b", "j")):
        fac = finab_spec[key]
        mod = fac["mod"]
        mult = int(finab_spec[power_key])
        hists = [Counter() for _ in range(5)]
        d_seen = set()
        for x_raw, y_raw, w_raw in fac["atoms"]:
            w = int(w_raw)
            if w <= 0:
                raise AssertionError("nonpositive weight in finab witness")
            x = tuple(int(t) for t in x_raw) if isinstance(mod, list) else int(x_raw)
            y = tuple(int(t) for t in y_raw) if isinstance(mod, list) else int(y_raw)
            s = _mod_add(x, y, mod, +1, 1)
            t = _mod_add(x, y, mod, +1, 2)
            d = _mod_add(x, y, mod, -1, 1)
            if d in d_seen:
                raise AssertionError(f"finab factor {key} is not difference-injective")
            d_seen.add(d)
            for bag, val in zip(hists, (x, y, s, t, d)):
                bag[val] += w
        for k, bag in enumerate(hists):
            lo, hi = entropy_ln_interval(list(bag.values()))
            lows[k] += mult * lo
            highs[k] += mult * hi

    fin_lo = lows[4] / max(highs[:4])
    fin_hi = highs[4] / max(lows[:4])
    if mutant == "m2_claim_finab_above_168":
        if not (fin_lo > Fraction("1.68")):
            raise AssertionError("finab lower bound below mutated 1.68 target")
    if not (TARGET_FINAB_LO <= fin_lo <= fin_hi <= TARGET_FINAB_HI):
        raise AssertionError(f"finab interval [{fin_lo}, {fin_hi}] outside target enclosure")

    # Verify 2-torsion equality ray on G = Z/2Z: X = 0, Y ~ Unif(Z/2Z) => (H_x, H_y, H_s, H_t, D) = (0,1,1,0,1)*ln 2
    # Hence any all-G weighted inequality D <= sum w_pi H_pi requires w_y + w_s >= 1, whereas W_STAR has w_y + w_s < 1:
    wy_plus_ws = W_STAR[1] + W_STAR[2]
    if not (wy_plus_ws < 1):
        raise AssertionError("expected stationary torsion-free w*_y + w*_s < 1")

    # Verify 13-atom Z^2 witness encloses [1.692215021624965802606186076107, ...108] under lambda_KT = (2/7, 2/7, 2/7, 1/7)
    if len({x - y for x, y, _ in KT_WEIGHTED_13ATOM_Z}) != 13 or sum(w for _, _, w in KT_WEIGHTED_13ATOM_Z) != 1000:
        raise AssertionError("13-atom KT-weighted witness failed injectivity or mass-1000 check")
    kt_hists = [Counter() for _ in range(5)]
    for x, y, w in KT_WEIGHTED_13ATOM_Z:
        for bag, val in zip(kt_hists, (x, y, x + y, x + 2 * y, x - y)):
            bag[val] += w
    kt_bounds = [entropy_ln_interval(list(b.values())) for b in kt_hists]
    denom_hi = (2 * kt_bounds[0][1] + 2 * kt_bounds[1][1] + 2 * kt_bounds[2][1] + kt_bounds[3][1]) / 7
    denom_lo = (2 * kt_bounds[0][0] + 2 * kt_bounds[1][0] + 2 * kt_bounds[2][0] + kt_bounds[3][0]) / 7
    kt_ratio_lo = kt_bounds[4][0] / denom_hi
    kt_ratio_hi = kt_bounds[4][1] / denom_lo
    if not (TARGET_KT_WEIGHTED_Z_LO < kt_ratio_lo <= kt_ratio_hi < TARGET_KT_WEIGHTED_Z_HI):
        raise AssertionError(f"KT-weighted Z witness [{kt_ratio_lo}, {kt_ratio_hi}] outside target enclosure")
    return fin_lo, fin_hi, kt_ratio_lo


def verify_finite_support_nonattainment(mutant: str | None = None) -> tuple[Fraction, Fraction]:
    """Certify rational helper balancing laws for the Finite-Support Non-Attainment Theorem (<= 1.707036313)."""
    helpers = [
        (0, [115, 160, 56, 109, 56, 1, 3, 1]),
        (1, [2528638, 0, 4797847, 0, 1881928, 0, 711765, 0, 71849, 0, 7774, 0, 199]),
    ]
    thresholds = []
    target = Fraction(175, 100) if mutant == "m3_inflate_nonattainment_to_175" else TARGET_NONATTAINMENT
    for i, a in helpers:
        c = [Counter() for _ in range(5)]
        for d, m in enumerate(a):
            if not m:
                continue
            x = 2 * ((d + 1) // 3)
            y = x - d
            vals = (x, y, x + y, x + 2 * y, d)
            for k, v in enumerate(vals):
                c[k][v] += m
                c[k][-v] += m
        lo, hi = zip(*(entropy_ln_interval(list(b.values())) for b in c))
        umin = (sum(lo[:4]) - 4 * hi[i]) / 2
        umax = (sum(hi[:4]) - 4 * lo[i]) / 2
        # Confirm every c_j = h_i + u - h_j > 0 and u > 0:
        if not (umin > 0 and lo[i] + umin > max(hi[:4])):
            raise AssertionError(f"helper {i} failed positivity of c_j or u")
        bound = (lo[4] + umin) / (hi[i] + umax)
        if not (bound > target):
            raise AssertionError(f"helper {i} incremental ratio {bound} <= {target}")
        thresholds.append(bound)
    return thresholds[0], thresholds[1]


def _bareiss_posdef(mat: list[list[int]]) -> int:
    """Exact fraction-free symmetric elimination; asserts every leading principal minor > 0."""
    n = len(mat)
    prev = 1
    for i in range(n):
        pivot = mat[i][i]
        if pivot <= 0:
            raise AssertionError(f"nonpositive Bareiss pivot at row {i}: {pivot}")
        for j in range(i + 1, n):
            v = mat[i][j]
            for k in range(j, n):
                q, r = divmod(mat[j][k] * pivot - mat[i][k] * v, prev)
                if r != 0:
                    raise AssertionError("inexact Bareiss division")
                mat[j][k] = q
        prev = pivot
    return n


def verify_all_k_product_curvature(z_spec: dict, mutant: str | None = None) -> tuple[int, int]:
    """Certify KKT log-score residual < 10^-48 and spectral gap delta = 1/256 on both 73- and 75-atom factors."""
    delta = Fraction(1, 4) if mutant == "m4_inflate_curvature_gap_quarter" else DELTA_GAP
    pivots = []
    for f in z_spec["points"]:
        n = len(f)
        den = sum(int(m) for _, _, m in f)
        if len({int(x) - int(y) for x, y, _ in f}) != n:
            raise AssertionError("factor not difference-injective")
        labels = [(int(x), int(y), int(x) + int(y), int(x) + 2 * int(y)) for x, y, _ in f]
        c = [Counter() for _ in W_STAR]
        for vals, (_, _, m) in zip(labels, f):
            for u, b in zip(c, vals):
                u[b] += int(m)
        if not all(entropy_ln_interval(list(u.values()))[0] > 1 for u in c):
            raise AssertionError("marginal entropy below 1 nat")

        def logmass(m_val: int) -> tuple[Fraction, Fraction]:
            a, b = _ln_int(m_val)
            u, v = _ln_int(den)
            return Fraction(a - v, SCALE), Fraction(b - u, SCALE)

        err = Fraction(0)
        for vals, (_, _, m_raw) in zip(labels, f):
            a, b = logmass(int(m_raw))
            lo, hi = -b, -a
            for u, v, t in zip(c, vals, W_STAR):
                l_b, h_b = logmass(u[v])
                lo += l_b * t
                hi += h_b * t
            err = max(err, abs(lo), abs(hi))
        if not (err < Fraction(1, 10**48)):
            raise AssertionError(f"KKT log-score residual {err} >= 10^-48")

        d_diag = [isqrt(int(m)) for _, _, m in f]

        def entry(i: int, j: int) -> int:
            b = Fraction(sum(W_STAR) + delta, den)
            if i == j:
                b += (1 - delta) / int(f[i][2])
            for t, a_l, e_l, u in zip(W_STAR, labels[i], labels[j], c):
                if a_l == e_l:
                    b -= t / u[a_l]
            return int((b * (d_diag[i] * d_diag[j] * 10**12)) // 1) - (n if i == j else 0)

        mat = [[entry(i, j) if j >= i else 0 for j in range(n)] for i in range(n)]
        pivots.append(_bareiss_posdef(mat))
    return pivots[0], pivots[1]


def run_selftest(z_spec: dict, finab_spec: dict) -> None:
    mutants = [
        ("m1_corrupt_z_weight", lambda: verify_z_73x75_witness(z_spec, mutant="m1_corrupt_z_weight")),
        ("m2_claim_finab_above_168", lambda: verify_finab_separation_and_weighted_floors(finab_spec, mutant="m2_claim_finab_above_168")),
        ("m3_inflate_nonattainment_to_175", lambda: verify_finite_support_nonattainment(mutant="m3_inflate_nonattainment_to_175")),
        ("m4_inflate_curvature_gap_quarter", lambda: verify_all_k_product_curvature(z_spec, mutant="m4_inflate_curvature_gap_quarter")),
    ]
    for name, fn in mutants:
        killed = False
        try:
            fn()
        except AssertionError:
            killed = True
        if not killed:
            raise RuntimeError(f"SELFTEST FAILURE: mutant {name} survived!")
    print(f"  [SELFTEST PASS] Killed {len(mutants)}/{len(mutants)} injected falsehood mutants.")


def main() -> None:
    selftest = "--selftest" in sys.argv[1:]
    z_bytes = (HERE / "witness_z_73x75.json").read_bytes().replace(b"\r\n", b"\n")
    finab_bytes = (HERE / "witness_finab_1678.json").read_bytes().replace(b"\r\n", b"\n")
    z_sha = hashlib.sha256(z_bytes).hexdigest()
    finab_sha = hashlib.sha256(finab_bytes).hexdigest()
    if not (z_sha.startswith(EXPECTED_Z_SHA256_PREFIX) and finab_sha.startswith(EXPECTED_FINAB_SHA256_PREFIX)):
        raise AssertionError("witness SHA-256 digest mismatch")
    z_spec = json.loads(z_bytes.decode("utf-8"))
    finab_spec = json.loads(finab_bytes.decode("utf-8"))

    z_lo, z_hi = verify_z_73x75_witness(z_spec)
    print(f"[PASS] 73+75-atom Z lower bound (sha256={z_sha[:16]}): [{format_fraction_floor(z_lo, 50)}, {format_fraction_ceil(z_hi, 50)}] (beats Pin2026c)")

    fin_lo, fin_hi, kt_lo = verify_finab_separation_and_weighted_floors(finab_spec)
    print(f"[PASS] Finite-abelian lower bound (sha256={finab_sha[:16]}): [{format_fraction_floor(fin_lo, 16)}, {format_fraction_ceil(fin_hi, 16)}]; 2-torsion w*_y+w*_s < 1; Z KT-weighted >= {format_fraction_floor(kt_lo, 16)}")

    h0, h1 = verify_finite_support_nonattainment()
    print(f"[PASS] Finite-Support Non-Attainment helpers certified: ({format_fraction_floor(h0, 9)}, {format_fraction_floor(h1, 9)}) > 1.707036313")

    p0, p1 = verify_all_k_product_curvature(z_spec)
    print(f"[PASS] All-k Product chi^2 Curvature Certificate: ({p0}/73, {p1}/75) positive Bareiss pivots at delta = 1/256, score err < 10^-48")

    if selftest:
        run_selftest(z_spec, finab_spec)


if __name__ == "__main__":
    main()
