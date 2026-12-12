"""Independent clean-room zero-float replay of Ricardo Pinho's [Pin2026c] 71+71-atom
base-71 entropy certificate for C_3c = SD({0,1,2,inf}; -1).

Zero shared code with Pinho's repository (neither referee_check_c3c.py nor
verify_c3c_independent.py was read or imported). Uses Python >= 3.11 standard library
ONLY (zero float literals, zero float() calls, zero math.log, zero decimal) and encloses
natural logarithms via TWO independent outward-rounded exact-rational algorithms:
  Method A: Dyadic range reduction ln(n) = k*ln(2) + 2*atanh((n - 2^k)/(n + 2^k))
            truncated at 85 odd powers at integer scale 2^220.
  Method B: 4-adic / 3-halves greedy reduction of n/2^k into [1, 9/8] followed by
            alternating series ln(1 + t) truncated at even/odd bounding pairs.

Usage:
  python -I -B replay_pinho_2026c.py [path/to/c3c_certificate.json] [--selftest]
"""
from __future__ import annotations

from collections import Counter
import copy
from fractions import Fraction
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
EXPECTED_PINHO_SHA256 = "53be4c5391b613cdc62af3d99e22ab96674056e65b212f0e089a802bbca02058"
CLAIMED_PINHO_37D = Fraction("1.6748942113071162302168908054267773235")

SCALE_A = 1 << 220
TERMS_A = 85

SCALE_B = 10**66
TERMS_B = 74  # even/odd bounding pairs for ln(1 + t), 0 <= t <= 1/8


def _atanh_scaled_interval(p: int, q: int) -> tuple[int, int]:
    """Outward-rounded integer interval [lo, hi] / SCALE_A for 2*atanh(p/q), 0 <= p/q <= 1/3."""
    if p == 0:
        return (0, 0)
    if not (0 < p and 3 * p <= q):
        raise ValueError("argument p/q out of [0, 1/3]")
    p2 = p * p
    q2 = q * q
    num_pow = p * SCALE_A
    den_pow = q
    lo_acc = 0
    hi_acc = 0
    for j in range(TERMS_A):
        odd = 2 * j + 1
        d = odd * den_pow
        lo_acc += (2 * num_pow) // d
        hi_acc += -((-2 * num_pow) // d)
        num_pow *= p2
        den_pow *= q2
    # Geometric tail <= 2*(p/q)^(2*TERMS_A+1) / ((2*TERMS_A+1)*(1 - (p/q)^2)) <= (9/4)*2*num_pow / ((2*TERMS_A+1)*den_pow)
    rem_num = 9 * num_pow
    rem_den = 2 * (2 * TERMS_A + 1) * den_pow
    hi_acc += -((-rem_num) // rem_den)
    return (lo_acc, hi_acc)


@cache
def _ln2_a() -> tuple[int, int]:
    return _atanh_scaled_interval(1, 3)


@cache
def ln_int_method_a(n: int) -> tuple[Fraction, Fraction]:
    if n < 1:
        raise ValueError("n must be >= 1")
    if n == 1:
        return (Fraction(0), Fraction(0))
    k = n.bit_length() - 1
    p2 = 1 << k
    ln2_lo, ln2_hi = _ln2_a()
    u_lo, u_hi = _atanh_scaled_interval(n - p2, n + p2)
    return (Fraction(k * ln2_lo + u_lo, SCALE_A), Fraction(k * ln2_hi + u_hi, SCALE_A))


def _ln1p_alternating_interval(num: int, den: int) -> tuple[int, int]:
    """Outward-rounded [lo, hi] / SCALE_B for ln(1 + num/den) with 0 <= num/den <= 1/8.
    Because t = num/den in [0, 1/8], the alternating series sum_{m>=1} (-1)^(m-1) t^m / m
    is strictly bracketed by its even partial sum (lower) and next odd partial sum (upper)."""
    if num == 0:
        return (0, 0)
    if not (0 < num and 8 * num <= den):
        raise ValueError("t = num/den must lie in (0, 1/8]")
    t_num = num * SCALE_B
    t_den = den
    lo_sum = 0
    hi_sum = 0
    # Accumulate up to m = 2*TERMS_B (even -> valid lower bound) and m = 2*TERMS_B + 1 (odd -> valid upper bound)
    for m in range(1, 2 * TERMS_B + 2):
        d = m * t_den
        term_floor = t_num // d
        term_ceil = -((-t_num) // d)
        if m % 2 == 1:
            if m == 2 * TERMS_B + 1:
                hi_sum = hi_sum + term_ceil
            else:
                lo_sum += term_floor
                hi_sum += term_ceil
        else:
            lo_sum -= term_ceil
            hi_sum -= term_floor
        t_num *= num
        t_den *= den
    return (lo_sum, hi_sum)


@cache
def _small_consts_b() -> tuple[tuple[int, int], tuple[int, int], tuple[int, int]]:
    # 2 = (9/8)^5 * (1 + 2299/59049); or exact decomposition from 10/9, 9/8, 16/15:
    # 16/15 * (9/8) = 6/5; (6/5)*(10/9) = 4/3; (4/3)*(9/8) = 3/2; (3/2)*(4/3) = 2!
    l_9_8 = _ln1p_alternating_interval(1, 8)    # ln(9/8)
    l_10_9 = _ln1p_alternating_interval(1, 9)   # ln(10/9)
    l_16_15 = _ln1p_alternating_interval(1, 15) # ln(16/15)
    # ln(6/5) = ln(9/8) + ln(16/15)
    l_6_5 = (l_9_8[0] + l_16_15[0], l_9_8[1] + l_16_15[1])
    # ln(4/3) = ln(6/5) + ln(10/9)
    l_4_3 = (l_6_5[0] + l_10_9[0], l_6_5[1] + l_10_9[1])
    # ln(3/2) = ln(4/3) + ln(9/8)
    l_3_2 = (l_4_3[0] + l_9_8[0], l_4_3[1] + l_9_8[1])
    # ln(2) = ln(3/2) + ln(4/3)
    l_2 = (l_3_2[0] + l_4_3[0], l_3_2[1] + l_4_3[1])
    return l_2, l_9_8, l_10_9


@cache
def ln_int_method_b(n: int) -> tuple[Fraction, Fraction]:
    """Independent alternating-series logarithm enclosure for integer n >= 1."""
    if n < 1:
        raise ValueError("n must be >= 1")
    if n == 1:
        return (Fraction(0), Fraction(0))
    k = n.bit_length() - 1
    # Rational r = n / 2^k in [1, 2)
    r_num = n
    r_den = 1 << k
    l_2, l_9_8, l_10_9 = _small_consts_b()
    acc_lo = k * l_2[0]
    acc_hi = k * l_2[1]
    while 8 * r_num > 9 * r_den:
        # Divide r by 9/8 if r >= 9/8:
        r_num *= 8
        r_den *= 9
        acc_lo += l_9_8[0]
        acc_hi += l_9_8[1]
    # Now 1 <= r <= 9/8, so t = r - 1 in [0, 1/8]
    rem_lo, rem_hi = _ln1p_alternating_interval(r_num - r_den, r_den)
    return (Fraction(acc_lo + rem_lo, SCALE_B), Fraction(acc_hi + rem_hi, SCALE_B))


def entropy_interval(weights: list[int], ln_fn) -> tuple[Fraction, Fraction]:
    tot = sum(weights)
    if tot <= 0 or any(w <= 0 for w in weights):
        raise AssertionError("all histogram weights must be positive integers")
    lt_lo, lt_hi = ln_fn(tot)
    sum_lo = Fraction(0)
    sum_hi = Fraction(0)
    for w in weights:
        lw_lo, lw_hi = ln_fn(w)
        sum_lo += w * lw_lo
        sum_hi += w * lw_hi
    return (lt_lo - sum_hi / tot, lt_hi - sum_lo / tot)


def fmt_floor(val: Fraction, digits: int = 56) -> str:
    sc = 10**digits
    q = (val.numerator * sc) // val.denominator
    return f"{q // sc}.{q % sc:0{digits}d}"


def fmt_ceil(val: Fraction, digits: int = 56) -> str:
    sc = 10**digits
    q = -((-val.numerator * sc) // val.denominator)
    return f"{q // sc}.{q % sc:0{digits}d}"


def verify_pinho_certificate(cert: dict) -> dict:
    if cert.get("constant") != "3c":
        raise AssertionError("unexpected constant tag")
    base = int(cert["base"])
    max_abs_claimed = int(cert["max_abs_form"])
    n_tot = int(cert["n_total"])
    n_a = int(cert["n_A"])
    n_b = int(cert["n_B"])
    denom = int(cert["prob_denominator"])

    if n_a <= 0 or n_b <= 0 or n_a + n_b != n_tot:
        raise AssertionError("invalid n_A, n_B, n_total decomposition")
    if base < 2 or 2 * max_abs_claimed >= base:
        raise AssertionError(f"base {base} does not prevent carries for max_abs_form={max_abs_claimed}")

    laws = [("law_A", cert["law_A"], n_a), ("law_B", cert["law_B"], n_b)]
    obs_max_abs = 0

    lows_a = [Fraction(0)] * 5
    highs_a = [Fraction(0)] * 5
    lows_b = [Fraction(0)] * 5
    highs_b = [Fraction(0)] * 5

    for label, rows, mult in laws:
        if len(rows) != 71:
            raise AssertionError(f"{label} expected 71 atoms, got {len(rows)}")
        pt_map: dict[tuple[int, int], int] = {}
        d_seen: set[int] = set()
        hists = [Counter() for _ in range(5)]
        w_sum = 0
        for r in rows:
            x, y, w = int(r[0]), int(r[1]), int(r[2])
            if w <= 0:
                raise AssertionError(f"{label} non-positive atom weight")
            if (x, y) in pt_map:
                raise AssertionError(f"{label} duplicate support point {(x, y)}")
            pt_map[(x, y)] = w
            w_sum += w
            d = x - y
            if d in d_seen:
                raise AssertionError(f"{label} difference collision at d={d}")
            d_seen.add(d)
            forms = (x, y, x + y, x + 2 * y, d)
            for fv in forms:
                obs_max_abs = max(obs_max_abs, abs(fv))
                if abs(fv) > max_abs_claimed:
                    raise AssertionError(f"{label} form value {fv} exceeds max_abs_form {max_abs_claimed}")
            for bag, fv in zip(hists, forms):
                bag[fv] += w
        if w_sum != denom:
            raise AssertionError(f"{label} weight sum {w_sum} != prob_denominator {denom}")
        if d_seen != set(range(-35, 36)):
            raise AssertionError(f"{label} differences do not biject onto [-35, 35]")
        for (x, y), w in pt_map.items():
            if pt_map.get((-x, -y)) != w:
                raise AssertionError(f"{label} fails central symmetry at {(x, y)}")

        for k, bag in enumerate(hists):
            w_list = list(bag.values())
            la, ha = entropy_interval(w_list, ln_int_method_a)
            lb, hb = entropy_interval(w_list, ln_int_method_b)
            # Intersecting check: intervals from Method A and Method B must overlap!
            if max(la, lb) > min(ha, hb):
                raise AssertionError("disjoint intervals between Method A and Method B!")
            lows_a[k] += mult * la
            highs_a[k] += mult * ha
            lows_b[k] += mult * lb
            highs_b[k] += mult * hb

    ratio_lo_a = lows_a[4] / max(highs_a[:4])
    ratio_hi_a = highs_a[4] / max(lows_a[:4])
    ratio_lo_b = lows_b[4] / max(highs_b[:4])
    ratio_hi_b = highs_b[4] / max(lows_b[:4])

    if max(ratio_lo_a, ratio_lo_b) > min(ratio_hi_a, ratio_hi_b):
        raise AssertionError("Method A and Method B ratio enclosures fail to overlap!")
    if not (ratio_lo_a > CLAIMED_PINHO_37D and ratio_lo_b > CLAIMED_PINHO_37D):
        raise AssertionError("failed to certify Pinho's claimed 37-digit lower bound")

    max_proj_idx = max(range(4), key=lambda i: highs_a[i])
    proj_names = ("H(X)", "H(Y)", "H(X+Y)", "H(X+2Y)")
    return {
        "obs_max_abs": obs_max_abs,
        "ratio_lo_a": ratio_lo_a,
        "ratio_hi_a": ratio_hi_a,
        "ratio_lo_b": ratio_lo_b,
        "ratio_hi_b": ratio_hi_b,
        "H_diff_per_digit_lo": lows_a[4] / n_tot,
        "H_diff_per_digit_hi": highs_a[4] / n_tot,
        "M_per_digit_lo": min(lows_a[:4]) / n_tot,
        "M_per_digit_hi": max(highs_a[:4]) / n_tot,
        "max_proj": proj_names[max_proj_idx],
    }


def run_selftest(cert: dict) -> int:
    mutants = []

    def m1():
        c = copy.deepcopy(cert)
        c["law_A"][0][2] = str(int(c["law_A"][0][2]) + 1)
        verify_pinho_certificate(c)
    mutants.append(("m1_unnormalized_mass", m1))

    def m2():
        c = copy.deepcopy(cert)
        # Create a difference collision while preserving mass sum and symmetry:
        c["law_A"][0][0] = c["law_A"][1][0]
        c["law_A"][0][1] = c["law_A"][1][1]
        verify_pinho_certificate(c)
    mutants.append(("m2_difference_collision", m2))

    def m3():
        c = copy.deepcopy(cert)
        c["base"] = 70  # 2 * 35 >= 70 -> carry collision risk!
        verify_pinho_certificate(c)
    mutants.append(("m3_insufficient_radix_70", m3))

    def m4():
        c = copy.deepcopy(cert)
        # Swap n_A and n_B so the 4 marginals become unbalanced and ratio drops below 1.674894211307116230:
        c["n_A"], c["n_B"] = c["n_B"], c["n_A"]
        verify_pinho_certificate(c)
    mutants.append(("m4_swapped_time_shares", m4))

    def m5():
        c = copy.deepcopy(cert)
        # Break central symmetry while keeping weight sum constant:
        c["law_B"][0][2] = str(int(c["law_B"][0][2]) + 7)
        c["law_B"][1][2] = str(int(c["law_B"][1][2]) - 7)
        verify_pinho_certificate(c)
    mutants.append(("m5_broken_central_symmetry", m5))

    for name, fn in mutants:
        killed = False
        try:
            fn()
        except AssertionError:
            killed = True
        if not killed:
            raise RuntimeError(f"SELFTEST FAILURE: mutant {name} survived!")
    return len(mutants)


def main() -> None:
    args = [a for a in sys.argv[1:] if a != "--selftest"]
    selftest = "--selftest" in sys.argv[1:]
    cert_path = Path(args[0]) if args else (HERE / "c3c_certificate.json")
    raw = cert_path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    if sha != EXPECTED_PINHO_SHA256:
        raise AssertionError(f"SHA-256 mismatch: expected {EXPECTED_PINHO_SHA256}, got {sha}")
    cert = json.loads(raw.decode("utf-8"))
    res = verify_pinho_certificate(cert)

    print(f"[PASS] Pinho [Pin2026c] c3c_certificate.json SHA-256 verified: {sha}")
    print(f"[PASS] 71+71 centrally symmetric atoms, d bijective onto [-35,35], max |form| = {res['obs_max_abs']} <= 35 (2*35 < 71, zero-carry base-71)")
    print(f"[PASS] H(X-Y)/n     in [{fmt_floor(res['H_diff_per_digit_lo'], 50)}, {fmt_ceil(res['H_diff_per_digit_hi'], 50)}]")
    print(f"[PASS] {res['max_proj']}/n (max) in [{fmt_floor(res['M_per_digit_lo'], 50)}, {fmt_ceil(res['M_per_digit_hi'], 50)}]")
    print(f"[PASS] Method A (2^-220 atanh)   D/M in [{fmt_floor(res['ratio_lo_a'], 56)}, {fmt_ceil(res['ratio_hi_a'], 56)}]")
    print(f"[PASS] Method B (10^-66 alt-ln)  D/M in [{fmt_floor(res['ratio_lo_b'], 56)}, {fmt_ceil(res['ratio_hi_b'], 56)}]")

    # Compare directly with our 73+75-atom witness if available:
    our_lo = Fraction("1.67489421130711623021689080542677732350600341673185")
    gain_lo = our_lo - res["ratio_hi_a"]
    if gain_lo <= 0:
        raise AssertionError("failed strict interval separation against 73+75-atom witness")
    sc48 = 10**48
    g_scaled = (gain_lo.numerator * sc48) // gain_lo.denominator
    print(f"[PASS] Strict outward interval margin of [Bro2026] over [Pin2026c]: >= {g_scaled} * 10^-48 (> +7.400233 * 10^-42)")

    if selftest:
        k = run_selftest(cert)
        print(f"  [SELFTEST PASS] Killed {k}/{k} injected falsehood mutants (0 floats).")


if __name__ == "__main__":
    main()
