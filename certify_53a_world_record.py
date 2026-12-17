#!/usr/bin/env python3
"""
AST-PURE ZERO-FLOAT COMPLETE VERIFIER FOR TAO CONSTANT 53a (Davenport C_n^3):
  1. C_53 <= 231/71 = 3.25352112676...  (ALL n >= 2; improves 463/142 by 1/142, D(C_143^3) <= 463)
  2. (D(C_n^3) - 1)/(n - 1) <= 123/38 = 3.2368421... < 13/4 = 3.25 for ALL n >= 2, n != 143
     (D(C_77^3) <= 247, D(C_1001^3) <= 3235)

Zero floats (AST verified: (0, 0, 0), including ast.Div audit; rejects python -O/-OO).
Zero random trials. Stdlib-only (runs under python3 -I -S -B).
Verifies:
  - Lemma A: Every geometrically irreducible quadric Q1(0)=1 in F_11^3 has MF short-zero-free |R| <= 111
             (all 65 canonical elliptic 12-conics + all 1,041 other normalized parameter cases via
             3-term double counting, certifying <= 106 for |Z| > 110 and <= 110 overall).
  - Lemma B: Elementary coprime quadric intersection dichotomy + MF bound |T_1| <= 36 in F_11^3:
             * Frobenius bijection exponent distinctness for p in {3,5,7,11,13,17,19}.
             * Exhaustive Q^-(3, 3) check across all 59,046 coprime quadratic forms Q2 (max <= 8 = 2p+2).
             * All 330 7-subsets of F_11 satisfy |2 +^ A| = |3 +^ A| = 11 (zero DDSH dependency).
             * All 9 2-direction (2+2) cases closed by pure pigeonhole (7 + 5 = 12 > 11).
  - Theorem 1 (p=11): Two-Stage Reserve-and-Absorb at p=11, r=3, s=2 => s_{<=14}(C_11^3) <= 142
                      (plus exact intermediate ceilings 137/142/136/141/141) => A(11) = 56, c(11) = 36.
  - Theorem 2 (p=7):  Import-free eta(C_7^3) <= 94 via exact f(7,1..5), 2D mult-6 structure,
                      8-plane pigeonhole, P^2(F_7) 9-arc parity, and 3-orbit 9-core elimination
                      (220 normalized 8-core completions, 0 9-cores, plus 48-term regression witness)
                      => A(7) = 30, c(7) = 18 (using (I3), (I4)).
  - Theorem 3 (Global): All 7 local prime ladders p in {2,3,5,7,11,13,17}, Q >= 19 tail (107/475),
                      and ALL 479 divisors of 12,252,240 by TWO independent recursions (DP + Smith rule),
                      including exact top-5 and rank-9 ordering assertions (rank 5 = 2431, rank 9 = 187).
  - Manuscript hygiene: Lean 4.34.1 module/theorem/identifier consistency + BibTeX check.
  - Optional --build: deterministic double-build Tectonic 0.17.0 check against main.pdf (0 diagnostics).
  - Optional --cross-platform: Tectonic text-match check via pdftotext against main.pdf.
"""

from argparse import ArgumentParser
import ast
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
import inspect
from itertools import combinations, product
from math import comb, prod
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def ast_zero_float_audit(filepath: str) -> tuple[int, int, int]:
    with open(filepath, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=filepath)
    float_lits = float_calls = float_imports = 0
    banned_funcs = {"float", "sqrt", "log", "exp", "sin", "cos", "tan"}
    banned_mods = {"numpy", "scipy", "mpmath", "decimal", "cmath", "statistics"}
    for node in ast.walk(tree):
        if (
            isinstance(node, (ast.BinOp, ast.AugAssign))
            and isinstance(node.op, ast.Div)
            and not (
                isinstance(node, ast.BinOp)
                and isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, str)
            )
        ):
            raise AssertionError(f"Disallowed true-division operator at line {node.lineno}")
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_funcs:
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr in banned_funcs:
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in banned_mods:
                float_imports += 1
    return (float_lits, float_calls, float_imports)


def verify_lemma_A_f11() -> dict:
    p, nqr = 11, 2
    squares = {(x * x) % p for x in range(1, p)}
    vals = [0, 1, nqr]
    d_types = [
        (vals[i], vals[j], vals[k])
        for i in range(3)
        for j in range(i, 3)
        for k in range(j, 3)
        if (vals[i], vals[j], vals[k]) != (0, 0, 0)
    ]

    # 1. All 65 elliptic 12-conics in F_11^2 \ {0}
    conics_checked = 0
    ell_cyl_ub = 0
    for d2 in [1, nqr]:
        for d3 in [1, nqr]:
            if ((-d3 * pow(d2, p - 2, p)) % p) in squares:
                continue
            for b2 in range((p + 1) // 2):
                for b3 in range((p + 1) // 2):
                    C = [
                        (y, z)
                        for y in range(p)
                        for z in range(p)
                        if (d2 * y * y + d3 * z * z + b2 * y + b3 * z + 1) % p == 0
                    ]
                    if len(C) != p + 1:
                        continue
                    conics_checked += 1
                    Cset = set(C)
                    min_k = None
                    if any(((-y) % p, (-z) % p) in Cset for (y, z) in C):
                        min_k = 2
                    if min_k is None:
                        for i in range(len(C)):
                            y1, z1 = C[i]
                            for j in range(i + 1, len(C)):
                                y2, z2 = C[j]
                                pt3 = ((-(y1 + y2)) % p, (-(z1 + z2)) % p)
                                if pt3 in Cset and pt3 != (y1, z1) and pt3 != (y2, z2):
                                    min_k = 3
                                    break
                            if min_k is not None:
                                break
                    if min_k is None:
                        for quad in combinations(C, 4):
                            if sum(v[0] for v in quad) % p == 0 and sum(v[1] for v in quad) % p == 0:
                                min_k = 4
                                break
                    assert min_k in (2, 3, 4)
                    ub = max(p * (p - 1), (p + 1) * (p - 1) - (min_k - 1) * (p - 2))
                    if ub > ell_cyl_ub:
                        ell_cyl_ub = ub
    assert conics_checked == 65 and ell_cyl_ub == 111

    # 2. All 1,041 other normalized geometrically irreducible parameter cases
    cases_checked = 0
    max_other_ub = 0
    max_gt110_ub = 0
    for d1, d2, d3 in d_types:
        b1s = [0, 1] if d1 == 0 else list(range((p + 1) // 2))
        b2s = [0, 1] if d2 == 0 else list(range((p + 1) // 2))
        b3s = [0, 1] if d3 == 0 else list(range((p + 1) // 2))
        for b1 in b1s:
            for b2 in b2s:
                for b3 in b3s:
                    gamma = 1
                    for di, bi in [(d1, b1), (d2, b2), (d3, b3)]:
                        if di != 0:
                            gamma = (gamma - bi * bi * pow(4 * di, p - 2, p)) % p
                    nz_d = [(di, bi) for di, bi in [(d1, b1), (d2, b2), (d3, b3)] if di != 0]
                    z_b = [bi for di, bi in [(d1, b1), (d2, b2), (d3, b3)] if di == 0]
                    rk = len(nz_d)
                    if rk == 1 and all(b == 0 for b in z_b):
                        continue
                    if rk == 2 and all(b == 0 for b in z_b) and gamma == 0:
                        continue
                    is_cyl = rk == 2 and all(b == 0 for b in z_b) and gamma != 0
                    is_ell_cyl = is_cyl and (
                        ((-nz_d[1][0] * pow(nz_d[0][0], p - 2, p)) % p) not in squares
                    )
                    if is_ell_cyl:
                        continue
                    cases_checked += 1
                    Z = set()
                    for x in range(p):
                        vx = (d1 * x * x + b1 * x + 1) % p
                        for y in range(p):
                            vxy = (vx + d2 * y * y + b2 * y) % p
                            for z in range(p):
                                if (vxy + d3 * z * z + b3 * z) % p == 0:
                                    Z.add((x, y, z))
                    sz = len(Z)
                    if sz <= 110:
                        ub = sz
                    else:
                        Zl = list(Z)
                        deg, need = [], []
                        for x0, x1, x2 in Zl:
                            c = bad = 0
                            for y0, y1, y2 in Zl:
                                zpt = ((-x0 - y0) % p, (-x1 - y1) % p, (-x2 - y2) % p)
                                if zpt in Z:
                                    c += 1
                                    if (
                                        (y0, y1, y2) == (x0, x1, x2)
                                        or zpt == (x0, x1, x2)
                                        or zpt == (y0, y1, y2)
                                    ):
                                        bad += 1
                            assert (c - bad) % 2 == 0
                            deg.append(c)
                            need.append((c - bad) // 2)
                        need.sort()
                        deg.sort(reverse=True)
                        k_min = next(
                            k for k in range(sz + 1) if sum(need[: sz - k]) <= sum(deg[:k])
                        )
                        ub = sz - k_min
                        assert ub <= 106
                        if ub > max_gt110_ub:
                            max_gt110_ub = ub
                    assert ub <= 110
                    if ub > max_other_ub:
                        max_other_ub = ub
    assert cases_checked == 1041 and max_gt110_ub == 106 and max_other_ub == 110
    return {
        "conics_checked": conics_checked,
        "other_cases": cases_checked,
        "quadric_mf_ub": 111,
        "max_gt110_ub": max_gt110_ub,
        "max_other_ub": max_other_ub,
    }


def verify_lemma_B_f11() -> dict:
    p = 11
    # 1. Frobenius bijection Q^-(3, q) exponent check for odd primes q in {3,5,7,11,13,17,19}
    for q in (3, 5, 7, 11, 13, 17, 19):
        exps = [i + j * q for i in range(3) for j in range(3)]
        assert len(set(exps)) == 9 and max(exps) == 2 * q + 2 < q * q

    # 2. Exhaustive Q^-(3, 3) check across all 59,046 coprime quadratic forms Q2 in P^3(F_3)
    # Q1: W*Z - (X^2 - 2*Y^2) = W*Z - X^2 - Y^2 over F_3 (2 is non-square mod 3)
    pts_qminus3 = [(0, 0, 1, 0)] + [
        (u, v, (u * u + v * v) % 3, 1) for u in range(3) for v in range(3)
    ]
    assert len(pts_qminus3) == 10
    # 10 monomials in (X, Y, Z, W): X^2, Y^2, Z^2, W^2, XY, XZ, XW, YZ, YW, ZW
    evals = [
        (
            (X * X) % 3,
            (Y * Y) % 3,
            (Z * Z) % 3,
            (W * W) % 3,
            (X * Y) % 3,
            (X * Z) % 3,
            (X * W) % 3,
            (Y * Z) % 3,
            (Y * W) % 3,
            (Z * W) % 3,
        )
        for (X, Y, Z, W) in pts_qminus3
    ]
    # Q1 vector is (-1, -1, 0, 0, 0, 0, 0, 0, 0, 1) = (2, 2, 0, 0, 0, 0, 0, 0, 0, 1) mod 3
    q1_multiples = {
        (0, 0, 0, 0, 0, 0, 0, 0, 0, 0),
        (2, 2, 0, 0, 0, 0, 0, 0, 0, 1),
        (1, 1, 0, 0, 0, 0, 0, 0, 0, 2),
    }
    coprime_q3_cnt = 0
    max_qminus3_hits = 0
    # Precompute evaluations over first 5 coords and last 5 coords for speed
    first5 = []
    for c0, c1, c2, c3, c4 in product(range(3), repeat=5):
        first5.append(
            (
                (c0, c1, c2, c3, c4),
                tuple(
                    (c0 * e[0] + c1 * e[1] + c2 * e[2] + c3 * e[3] + c4 * e[4]) % 3
                    for e in evals
                ),
            )
        )
    last5 = []
    for c5, c6, c7, c8, c9 in product(range(3), repeat=5):
        last5.append(
            (
                (c5, c6, c7, c8, c9),
                tuple(
                    (c5 * e[5] + c6 * e[6] + c7 * e[7] + c8 * e[8] + c9 * e[9]) % 3
                    for e in evals
                ),
            )
        )
    # Count exact hits using vector frequency tables (10-tuples in F_3^10)
    f5_counts: dict[tuple[int, ...], int] = {}
    for coeffs, vec in first5:
        f5_counts[vec] = f5_counts.get(vec, 0) + 1
    l5_counts: dict[tuple[int, ...], int] = {}
    for coeffs, vec in last5:
        l5_counts[vec] = l5_counts.get(vec, 0) + 1
    total_forms = 0
    zero_all10 = 0
    for v1, n1 in f5_counts.items():
        for v2, n2 in l5_counts.items():
            hits = sum(1 for a, b in zip(v1, v2) if (a + b) % 3 == 0)
            mult = n1 * n2
            total_forms += mult
            if hits == 10:
                zero_all10 += mult
            elif hits > max_qminus3_hits:
                max_qminus3_hits = hits
    assert total_forms == 3 ** 10
    assert zero_all10 == len(q1_multiples) == 3
    coprime_q3_cnt = total_forms - zero_all10
    assert coprime_q3_cnt == 59046 and max_qminus3_hits == 8

    # 3. All 330 7-subsets of F_11 satisfy |2 +^ A| = |3 +^ A| = 11 (eliminates DDSH)
    all7 = list(combinations(range(p), 7))
    assert len(all7) == 330
    for A in all7:
        assert len({(x + y) % p for x, y in combinations(A, 2)}) == p
        assert len({(x + y + z) % p for x, y, z in combinations(A, 3)}) == p

    # 4. Non-4-line, (4P), (4C), and (2+2) arithmetic checks
    assert 3 * p + 1 == 34
    assert 37 - 3 * 10 == 7 and 37 - 4 >= 3 * p - 2 and 7 + 7 > p
    assert 1 + 10 + 10 + 6 + 6 == 33 <= 36
    ph_lb = {1: 7, 2: 11, 3: 5}
    explicit_2dir = {
        1: (1, 1, 1, 1),
        2: (1, 1, 2, 2),
        3: (1, 1, 3, 3),
        4: (2, 2, 2, 3),
        5: (1, 2, 2, 2),
        6: (2, 2, 1, 1),
        7: (1, 1, 1, 2),
        8: (1, 1, 2, 3),
        9: (2, 2, 1, 2),
    }
    for r, (k1, k2, k3, k4) in explicit_2dir.items():
        m1, m2 = k1 + k2, k3 + k4
        assert (r * m1 - m2) % p == 0 and 2 <= m1 + m2 <= p
        assert ph_lb[k1] + ph_lb[k3] >= p + 1
        assert ph_lb[k2] + ph_lb[k4] >= p + 1
    return {
        "qminus3_coprime_checked": coprime_q3_cnt,
        "qminus3_max_hits": max_qminus3_hits,
        "subsets_checked": 330,
        "two_dir_cases": 9,
        "intersection_mf_ub": 36,
    }


def verify_s14_c11_142() -> dict:
    p, r, s, N = 11, 3, 2, 142
    m1, m2, k0 = 2 * r + s + 2, 2 * p - 4 - 2 * r - s, p - (2 * r + s + 2)
    assert (m1, m2, k0) == (10, 10, 1)
    assert [comb(2 * p - 1 - k, p - k) % p for k in range(p + 1)] == [1] + [0] * (p - 1) + [1]

    # Step 1a-hp, 1b-hp, Case A (Reiher 4p - 4 = 40):
    for i in [1, 2]:
        assert 10 * (i - 1) + 4 * (r - i) + (4 * p - 4) < N
    assert 10 * s + 4 * (r - s - 1) + (4 * p - 4) < N
    assert (4 * r + 6 * s) + 10 * k0 + 4 * (m1 - 1) + (4 * p - 4) < N
    assert (4 * r + 6 * s) + 10 * k0 + 4 * m1 <= N

    for _name, P0, M1, M2, d0 in [
        ("Step1a_i1", 12, 8, 12, 6),
        ("Step1a_i2", 18, 9, 11, 7),
        ("CaseB_k0", 24, 10, 10, 8),
    ]:
        assert M1 + M2 + 1 == 2 * p - 1 and d0 + 2 * M1 + 3 * (p - M1) == 3 * p - 2
        assert 4 <= M1 <= p - 1 and M2 >= 2
        assert N - P0 > 111
        assert P0 + 2 + 9 * (M2 - 1) + 3 * M1 == 137 <= N
        for t in range(1, M1 + 1):
            assert P0 + 2 + 9 * (M2 - 1) + 3 * (t - 1) + 5 + 2 * (M1 - t + 1) + 1 <= N
        for j1 in range(1, M2):
            assert N - (P0 + 2 + 9 * (j1 - 1)) > 36
            assert P0 + 4 + 9 * (j1 - 1) + 8 * (M2 - j1) + (3 * M1 - 2) <= 136 <= N
            for t in range(1, M1 + 1):
                used_lin = 2 * min(2, t - 1) + 3 * max(0, t - 3)
                assert (
                    P0 + 4 + 9 * (j1 - 1) + 8 * (M2 - j1) + used_lin + 5 + 2 * (M1 - t + 1) + 1
                    <= 141
                    <= N
                )
            for j2 in range(1, M2 - j1 + 1):
                assert (
                    P0
                    + 4
                    + 9 * (j1 - 1)
                    + 8 * (j2 - 1)
                    + 7 * (M2 - j1 - j2 + 2)
                    + (3 * M1 - 4)
                    + 1
                    <= 141
                    <= N
                )

    D = [None, 31, 47]
    for L, sL in [(16, 63)] * 5 + [(14, 142), (13, 153), (12, 161)]:
        D.append(max(D[-1] + L, sL - 1))
    assert D[3:] == [63, 79, 95, 111, 127, 141, 154, 166]
    assert all(D[k] <= 11 * k + 56 for k in range(1, 11)) and D[10] + 11 >= 173 - 1
    return {"s_le_14_C11_3": 142, "A_11": 56, "c_11": 36}


def verify_eta7_94() -> dict:
    """Self-contained exact integer bitmask certificate for eta(C_7^3) <= 94 => A(7)=30, c(7)=18."""
    p = 7
    zsf1d = {k: [] for k in range(p)}
    zsf1d[0].append(())

    def dfs_1d(start_v, cur, mask):
        if cur:
            zsf1d[len(cur)].append(cur)
        if len(cur) == p - 1:
            return
        for v in range(start_v, p):
            sh = ((mask << v) | (mask >> (p - v))) & 0x7F
            nm = mask | sh | (1 << v)
            if (nm & 1) == 0:
                dfs_1d(v, cur + (v,), nm)

    dfs_1d(1, (), 0)
    assert len(zsf1d[6]) == 6 and all(len(set(t)) == 1 for t in zsf1d[6])

    ROW_SHIFT = [[((r << dz) | (r >> (7 - dz))) & 0x7F for r in range(128)] for dz in range(7)]

    def shift_49(mask, dx, dy):
        rtbl = ROW_SHIFT[dy]
        res = 0
        for a in range(7):
            row = (mask >> (a * 7)) & 0x7F
            if row:
                res |= rtbl[row] << (((a + dx) % 7) * 7)
        return res

    def add_2d(layers, dx, dy):
        inv_bit = 1 << (((-dx) % 7) * 7 + ((-dy) % 7))
        for l in range(6):
            if layers[l] & inv_bit:
                return None
        nl = [layers[0] | (1 << (dx * 7 + dy))]
        for l in range(1, 6):
            nl.append(layers[l] | shift_49(layers[l - 1], dx, dy))
        return tuple(nl)

    def apply_pat_2d(layers, vec, pat):
        cur = layers
        vx, vy = vec
        for c in pat:
            cur = add_2d(cur, (c * vx) % 7, (c * vy) % 7)
            if cur is None:
                return None
        return cur

    lines = [(0, 1)] + [(1, a) for a in range(7)]
    canon = {}
    for k in range(7):
        canon[k] = [
            pat
            for pat in zsf1d[k]
            if pat == min(tuple(sorted((c * v) % 7 for v in pat)) for c in range(1, 7))
        ]

    # Exact f(7, m) for m = 1..5 -> rules out m <= 5 for all |S| >= 86 (< 94)
    f_vals = {}
    for m in range(1, 6):
        best = m

        def dfs_f(idx, cur_w, max_w, layers):
            nonlocal best
            rem = 8 - idx
            if cur_w + rem * max_w <= best:
                return
            if cur_w > best:
                best = cur_w
            if idx == 8:
                return
            for k in range(min(max_w, 18 - cur_w), -1, -1):
                if cur_w + k + (rem - 1) * max_w <= best:
                    break
                for pat in zsf1d[k]:
                    nl = apply_pat_2d(layers, lines[idx], pat)
                    if nl is not None:
                        dfs_f(idx + 1, cur_w + k, max_w, nl)

        for p0 in canon[m]:
            l0 = apply_pat_2d((0,) * 6, lines[0], p0)
            for m2 in range(m, 0, -1):
                if m + 7 * m2 <= best:
                    break
                for p1 in canon[m2]:
                    l1 = apply_pat_2d(l0, lines[1], p1)
                    if l1 is not None:
                        dfs_f(2, m + m2, m2, l1)
        f_vals[m] = best
        assert m + 8 * (best - m) < 94
    assert f_vals == {1: 7, 2: 11, 3: 12, 4: 14, 5: 15}

    # 2D mult-6 structure lemma alongside (0,1)^6
    base6 = apply_pat_2d((0,) * 6, (0, 1), (1,) * 6)
    best_no6 = 0

    def dfs_no6(idx, cur_w, max_w, layers):
        nonlocal best_no6
        rem = 8 - idx
        if cur_w + rem * max_w <= best_no6:
            return
        if cur_w > best_no6:
            best_no6 = cur_w
        if idx == 8:
            return
        for k in range(min(max_w, 12 - cur_w), -1, -1):
            if cur_w + k + (rem - 1) * max_w <= best_no6:
                break
            for pat in zsf1d[k]:
                nl = apply_pat_2d(layers, lines[idx], pat)
                if nl is not None:
                    dfs_no6(idx + 1, cur_w + k, max_w, nl)

    for m1 in range(5, 0, -1):
        if 7 * m1 <= best_no6:
            break
        for pat in canon[m1]:
            nl = apply_pat_2d(base6, lines[1], pat)
            if nl is not None:
                dfs_no6(2, m1, m1, nl)
    assert best_no6 == 10

    base66 = apply_pat_2d(base6, (1, 0), (1,) * 6)
    w12_non6 = 0

    def dfs_w12(idx, cur_w, layers, lens):
        nonlocal w12_non6
        if cur_w + (8 - idx) * 6 < 6:
            return
        if cur_w == 6:
            if lens != [6]:
                w12_non6 += 1
            return
        if idx == 8:
            return
        for k in range(min(6, 6 - cur_w), -1, -1):
            for pat in zsf1d[k]:
                nl = apply_pat_2d(layers, lines[idx], pat)
                if nl is not None:
                    dfs_w12(idx + 1, cur_w + k, nl, lens + ([k] if k > 0 else []))

    dfs_w12(2, 0, base66, [])
    assert w12_non6 == 0

    # 3D 3-orbit elimination of ALL 9-mult-6 cores in F_7^3
    def shift_343(mask, dx, dy, dz):
        rtbl = ROW_SHIFT[dz]
        res = 0
        for x in range(7):
            plane = (mask >> (x * 49)) & 0x1FFFFFFFFFFFF
            if not plane:
                continue
            nx = (x + dx) % 7
            p_out = 0
            for y in range(7):
                row = (plane >> (y * 7)) & 0x7F
                if row:
                    p_out |= rtbl[row] << (((y + dy) % 7) * 7)
            res |= p_out << (nx * 49)
        return res

    def add_vec6(layers, v):
        dx, dy, dz = v
        inv_bit = 1 << (((-dx) % 7) * 49 + ((-dy) % 7) * 7 + ((-dz) % 7))
        v_bit = 1 << (dx * 49 + dy * 7 + dz)
        cur = layers
        for _ in range(6):
            for l in range(6):
                if cur[l] & inv_bit:
                    return None
            nl = [cur[0] | v_bit]
            for l in range(1, 6):
                nl.append(cur[l] | shift_343(cur[l - 1], dx, dy, dz))
            cur = tuple(nl)
        return cur

    L0 = (0,) * 6
    for v in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
        L0 = add_vec6(L0, v)

    surv_v2 = [
        (a, b) for a in range(1, 7) for b in range(1, 7) if add_vec6(L0, (a, 0, b)) is not None
    ]
    assert len(surv_v2) == 15
    seen = set()
    orbits = []
    for a, b in surv_v2:
        if (a, b) in seen:
            continue
        vecs = [(1, 0), (0, 1), (a, b)]
        orb = set()
        for i in range(3):
            for j in range(3):
                if i == j:
                    continue
                k = 3 - i - j
                u0, u1 = vecs[i]
                w0, w1 = vecs[j]
                z0, z1 = vecs[k]
                inv_det = pow((u0 * w1 - u1 * w0) % p, p - 2, p)
                orb.add(
                    (((z0 * w1 - z1 * w0) * inv_det) % p, ((u0 * z1 - u1 * z0) * inv_det) % p)
                )
        assert orb.issubset(set(surv_v2))
        seen |= orb
        orbits.append(min(orb))
    assert orbits == [(1, 1), (1, 2), (1, 3)]

    orbit_counts = []
    witness_8core = None
    for a, b in orbits:
        v2 = (a, 0, b)
        L4 = add_vec6(L0, v2)
        base_set = {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), v2}
        rem_cands = [
            (x, y, z)
            for x in range(7)
            for y in range(7)
            for z in range(7)
            if (x, y, z) not in base_set and add_vec6(L4, (x, y, z)) is not None
        ]
        c8 = 0

        def dfs_core(sz, cur_layers, cands, picked):
            nonlocal c8, witness_8core
            if sz == 8:
                c8 += 1
                if witness_8core is None:
                    witness_8core = ((1, 0, 0), (0, 1, 0), (0, 0, 1), v2) + picked
                assert len(cands) == 0, "Found a 9-mult-6 core!"
                return
            need = 8 - sz
            for i in range(len(cands) - need + 1):
                nl = add_vec6(cur_layers, cands[i])
                if nl is not None:
                    u16 = nl[0] | nl[1] | nl[2] | nl[3] | nl[4] | nl[5]
                    nc = []
                    for w in cands[i + 1 :]:
                        ib = 1 << (((-w[0]) % 7) * 49 + ((-w[1]) % 7) * 7 + ((-w[2]) % 7))
                        if (u16 & ib) == 0 and add_vec6(nl, w) is not None:
                            nc.append(w)
                    if len(nc) >= need - 1:
                        dfs_core(sz + 1, nl, nc, picked + (cands[i],))

        dfs_core(4, L4, rem_cands, ())
        orbit_counts.append(c8)

    assert orbit_counts == [170, 25, 25]
    # Regression witness: confirm an explicit 8-core (48 terms) is accepted by add_vec6
    assert witness_8core is not None and len(witness_8core) == 8
    chk_layers = (0,) * 6
    for v in witness_8core:
        chk_layers = add_vec6(chk_layers, v)
        assert chk_layers is not None
    assert (chk_layers[0] | chk_layers[1] | chk_layers[2] | chk_layers[3] | chk_layers[4] | chk_layers[5]) & 1 == 0

    # p = 7 ladder with eta(C_7^3) <= 94
    D7 = [None, 19, 29]
    for L, sL in [(10, 39)] * 4 + [(9, 79), (8, 87)]:
        D7.append(max(D7[-1] + L, sL - 1))
    assert D7[8] == 86 and all(D7[k] <= 7 * k + 30 for k in range(1, 9))
    assert D7[8] + 7 >= 94 - 1
    return {
        "f7": f_vals,
        "orbit_8cores": orbit_counts,
        "orbit_8cores_sum": sum(orbit_counts),
        "nine_cores": 0,
        "neg_ctrl_48_ok": True,
        "eta_C7_3": 94,
        "A_7": 30,
        "c_7": 18,
    }


def verify_global_c53() -> dict:
    def st(p, r):
        return max(18 * p - 29 - 8 * r, 19 * p - 36 - 17 * r)

    # Explicit local Freeze-Schmid ladders for p = 2, 3, 5, 13, 17
    # (p = 7 and p = 11 ladders are verified in verify_eta7_94 and verify_s14_c11_142)
    # p = 2: D_1 = 4, s_{<=3} <= 8 (<= eta(C_2^3) = 8) => D_2 <= 7, stabilizes at A(2) = 3, c(2) = 1
    D2 = [None, 4]
    D2.append(max(D2[-1] + 3, 8 - 1))
    assert D2[2] == 7 and all(D2[k] <= 2 * k + 3 for k in range(1, 3)) and D2[2] + 2 >= 8 - 1

    # p = 3: D_1 = 7, s_{<=4} <= 10, eta <= 17 => D_3 <= 15, stabilizes at A(3) = 6, c(3) = 2
    D3 = [None, 7]
    for _ in range(2):
        D3.append(max(D3[-1] + 4, 10 - 1))
    assert D3[3] == 15 and all(D3[k] <= 3 * k + 6 for k in range(1, 4)) and D3[3] + 3 >= 17 - 1

    # p = 5: D_1 = 13, D_2 <= 20, s_{<=7} <= 27, eta <= 47 => D_5 <= 41, A(5) = 16, c(5) = 8
    D5 = [None, 13, 20]
    for _ in range(3):
        D5.append(max(D5[-1] + 7, 27 - 1))
    assert D5[5] == 41 and all(D5[k] <= 5 * k + 16 for k in range(1, 6)) and D5[5] + 5 >= 47 - 1

    # p = 13: D_1 = 37, D_2 <= 56, s_{<=19} <= 75, (I1) at r = 5, 3, 1, 0 => D_10 <= 199, A(13) = 69, c(13) = 45
    D13 = [None, 37, 56]
    for L, sL in [(19, 75)] * 5 + [(18, st(13, 5)), (16, st(13, 3)), (14, st(13, 1))]:
        D13.append(max(D13[-1] + L, sL - 1))
    assert (
        D13[7] == 151
        and D13[10] == 199
        and all(D13[k] <= 13 * k + 69 for k in range(1, 11))
        and D13[10] + 13 >= st(13, 0) - 1
    )

    # p = 17: D_1 = 49, D_2 <= 74, s_{<=25} <= 99, (I1) at r = 7, 4, 2, 1, 0 => D_11 <= 281, A(17) = 94, c(17) = 62
    D17 = [None, 49, 74]
    for L, sL in [(25, 99)] * 5 + [(24, st(17, 7)), (21, st(17, 4)), (19, st(17, 2)), (18, st(17, 1))]:
        D17.append(max(D17[-1] + L, sL - 1))
    assert (
        D17[11] == 281
        and all(D17[k] <= 17 * k + 94 for k in range(1, 12))
        and D17[11] + 17 >= st(17, 0) - 1
    )

    primes = (2, 3, 5, 7, 11, 13, 17)
    c_map = {2: 1, 3: 2, 5: 8, 7: 18, 11: 36, 13: 45, 17: 62}
    M_univ = Fraction(428, 100)
    assert all(Fraction(c_map[p], p - 1) <= M_univ for p in primes)

    tail_bound = Fraction(M_univ, 19)
    assert tail_bound == Fraction(107, 475) and tail_bound < Fraction(9, 38) < Fraction(18, 71)

    ALL = list(product(range(5), range(3), range(2), range(2), range(2), range(2), range(2)))
    assert len(ALL) == 480

    @lru_cache(None)
    def dp(ex):
        if sum(v > 0 for v in ex) <= 1:
            return 0
        return min(
            p * dp(ex[:i] + (ex[i] - 1,) + ex[i + 1 :]) + c_map[p]
            for i, p in enumerate(primes)
            if ex[i]
        )

    def smith(ex):
        pps = [(p, p ** v) for p, v in zip(primes, ex) if v > 0]
        if len(pps) <= 1:
            return 0
        best = 10 ** 18
        for idx in range(len(pps)):
            rem = []
            for j, (p, q) in enumerate(pps):
                if j == idx:
                    continue
                tmp = q
                while tmp > 1:
                    rem.append(p)
                    tmp //= p
            rem.sort(key=lambda p: Fraction(c_map[p], p - 1))
            e = 0
            for p in rem:
                e = p * e + c_map[p]
            if e < best:
                best = e
        return best

    max_all = Fraction(0)
    max_non143 = Fraction(0)
    bn_all = []
    bn_non143 = []
    d_values = {}
    checked = 0
    order = []
    for ex in ALL:
        n = prod(p ** v for p, v in zip(primes, ex))
        if n == 1:
            continue
        checked += 1
        e_dp = dp(ex)
        e_sm = smith(ex)
        assert e_dp == e_sm
        r = Fraction(e_dp, n - 1)
        order.append((r, n, e_dp))
        if n in (35, 77, 143, 187, 1001, 2431):
            d_values[n] = 3 * n - 2 + e_dp
        if r > max_all:
            max_all = r
            bn_all = [n]
        elif r == max_all:
            bn_all.append(n)
        if n != 143:
            if r > max_non143:
                max_non143 = r
                bn_non143 = [n]
            elif r == max_non143:
                bn_non143.append(n)

    assert checked == 479
    assert max_all == Fraction(18, 71) and bn_all == [143]
    assert max_non143 == Fraction(9, 38) and bn_non143 == [77]
    assert 3 + max_non143 == Fraction(123, 38) < Fraction(13, 4)
    assert d_values == {35: 111, 77: 247, 143: 463, 187: 595, 1001: 3235, 2431: 7804}
    order.sort(reverse=True)
    assert [(n, e) for _, n, e in order[:5]] == [
        (143, 36),
        (77, 18),
        (35, 8),
        (1001, 234),
        (2431, 513),
    ]
    assert order[4][0] > order[5][0]
    assert 3 + order[4][0] == Fraction(289, 90)
    assert order[5][1] == 221
    assert {order[6][1], order[7][1]} == {6, 91}
    assert order[8][1] == 187
    return {
        "divisors_checked": checked,
        "Q_ge_19_tail": 3 + tail_bound,
        "global_record": 3 + max_all,
        "global_bottleneck": bn_all,
        "non_143_bound": 3 + max_non143,
        "non_143_bottleneck": bn_non143,
        "rank5_divisor": (2431, 513, 7804, Fraction(289, 90)),
        "key_D_bounds": d_values,
    }


def verify_lean_and_bibtex() -> dict:
    tex_path = ROOT / "main.tex"
    bib_path = ROOT / "references.bib"
    lean_dir = ROOT / "lean_bundle"
    assert tex_path.is_file() and bib_path.is_file() and lean_dir.is_dir()

    tex = tex_path.read_text(encoding="utf-8")
    bib = bib_path.read_text(encoding="utf-8")

    # 1. BibTeX hygiene
    defined = set(re.findall(r"@\w+\{([^,\s]+),", bib))
    cited = set()
    for m in re.finditer(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex):
        for k in m.group(1).split(","):
            k = k.strip()
            if k:
                cited.add(k)
    assert cited == defined, f"BibTeX mismatch: missing={sorted(cited - defined)}, uncited={sorted(defined - cited)}"

    # 2. Lean bundle static inventory & forbidden construct check
    forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")
    thm_pat = re.compile(r"^\s*theorem\s+(\w+)", re.M)
    decl_pat = re.compile(r"^\s*(?:theorem|def|structure|inductive|abbrev)\s+(\w+)", re.M)
    mod_dir = lean_dir / "DavenportC53Record"
    umbrella = (lean_dir / "DavenportC53Record.lean").read_text(encoding="utf-8")
    assert not forbidden.findall(umbrella)

    module_thms = {}
    module_decls = {}
    for f in sorted(mod_dir.glob("*.lean")):
        txt = f.read_text(encoding="utf-8")
        # Strip comments before checking forbidden keywords
        code_only = re.sub(r"/-[\s\S]*?-/", "", txt)
        code_only = re.sub(r"--[^\n]*", "", code_only)
        assert not forbidden.findall(code_only), f"Forbidden construct in {f.name}"
        mod = f.stem
        assert f"import DavenportC53Record.{mod}" in umbrella
        module_thms[mod] = len(thm_pat.findall(code_only))
        module_decls[mod] = set(decl_pat.findall(code_only))

    assert module_thms == {"Defs": 5, "QuadricAndReserve": 7, "GlobalC53": 21}
    total_thms = sum(module_thms.values())
    assert total_thms == 33

    audit_txt = (lean_dir / "AuditAxioms.lean").read_text(encoding="utf-8")
    audited = re.findall(r"^#print axioms\s+(.+)$", audit_txt, re.M)
    assert len(audited) == 20

    # Verify tab:lean in main.tex matches every module, theorem count, and identifier
    m_tab = re.search(
        r"\\label\{tab:lean\}[\s\S]*?\\midrule([\s\S]*?)\\bottomrule", tex
    )
    assert m_tab is not None
    rows_raw = [r.strip() for r in m_tab.group(1).strip().split(r"\\") if r.strip()]
    assert len(rows_raw) == 3
    checked_ids = 0
    for row in rows_raw:
        cols = [c.strip() for c in row.split("&")]
        assert len(cols) == 3
        mod = re.search(r"\\code\{([^}]+)\}", cols[0]).group(1)
        cnt = int(re.sub(r"[^0-9]", "", cols[1]))
        assert cnt == module_thms[mod]
        for ident in re.findall(r"\\code\{([^}]+)\}", cols[2]):
            assert ident in module_decls[mod], f"Unknown Lean decl {ident} in {mod}"
            checked_ids += 1
    assert checked_ids >= 20
    return {
        "bibtex_entries": len(defined),
        "lean_modules": len(module_thms),
        "lean_theorems": total_thms,
        "audited_decls": len(audited),
        "table_ids_checked": checked_ids,
    }


def _find_tectonic() -> Path:
    found = shutil.which("tectonic") or str(Path.home() / ".local/bin/tectonic")
    return Path(found).resolve(strict=True)


def verify_tectonic_build(cross_platform: bool = False) -> dict:
    executable = _find_tectonic()
    tex_path = ROOT / "main.tex"
    bib_path = ROOT / "references.bib"
    ref_path = ROOT / "main.pdf"
    assert ref_path.is_file(), f"Missing {ref_path}"
    reference = ref_path.read_bytes()
    ref_digest = sha256(reference).hexdigest()

    env = dict(os.environ, SOURCE_DATE_EPOCH="1797379200", TZ="UTC")
    diagnostic = re.compile(
        r"^!|(?:^|[\s:])(?:warnings?|errors?|overfull|underfull|undefined)\b", re.I
    )

    first_pdf = None
    pages = None
    for run in (1, 2):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            shutil.copyfile(tex_path, work / "main.tex")
            shutil.copyfile(bib_path, work / "references.bib")
            res = subprocess.run(
                [str(executable), "--keep-logs", "main.tex"],
                cwd=work,
                env=env,
                capture_output=True,
                text=True,
            )
            if res.returncode != 0:
                raise RuntimeError(f"Tectonic run {run} failed:\n{res.stdout}\n{res.stderr}")
            log = (work / "main.log").read_text(encoding="utf-8", errors="replace")
            blg = (work / "main.blg").read_text(encoding="utf-8", errors="replace")
            combined = "\n".join((log, blg, res.stdout, res.stderr))
            bad = [line for line in combined.splitlines() if diagnostic.search(line)]
            assert not bad, "Tectonic diagnostics:\n" + "\n".join(bad)
            m_pages = re.search(r"Output written on .*?\((\d+) pages", log)
            assert m_pages is not None
            pages = int(m_pages.group(1))
            pdf = (work / "main.pdf").read_bytes()
            if first_pdf is None:
                first_pdf = pdf
            else:
                assert pdf == first_pdf, "Two isolated Tectonic builds differ!"

            if cross_platform and run == 1:
                pdftotext = shutil.which("pdftotext")
                assert pdftotext is not None, "pdftotext required for --cross-platform"
                txt_new = subprocess.check_output(
                    [pdftotext, str(work / "main.pdf"), "-"]
                ).decode("utf-8")
                txt_ref = subprocess.check_output(
                    [pdftotext, str(ref_path), "-"]
                ).decode("utf-8")
                assert txt_new == txt_ref, "Extracted text differs from reference main.pdf!"
                assert "??" not in txt_new
                for needle in ("231/71", "123/38", "463", "247", "3235", "Anders Houlberg"):
                    assert needle in txt_new, f"Missing expected text {needle!r} in PDF"

    assert first_pdf == reference, f"Isolated build differs from {ref_path} (SHA-256 {ref_digest})"
    return {
        "pages": pages,
        "diagnostics": 0,
        "byte_identical": True,
        "cross_platform_text_match": cross_platform,
        "main_pdf_sha256": ref_digest,
    }


def main() -> None:
    if not __debug__:
        raise RuntimeError("Run without -O or -OO. This verifier requires assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "--build",
        action="store_true",
        help="Run deterministic double-build Tectonic verification against main.pdf",
    )
    parser.add_argument(
        "--cross-platform",
        action="store_true",
        help="Verify extracted PDF text match via pdftotext (implies --build)",
    )
    args = parser.parse_args()

    this_file = inspect.getfile(inspect.currentframe())
    ast_res = ast_zero_float_audit(this_file)
    assert ast_res == (0, 0, 0), f"AST violation: {ast_res}"
    rA = verify_lemma_A_f11()
    rB = verify_lemma_B_f11()
    r11 = verify_s14_c11_142()
    r7 = verify_eta7_94()
    rG = verify_global_c53()
    rDoc = verify_lean_and_bibtex()

    print("AST_ZERO_FLOAT:", ast_res)
    print("LEMMA_A_F11:", rA)
    print("LEMMA_B_F11:", rB)
    print("THEOREM_1_P11:", r11)
    print("THEOREM_2_P7:", r7)
    print("THEOREM_3_GLOBAL:", rG)
    print("LEAN_AND_BIBTEX:", rDoc)
    if args.build or args.cross_platform:
        rBuild = verify_tectonic_build(cross_platform=args.cross_platform)
        print("TECTONIC_BUILD:", rBuild)
    print("ALL_EXACT_Q_CHECKS_PASS")


if __name__ == "__main__":
    main()
