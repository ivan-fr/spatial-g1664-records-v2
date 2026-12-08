#!/usr/bin/env python3
"""
Standalone independent 310-digit mpmath verification for G1664_10_63fan (v2 record):
Q = 2000 exact small-integer witness giving 396 fixed-K4 real extensions => 792 SE(3)-distinct
minimally infinitesimally rigid real embeddings in R^3 (47.60% of the 1664 complex bound,
asymptotic growth base 396^(1/6) = 2.70987462... > 390^(1/6) = 2.70298790...).

Verifies from scratch:
  1. SHA-256 cryptographic integrity of witness_g1664_396.json
  2. Exact graph isomorphism to canonical code 4894450217603 (10 vertices, 24 edges, K4 base {0,1,2,3})
  3. Exact integer K4 base coordinates match all 6 base squared edge lengths
  4. Exact integer Quadratic Krawczyk contraction (kappa <= 0.5) and self-map bounds on all 396 certs
  5. Independent 310-digit Newton refinement of all 396 roots: max relative residual < 10^-280
  6. Full-rank 18x18 rigidity Jacobian |det J| > 0 for every root and strict pairwise R^18 separation
"""
import hashlib
import json
import math
import time
from pathlib import Path
import mpmath as mp

ROOT = Path(__file__).resolve().parent.parent
JSON_PATH = ROOT / "witness_g1664_396.json"
EXPECTED_SHA256 = "f8f189af7e885521f34a913bdc0b7ad4873f18a3e8ed8f5d8c9737135b4a5a05"


def check_exact_integer_krawczyk(base_pts, free_edges, free_l2, BC, BA, BR, certs):
    SC = 1 << BC
    SA = 1 << BA
    SR = 1 << BR
    SC2 = 1 << (2 * BC)
    DIAG_SC = 1 << (BA + BC)
    AF_RHS = 1 << (BA + 2 * BC - BR - 1)
    K_RHS = 1 << (BA + BC + BR - 1)

    max_af_ratio = 0.0
    max_k_ratio = 0.0
    for idx, item in enumerate(certs):
        c_int = item["c"]
        A = item["A"]
        assert len(c_int) == 18 and len(A) == 18

        def pt(v):
            if v < 4:
                return (base_pts[v][0] * SC, base_pts[v][1] * SC, base_pts[v][2] * SC)
            k = 3 * (v - 4)
            return (c_int[k], c_int[k + 1], c_int[k + 2])

        f_sc = []
        for r, (u, v) in enumerate(free_edges):
            pu, pv = pt(u), pt(v)
            dx, dy, dz = pu[0] - pv[0], pu[1] - pv[1], pu[2] - pv[2]
            f_sc.append(dx * dx + dy * dy + dz * dz - free_l2[r] * SC2)

        j_cols = [[0] * 18 for _ in range(18)]
        for r, (u, v) in enumerate(free_edges):
            pu, pv = pt(u), pt(v)
            diff = (pu[0] - pv[0], pu[1] - pv[1], pu[2] - pv[2])
            if u >= 4:
                cu = 3 * (u - 4)
                j_cols[cu][r] = 2 * diff[0]
                j_cols[cu + 1][r] = 2 * diff[1]
                j_cols[cu + 2][r] = 2 * diff[2]
            if v >= 4:
                cv = 3 * (v - 4)
                j_cols[cv][r] = -2 * diff[0]
                j_cols[cv + 1][r] = -2 * diff[1]
                j_cols[cv + 2][r] = -2 * diff[2]

        for i in range(18):
            row = A[i]
            assert len(row) == 18
            af = abs(sum(a * b for a, b in zip(row, f_sc)))
            assert af <= AF_RHS, f"Cert {idx} row {i} AF bound failed!"
            max_af_ratio = max(max_af_ratio, af / (2 * AF_RHS))

            err_sum = 0
            for k in range(18):
                prod = sum(a * b for a, b in zip(row, j_cols[k]))
                diff = (DIAG_SC - prod) if k == i else -prod
                err_sum += abs(diff)
            sum_abs_a = sum(abs(v) for v in row)
            k_lhs = err_sum * SR + 24 * sum_abs_a * SC
            assert k_lhs <= K_RHS, f"Cert {idx} row {i} Krawczyk bound failed!"
            max_k_ratio = max(max_k_ratio, k_lhs / (2 * K_RHS))

    return max_af_ratio, max_k_ratio


def main():
    t0 = time.time()

    # 0. SHA-256 check
    raw_bytes = JSON_PATH.read_bytes()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    assert digest == EXPECTED_SHA256, f"SHA-256 mismatch: {digest} != {EXPECTED_SHA256}"
    print(f"[OK] SHA-256 verified: {digest}")

    data = json.loads(raw_bytes.decode("utf-8"))
    assert data["graph"] == "G1664_10_63fan"
    assert data["code"] == 4894450217603
    assert data["Q"] == 2000
    base_pts = data["base_pts"]
    edges = [tuple(e) for e in data["edges"]]
    l2 = data["l2"]
    BC, BA, BR = data["BC"], data["BA"], data["BR"]
    certs = data["certs"]
    assert len(edges) == 24 and len(l2) == 24 and len(certs) == 396

    # 1. Verify exact graph isomorphism to canonical code 4894450217603
    code_edges = []
    bit = 0
    for j in range(1, 10):
        for i in range(j):
            if (4894450217603 >> bit) & 1:
                code_edges.append((i, j))
            bit += 1
    assert len(code_edges) == 24
    adj_a = [set() for _ in range(10)]
    adj_b = [set() for _ in range(10)]
    for u, v in edges:
        adj_a[u].add(v); adj_a[v].add(u)
    for u, v in code_edges:
        adj_b[u].add(v); adj_b[v].add(u)
    deg_a = [len(s) for s in adj_a]
    deg_b = [len(s) for s in adj_b]
    assert sorted(deg_a) == sorted(deg_b)
    order = sorted(range(10), key=lambda x: -deg_a[x])
    mapping = [-1] * 10
    used = [False] * 10

    def bt(idx):
        if idx == 10:
            return True
        u = order[idx]
        for v in range(10):
            if used[v] or deg_b[v] != deg_a[u]:
                continue
            if all((order[k] in adj_a[u]) == (mapping[order[k]] in adj_b[v]) for k in range(idx)):
                mapping[u] = v
                used[v] = True
                if bt(idx + 1):
                    return True
                mapping[u] = -1
                used[v] = False
        return False

    assert bt(0), "Graph is NOT isomorphic to code 4894450217603!"
    print(f"[OK] Exact isomorphism to G1664_10_63fan (code=4894450217603) verified: {mapping}")

    # 2. Verify K4 base squared edge lengths
    for ei in range(6):
        u, v = edges[ei]
        d2 = sum((base_pts[u][c] - base_pts[v][c]) ** 2 for c in range(3))
        assert d2 == l2[ei], f"Base edge {ei} mismatch: {d2} != {l2[ei]}"
    print(f"[OK] Exact integer K4 base (Q={data['Q']}) matches all 6 base squared edge lengths.")

    free_edges = edges[6:]
    free_l2 = l2[6:]

    # 3. Verify exact integer Krawczyk certificates (matching Lean 4 kernel checker)
    max_af, max_kappa = check_exact_integer_krawczyk(base_pts, free_edges, free_l2, BC, BA, BR, certs)
    print(f"[OK] All 396/396 exact integer Krawczyk bounds verified (max ||AF||/r = {max_af:.4e}, max kappa = {max_kappa:.4e} <= 0.5).")

    # 4. Independent 310-digit Newton refinement from exact dyadic midpoints
    S_C = 1 << BC
    base_mp = [[mp.mpf(c) for c in p] for p in base_pts]
    l2_mp = [mp.mpf(v) for v in free_l2]

    def eval_fj(x):
        P = base_mp + [[x[3 * k], x[3 * k + 1], x[3 * k + 2]] for k in range(6)]
        F = mp.matrix(18, 1)
        J = mp.zeros(18, 18)
        for row, (u, v) in enumerate(free_edges):
            dx = P[u][0] - P[v][0]
            dy = P[u][1] - P[v][1]
            dz = P[u][2] - P[v][2]
            F[row] = dx * dx + dy * dy + dz * dz - l2_mp[row]
            if u >= 4:
                ku = 3 * (u - 4)
                J[row, ku] += 2 * dx; J[row, ku + 1] += 2 * dy; J[row, ku + 2] += 2 * dz
            if v >= 4:
                kv = 3 * (v - 4)
                J[row, kv] -= 2 * dx; J[row, kv + 1] -= 2 * dy; J[row, kv + 2] -= 2 * dz
        return F, J

    max_rel = mp.mpf(0)
    min_det = mp.inf
    sols = []
    for idx, item in enumerate(certs):
        c_int = item["c"]
        mp.mp.dps = 70
        x = [mp.mpf(v) / mp.mpf(S_C) for v in c_int]
        for _ in range(3):
            F, J = eval_fj(x)
            dx = mp.lu_solve(J, F)
            x = [x[i] - dx[i] for i in range(18)]

        mp.mp.dps = 320
        x = [mp.mpf(v) for v in x]
        for _ in range(3):
            F, J = eval_fj(x)
            dx = mp.lu_solve(J, F)
            x = [x[i] - dx[i] for i in range(18)]

        F, J = eval_fj(x)
        rel = max(abs(F[r]) / l2_mp[r] for r in range(18))
        if rel > max_rel:
            max_rel = rel
        assert rel < mp.mpf("1e-280"), f"Root {idx} residual too large: {rel}"

        mp.mp.dps = 50
        J50 = mp.matrix([[mp.mpf(J[r, c]) for c in range(18)] for r in range(18)])
        detJ = abs(mp.det(J50))
        if detJ < min_det:
            min_det = detJ
        assert detJ > mp.mpf("1e30"), f"Root {idx} near-singular: |det J| = {detJ}"
        sols.append([float(v) for v in x])

    # 5. Strict pairwise R^18 separation
    min_sep = float("inf")
    for i in range(396):
        for j in range(i + 1, 396):
            d = math.sqrt(sum((sols[i][k] - sols[j][k]) ** 2 for k in range(18)))
            if d < min_sep:
                min_sep = d
    assert min_sep > 1.0, f"Pairwise separation too small: {min_sep}"

    print(f"[OK] All 396 fixed-K4 real roots (= 792 SE(3)-distinct real embeddings) verified in {time.time() - t0:.1f}s!")
    print(f"     Max relative edge residual (320 dps): {mp.nstr(max_rel, 6)}")
    print(f"     Min |det J| across all 396 roots:     {mp.nstr(min_det, 6)}")
    print(f"     Min pairwise L2 separation (int):     {min_sep:.6f}")
    print(f"     Reality fraction:                     792 / 1664 = {100.0 * 792 / 1664:.4f}%")
    print(f"     Asymptotic growth base:               396^(1/6) = {396**(1/6):.8f} > 390^(1/6) = {390**(1/6):.8f}")


if __name__ == "__main__":
    main()
