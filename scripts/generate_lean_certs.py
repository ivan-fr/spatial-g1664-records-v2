#!/usr/bin/env python3
"""
Generate the 12 parallel Lean 4.36.0 certificate modules (Certs01.lean .. Certs12.lean,
33 certificates each = 396 total), sorted strictly by coordinate 0 for O(N) strict
separation, plus Embeddings792.lean and root SpatialG1664V2.lean.
Zero sorry, zero native_decide: every certificate is verified in the pure Lean 4 kernel.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
JSON_PATH = ROOT / "witness_g1664_396.json"
LEAN_DIR = ROOT / "lean" / "SpatialG1664V2"

with JSON_PATH.open() as f:
    data = json.load(f)

certs = data["certs"]
assert len(certs) == 396, f"Expected 396 certs, got {len(certs)}"
TWO_R_SC = 1 << (data["BC"] - data["BR"] + 1)

# Sort all 396 certificates strictly by coordinate 0 (x-coord of vertex 4)
certs.sort(key=lambda item: item["c"][0])
min_gap = min(certs[i + 1]["c"][0] - certs[i]["c"][0] for i in range(395))
assert min_gap > TWO_R_SC, f"Gap too small: {min_gap} <= {TWO_R_SC}"
print(f"[OK] All 396 roots strictly sorted in coord 0 (min gap = {min_gap}, {min_gap / TWO_R_SC:.1f}x TWO_R_SC)")

# Split into 12 parallel shards of 33 certificates each (12 * 33 = 396)
N_SHARDS = 12
SHARD_SZ = 33
assert N_SHARDS * SHARD_SZ == 396


def fmt_list(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


for m in range(N_SHARDS):
    lo = m * SHARD_SZ
    hi = lo + SHARD_SZ
    mod_name = f"Certs{m + 1:02d}"
    lines = [
        "import SpatialG1664V2.Krawczyk",
        "",
        f"/-! Pure-kernel Krawczyk certificates `{lo}..{hi - 1}` (shard {m + 1:02d} of {N_SHARDS}) for $G_{{1664}}$. -/",
        "",
        "namespace SpatialG1664V2",
        "",
    ]
    for idx in range(lo, hi):
        item = certs[idx]
        c_str = fmt_list(item["c"])
        a_rows = ",\n  ".join(fmt_list(row) for row in item["A"])
        lines.append(f"def certC_{idx} : List Int := {c_str}")
        lines.append(f"def certA_{idx} : List (List Int) := [\n  {a_rows}\n]")
        lines.append(f"theorem cert_{idx}_ok : checkCert certC_{idx} certA_{idx} = true := by decide")
        lines.append("")
    lines.append(f"def shardC_{m} : List (List Int) := [" + ", ".join(f"certC_{i}" for i in range(lo, hi)) + "]")
    lines.append(f"def shardA_{m} : List (List (List Int)) := [" + ", ".join(f"certA_{i}" for i in range(lo, hi)) + "]")
    lines.append("")
    lines.append(f"theorem shard_{m}_ok : ∀ (k : Fin {SHARD_SZ}),")
    lines.append(f"    checkCert (shardC_{m}.getD k.val []) (shardA_{m}.getD k.val []) = true := by")
    lines.append("  intro k")
    lines.append("  fin_cases k")
    for idx in range(lo, hi):
        lines.append(f"  · exact cert_{idx}_ok")
    lines.append("")
    lines.append("end SpatialG1664V2")
    out_path = LEAN_DIR / f"{mod_name}.lean"
    out_path.write_text("\n".join(lines) + "\n")
    print(f"Wrote {out_path.name} ({out_path.stat().st_size / 1024:.1f} KB)")

# Generate Embeddings792.lean
emb_lines = [
    "import SpatialG1664V2.Asymptotic",
] + [f"import SpatialG1664V2.Certs{m + 1:02d}" for m in range(N_SHARDS)] + [
    "",
    "/-!",
    "# Assembly of All 396 Positive-$K_4$ and 792 $SE(3)$-Distinct Minimally Rigid Embeddings of $G_{1664}$",
    "",
    "Combines the 12 parallel pure-kernel Krawczyk shards (`Certs01..Certs12`, 396 roots sorted strictly",
    "in coordinate 0 with adjacent gap `> 2r = 2^-27`), proves strict injectivity in $O(N)$ kernel steps,",
    "and doubles via $z$-reflection across the base triangle `(baseP0, baseP1, baseP2)` to obtain",
    "**792 pairwise distinct, minimally infinitesimally rigid $SE(3)$-normalized real embeddings**.",
    "-/",
    "",
    "namespace SpatialG1664V2",
    "",
    "def allC : Fin 396 → List Int := fun i =>",
    f"  match i.val / {SHARD_SZ} with",
] + [
    f"  | {m} => shardC_{m}.getD (i.val % {SHARD_SZ}) []" for m in range(N_SHARDS - 1)
] + [
    f"  | _ => shardC_{N_SHARDS - 1}.getD (i.val % {SHARD_SZ}) []",
    "",
    "def allA : Fin 396 → List (List Int) := fun i =>",
    f"  match i.val / {SHARD_SZ} with",
] + [
    f"  | {m} => shardA_{m}.getD (i.val % {SHARD_SZ}) []" for m in range(N_SHARDS - 1)
] + [
    f"  | _ => shardA_{N_SHARDS - 1}.getD (i.val % {SHARD_SZ}) []",
    "",
    "theorem allCerts_ok (i : Fin 396) : checkCert (allC i) (allA i) = true := by",
    "  unfold allC allA",
    f"  have hq : i.val / {SHARD_SZ} < {N_SHARDS} := by omega",
    f"  have hr : i.val % {SHARD_SZ} < {SHARD_SZ} := Nat.mod_lt _ (by decide)",
    f"  let k : Fin {SHARD_SZ} := ⟨i.val % {SHARD_SZ}, hr⟩",
    f"  match hdiv : i.val / {SHARD_SZ} with",
] + [
    f"  | {m} => exact shard_{m}_ok k" for m in range(N_SHARDS)
] + [
    f"  | n + {N_SHARDS} => omega",
    "",
    "/-- O(N) strict separation check in coordinate 0 (`c_{i}[0] + TWO_R_SC < c_{i+1}[0]`). -/",
    "def checkSortedCoord0 : List Int → Bool",
    "  | a :: b :: rest => (a + TWO_R_SC < b) && checkSortedCoord0 (b :: rest)",
    "  | _ => true",
    "",
    "def allCoord0 : List Int :=",
    "  (List.finRange 396).map (fun i => listAt (allC i) 0)",
    "",
    "set_option maxRecDepth 4096 in",
    "theorem allCoord0_strict : checkSortedCoord0 allCoord0 = true := by decide",
    "",
    "private lemma checkSortedCoord0_lt : ∀ (xs : List Int),",
    "    checkSortedCoord0 xs = true →",
    "    ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), i < j →",
    "      xs[i]'hi + TWO_R_SC < xs[j]'hj",
    "  | [], _, _, _, hi, _, _ => by simp at hi",
    "  | [_], _, _, _, hi, hj, hij => by simp at hi hj; omega",
    "  | a :: b :: rest, h, i, j, hi, hj, hij => by",
    "    simp only [checkSortedCoord0, Bool.and_eq_true, decide_eq_true_eq] at h",
    "    rcases h with ⟨hab, hrest⟩",
    "    have ih := checkSortedCoord0_lt (b :: rest) hrest",
    "    cases i with",
    "    | zero =>",
    "      cases j with",
    "      | zero => omega",
    "      | succ j' =>",
    "        cases j' with",
    "        | zero => simpa using hab",
    "        | succ j'' =>",
    "          have hstep := ih 0 (j'' + 1) (by simp) (Nat.lt_of_succ_lt_succ hj) (by omega)",
    "          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hstep ⊢",
    "          have hpos : (0 : Int) < TWO_R_SC := by unfold TWO_R_SC BC BR; decide",
    "          omega",
    "    | succ i' =>",
    "      cases j with",
    "      | zero => omega",
    "      | succ j' =>",
    "        exact ih i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hij)",
    "",
    "private lemma allC_coord0_lt {i j : Fin 396} (hij : i < j) :",
    "    listAt (allC i) 0 + TWO_R_SC < listAt (allC j) 0 := by",
    "  have h := checkSortedCoord0_lt allCoord0 allCoord0_strict i.val j.val",
    "    (by simp [allCoord0]) (by simp [allCoord0]) hij",
    "  simpa [allCoord0] using h",
    "",
    "/-- All 396 positively oriented $K_4$-fixed real embeddings of $G_{1664}$, each unconditionally",
    "certified minimally infinitesimally rigid (both infinitesimally rigid and edge-independent). -/",
    "theorem g1664_has_396_posK4_minimally_rigid_embeddings :",
    "    ∃ emb : Fin 396 → (Fin 10 → R3),",
    "      Function.Injective emb ∧",
    "      (∀ i, IsPosK4Embedding (emb i)) ∧",
    "      (∀ i, IsInfinitesimallyRigid G1664Edges (emb i)) ∧",
    "      (∀ i, RigidityMapSurjective G1664Edges (emb i)) := by",
    "  have hex : ∀ i : Fin 396, ∃ x : Vec18,",
    "      x ∈ Metric.closedBall (certMid (allC i)) R_RAD ∧",
    "      (∀ r : Fin 18, F x r = 0) ∧",
    "      (∀ v : Vec18, (∀ r : Fin 18, (∑ k : Fin 18, DF x r k * v k) = 0) → v = 0) :=",
    "    fun i => checkCert_sound (allC i) (allA i) (allCerts_ok i)",
    "  choose xs hball hF hDF using hex",
    "  refine ⟨fun i => unpackEmb (xs i), ?_, fun i => isPosK4Embedding_of_F_zero (hF i),",
    "    fun i => (minimallyRigid_of_DF_injective (hDF i)).1,",
    "    fun i => (minimallyRigid_of_DF_injective (hDF i)).2⟩",
    "  have hlt_x4 : ∀ {i j : Fin 396}, i < j → (unpackEmb (xs i) 4).1 < (unpackEmb (xs j) 4).1 := by",
    "    intro i j hij",
    "    have hint := allC_coord0_lt hij",
    "    have hR : (listAt (allC i) 0 : ℝ) + (TWO_R_SC : ℝ) < (listAt (allC j) 0 : ℝ) := by",
    "      exact_mod_cast hint",
    "    have hSC : (0 : ℝ) < (SC : ℝ) := sc_pos",
    "    have hmid : certMid (allC i) 0 + 2 * R_RAD < certMid (allC j) 0 := by",
    "      unfold certMid",
    "      have h2r : 2 * R_RAD = (TWO_R_SC : ℝ) / (SC : ℝ) := by",
    "        unfold R_RAD TWO_R_SC SR SC BC BR; norm_num",
    "      rw [h2r, ← add_div]",
    "      exact div_lt_div_of_pos_right hR hSC",
    "    have hi1 : |xs i 0 - certMid (allC i) 0| ≤ R_RAD :=",
    "      le_trans (dist_le_pi_dist (xs i) (certMid (allC i)) 0) (Metric.mem_closedBall.mp (hball i))",
    "    have hj1 : |xs j 0 - certMid (allC j) 0| ≤ R_RAD :=",
    "      le_trans (dist_le_pi_dist (xs j) (certMid (allC j)) 0) (Metric.mem_closedBall.mp (hball j))",
    "    rw [abs_le] at hi1 hj1",
    "    have hx4 : ∀ x : Vec18, (unpackEmb x 4).1 = x 0 := fun _ => by simp [unpackEmb]",
    "    rw [hx4, hx4]",
    "    linarith",
    "  intro i j hEq",
    "  rcases lt_trichotomy i j with hij | rfl | hji",
    "  · have h := hlt_x4 hij",
    "    have h4 := congrArg (fun E : Fin 10 → R3 => (E 4).1) hEq",
    "    linarith",
    "  · rfl",
    "  · have h := hlt_x4 hji",
    "    have h4 := congrArg (fun E : Fin 10 → R3 => (E 4).1) hEq",
    "    linarith",
    "",
    "/-- All **792** pairwise distinct $SE(3)$-normalized real embeddings of $G_{1664}$ (396 with",
    "`z_3 = +316` and 396 mirror reflections with `z_3 = -316`), EVERY ONE minimally infinitesimally rigid. -/",
    "theorem g1664_has_792_minimally_rigid_embeddings :",
    "    ∃ emb : Fin 792 → (Fin 10 → R3),",
    "      Function.Injective emb ∧",
    "      (∀ i, IsNormalizedEmbedding (emb i)) ∧",
    "      (∀ i, IsInfinitesimallyRigid G1664Edges (emb i)) ∧",
    "      (∀ i, RigidityMapSurjective G1664Edges (emb i)) := by",
    "  rcases g1664_has_396_posK4_minimally_rigid_embeddings with ⟨e396, hinj, hpos, hrig, hsurj⟩",
    "  let e792 : Fin 792 → (Fin 10 → R3) := fun i =>",
    "    if h : i.val < 396 then e396 ⟨i.val, h⟩",
    "    else reflectZ (e396 ⟨i.val - 396, by omega⟩)",
    "  refine ⟨e792, ?_, ?_, ?_, ?_⟩",
    "  · intro i j hEq",
    "    by_cases hi : i.val < 396 <;> by_cases hj : j.val < 396",
    "    · simp only [e792, hi, hj, ↓reduceDIte] at hEq",
    "      have hfin := hinj hEq",
    "      have hv := congrArg Fin.val hfin",
    "      exact Fin.ext hv",
    "    · simp only [e792, hi, hj, ↓reduceDIte] at hEq",
    "      exact absurd hEq (reflectZ_ne_posK4 (hpos _) (hpos _))",
    "    · simp only [e792, hi, hj, ↓reduceDIte] at hEq",
    "      exact absurd hEq.symm (reflectZ_ne_posK4 (hpos _) (hpos _))",
    "    · simp only [e792, hi, hj, ↓reduceDIte] at hEq",
    "      have hfin := hinj (reflectZ_injective hEq)",
    "      have hv := congrArg Fin.val hfin",
    "      ext; dsimp at hv; omega",
    "  · intro i; unfold e792; split_ifs with hi",
    "    · exact (hpos _).1",
    "    · exact reflectZ_isNormalizedEmbedding (hpos _).1",
    "  · intro i; unfold e792; split_ifs with hi",
    "    · exact hrig _",
    "    · exact reflectZ_infinitesimallyRigid _ (hrig _)",
    "  · intro i; unfold e792; split_ifs with hi",
    "    · exact hsurj _",
    "    · exact reflectZ_rigidityMapSurjective _ (hsurj _)",
    "",
    "end SpatialG1664V2",
]
(LEAN_DIR / "Embeddings792.lean").write_text("\n".join(emb_lines) + "\n")
print("Wrote Embeddings792.lean")

# Generate root SpatialG1664V2.lean
root_lean = """import SpatialG1664V2.Graph
import SpatialG1664V2.Krawczyk
import SpatialG1664V2.Rigidity
import SpatialG1664V2.Asymptotic
import SpatialG1664V2.Embeddings792

/-!
# Spatial $G_{1664}$ (v2): 792 Minimally Infinitesimally Rigid Real Embeddings in $\\mathbb{R}^3$
# and New World-Record Asymptotic Lower Bound $\\Omega(396^{|V|/6}) = \\Omega(2.70987^{|V|})$

Root module exporting the complete unconditional Lean 4.36.0 formal proofs (pure kernel
reduction, standard Lean foundations `[propext, Classical.choice, Quot.sound]` only):
- `SpatialG1664V2.se3_fixing_base_is_id`: Any proper rigid motion `(R, v) ∈ SE(3)` fixing the
  integer base triangle `(baseP0, baseP1, baseP2)` is the identity.
- `SpatialG1664V2.g1664_has_396_posK4_minimally_rigid_embeddings`: 396 pairwise distinct
  positively oriented $K_4$-fixed real embeddings, every one minimally infinitesimally rigid.
- `SpatialG1664V2.g1664_has_792_minimally_rigid_embeddings`: The 10-vertex, 24-edge spatial graph
  $G_{1664}$ (`code = 4894450217603`) with exact integer squared edge lengths `witnessLenSq`
  (`Q = 2000`) has at least **792** pairwise distinct $SE(3)$-normalized real embeddings in
  $\\mathbb{R}^3$ (396 per $K_4$-base orientation), EVERY ONE certified minimally infinitesimally rigid.
- `SpatialG1664V2.fan_g1664_asymptotic_lower_bound`: For every $k \\in \\mathbb{N}$, the
  $(6k + 4)$-vertex, $(18k + 6)$-edge $K_4$-fan graph `FanG1664 k` (satisfying $|E| + 6 = 3|V|$)
  has at least $2 \\cdot 396^k$ pairwise distinct $SE(3)$-normalized real embeddings in $\\mathbb{R}^3$,
  EVERY ONE certified **minimally infinitesimally rigid** (infinitesimally rigid + surjective
  rigidity map, so removing any single edge yields a strictly non-trivial infinitesimal flex).
- `SpatialG1664V2.asymptotic_growth_rate_record`: Certified strict separation over ALL prior records
  $$132^{1/5} < 144^{1/5} < 390^{1/6} < 396^{1/6} \\quad (2.70987 < 396^{1/6}).$$
-/

namespace SpatialG1664V2

/-- Main asymptotic lower bound and minimal infinitesimal rigidity theorem for the
$(6k + 4)$-vertex $K_4$-fan spatial graph `FanG1664 k`. -/
theorem fan_g1664_asymptotic_lower_bound (k : Nat) :
    Fintype.card (FanVertex k) = 6 * k + 4 ∧
    Fintype.card (FanEdge k) = 18 * k + 6 ∧
    Fintype.card (FanEdge k) + 6 = 3 * Fintype.card (FanVertex k) ∧
    Fintype.card (Bool × (Fin k → Fin 396)) = 2 * 396 ^ k ∧
    ∃ embF : (Bool × (Fin k → Fin 396)) → (FanVertex k → R3),
      Function.Injective embF ∧
      (∀ cfg, IsFanNormalizedEmbedding k (embF cfg)) ∧
      (∀ cfg, IsInfinitesimallyRigid (fanEdgeEndpoints k) (embF cfg)) ∧
      (∀ cfg, RigidityMapSurjective (fanEdgeEndpoints k) (embF cfg)) ∧
      (∀ cfg (e0 : FanEdge k), ∃ v : FanVertex k → R3,
        (∀ e : FanEdge k, e ≠ e0 → edgeVel (embF cfg) v (fanEdgeEndpoints k e) = 0) ∧
        ¬ IsTrivialFlex (embF cfg) v) := by
  rcases g1664_has_396_posK4_minimally_rigid_embeddings with ⟨emb, hinj, hpos, hrig, hsurj⟩
  refine ⟨fanVertex_card k, fanEdge_card k, fan_maxwell_count k, ?_,
    glueEmbedding emb, glueEmbedding_injective emb hinj hpos,
    glueEmbedding_isNormalized emb hpos,
    glueEmbedding_infinitesimallyRigid emb hpos hrig,
    glueEmbedding_rigidityMapSurjective emb hpos hsurj,
    fun cfg e0 => nonTrivialFlex_without_edge (fanEdgeEndpoints k) (glueEmbedding emb cfg)
      (glueEmbedding_rigidityMapSurjective emb hpos hsurj cfg) e0⟩
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ]

/-- Certified strict separation over ALL previous records ($132^{1/5}$ from Bartzos et al.,
$144^{1/5}$ from $G_{160}$, and $390^{1/6}$ from $G_{1664}$ v1) to our new world-record growth
base $396^{1/6} > 2.70987$. -/
theorem asymptotic_growth_rate_record :
    (132 : ℝ) ^ ((1 : ℝ) / 5) < (265533 : ℝ) / 100000 ∧
    (144 : ℝ) ^ ((1 : ℝ) / 5) < (270193 : ℝ) / 100000 ∧
    (390 : ℝ) ^ ((1 : ℝ) / 6) < (270299 : ℝ) / 100000 ∧
    (270987 : ℝ) / 100000 < (396 : ℝ) ^ ((1 : ℝ) / 6) ∧
    (132 : ℝ) ^ ((1 : ℝ) / 5) < (144 : ℝ) ^ ((1 : ℝ) / 5) ∧
    (144 : ℝ) ^ ((1 : ℝ) / 5) < (390 : ℝ) ^ ((1 : ℝ) / 6) ∧
    (390 : ℝ) ^ ((1 : ℝ) / 6) < (396 : ℝ) ^ ((1 : ℝ) / 6) :=
  growth_base_strict_record

end SpatialG1664V2
"""
(ROOT / "lean" / "SpatialG1664V2.lean").write_text(root_lean)
print("Wrote SpatialG1664V2.lean")
