import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Spatial Graph $G_{1664}$ (`code = 4894450217603`), Exact Integer $K_4$ Witness (`Q = 2000`), and $SE(3)$ Normalization

Defines the 10-vertex, 24-edge minimally rigid spatial graph $G_{1664}$ (containing a $K_4$ base
on vertices `{0, 1, 2, 3}`, complex embedding count $c_3(G_{1664}) = 1664$ from
Grasegger–Koutschan–Tsigaridas 2020), our new exact small-integer squared edge-length witness
`witnessLenSq` (`Q = 2000`, all 24 squared edge lengths in `[27503, 12217812]`), exact integer $K_4$
base coordinates, and the unconditional proof that any proper rigid motion `(R, v) ∈ SE(3)`
fixing the base triangle `(baseP0, baseP1, baseP2)` is the identity.
-/

namespace SpatialG1664V2

abbrev R3 := ℝ × ℝ × ℝ

-- =========================================================================
-- 3D real vector operations
-- =========================================================================

def vadd (a b : R3) : R3 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def vsub (a b : R3) : R3 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
def vdot (a b : R3) : ℝ := a.1 * b.1 + (a.2.1 * b.2.1 + a.2.2 * b.2.2)
def vcross (a b : R3) : R3 :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1,
   a.2.2 * b.1 - a.1 * b.2.2,
   a.1 * b.2.1 - a.2.1 * b.1)

def distSq (a b : R3) : ℝ := vdot (vsub a b) (vsub a b)

-- =========================================================================
-- The 10-vertex, 24-edge graph G1664 (6 K4-base edges + 18 free edges)
-- =========================================================================

/-- The 24 edges of $G_{1664}$: indices `0..5` form the $K_4$ base on `{0, 1, 2, 3}`;
indices `6..23` are the 18 remaining edges incident to free vertices `{4, 5, 6, 7, 8, 9}`. -/
def G1664Edges (e : Fin 24) : Fin 10 × Fin 10 :=
  match e.val with
  | 0  => (0, 1)
  | 1  => (0, 2)
  | 2  => (1, 2)
  | 3  => (0, 3)
  | 4  => (1, 3)
  | 5  => (2, 3)
  | 6  => (4, 5)
  | 7  => (4, 6)
  | 8  => (5, 1)
  | 9  => (6, 2)
  | 10 => (5, 7)
  | 11 => (6, 7)
  | 12 => (0, 7)
  | 13 => (2, 7)
  | 14 => (4, 8)
  | 15 => (5, 8)
  | 16 => (6, 8)
  | 17 => (0, 8)
  | 18 => (1, 8)
  | 19 => (4, 3)
  | 20 => (4, 9)
  | 21 => (5, 9)
  | 22 => (6, 9)
  | _  => (7, 9)

/-- Exact positive integer squared edge lengths for $G_{1664}$ (`Q = 2000`, all in `[27503, 12217812]`). -/
def witnessLenSq (e : Fin 24) : Nat :=
  match e.val with
  | 0  => 165649
  | 1  => 4059536
  | 2  => 4026569
  | 3  => 232194
  | 4  => 286325
  | 5  => 2876874
  | 6  => 209816
  | 7  => 75684
  | 8  => 181081
  | 9  => 3990639
  | 10 => 7958974
  | 11 => 7733729
  | 12 => 7925135
  | 13 => 12217812
  | 14 => 901394
  | 15 => 747736
  | 16 => 688649
  | 17 => 740436
  | 18 => 743447
  | 19 => 352376
  | 20 => 27503
  | 21 => 177831
  | 22 => 50628
  | _  => 7716778

/-- Exact integer coordinates of the $K_4$ base tetrahedron (positive orientation `z_3 = +316`). -/
def baseP0 : R3 := (0, 0, 0)
def baseP1 : R3 := (407, 0, 0)
def baseP2 : R3 := (244, 2000, 0)
def baseP3 : R3 := (137, 337, 316)

/-- Exact integer coordinates of the $K_4$ base vertices as integer triples (for kernel arithmetic). -/
def baseInt (v : Nat) : Int × Int × Int :=
  match v with
  | 0 => (0, 0, 0)
  | 1 => (407, 0, 0)
  | 2 => (244, 2000, 0)
  | _ => (137, 337, 316)

/-- The 18 free edges as `(u, v, l2)` triples for fast kernel evaluation. -/
def freeEdgeData (r : Fin 18) : Nat × Nat × Int :=
  let e : Fin 24 := ⟨r.val + 6, by omega⟩
  ((G1664Edges e).1.val, (G1664Edges e).2.val, (witnessLenSq e : Int))

-- Verify all 6 base edges match the exact integer K4 tetrahedron coordinates
lemma base_distSq_01 : distSq baseP0 baseP1 = (witnessLenSq 0 : ℝ) := by
  unfold distSq vdot vsub baseP0 baseP1 witnessLenSq; norm_num

lemma base_distSq_02 : distSq baseP0 baseP2 = (witnessLenSq 1 : ℝ) := by
  unfold distSq vdot vsub baseP0 baseP2 witnessLenSq; norm_num

lemma base_distSq_12 : distSq baseP1 baseP2 = (witnessLenSq 2 : ℝ) := by
  unfold distSq vdot vsub baseP1 baseP2 witnessLenSq; norm_num

lemma base_distSq_03 : distSq baseP0 baseP3 = (witnessLenSq 3 : ℝ) := by
  unfold distSq vdot vsub baseP0 baseP3 witnessLenSq; norm_num

lemma base_distSq_13 : distSq baseP1 baseP3 = (witnessLenSq 4 : ℝ) := by
  unfold distSq vdot vsub baseP1 baseP3 witnessLenSq; norm_num

lemma base_distSq_23 : distSq baseP2 baseP3 = (witnessLenSq 5 : ℝ) := by
  unfold distSq vdot vsub baseP2 baseP3 witnessLenSq; norm_num

-- =========================================================================
-- SE(3)-normalized embeddings and z-reflection
-- =========================================================================

/-- An $SE(3)$-normalized real spatial embedding of $G_{1664}$ fixing the base triangle
`(baseP0, baseP1, baseP2)` and satisfying all 24 exact integer squared edge lengths. -/
def IsNormalizedEmbedding (E : Fin 10 → R3) : Prop :=
  E 0 = baseP0 ∧ E 1 = baseP1 ∧ E 2 = baseP2 ∧
  ∀ e : Fin 24, distSq (E (G1664Edges e).1) (E (G1664Edges e).2) = (witnessLenSq e : ℝ)

/-- A positively oriented $K_4$-fixed real embedding of $G_{1664}$ (`E 3 = baseP3`, i.e. `z_3 = +316`). -/
def IsPosK4Embedding (E : Fin 10 → R3) : Prop :=
  IsNormalizedEmbedding E ∧ E 3 = baseP3

/-- Global reflection across the `z = 0` plane containing `(baseP0, baseP1, baseP2)`. -/
def reflectZ {V : Type*} (E : V → R3) : V → R3 :=
  fun i => ((E i).1, (E i).2.1, -(E i).2.2)

lemma distSq_reflectZ (a b : R3) :
    distSq (a.1, a.2.1, -a.2.2) (b.1, b.2.1, -b.2.2) = distSq a b := by
  unfold distSq vdot vsub
  ring

lemma reflectZ_isNormalizedEmbedding {E : Fin 10 → R3} (hE : IsNormalizedEmbedding E) :
    IsNormalizedEmbedding (reflectZ E) := by
  rcases hE with ⟨h0, h1, h2, hedge⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [reflectZ, h0, baseP0]
  · simp [reflectZ, h1, baseP1]
  · simp [reflectZ, h2, baseP2]
  · intro e
    simpa [reflectZ, distSq_reflectZ] using hedge e

lemma reflectZ_ne_posK4 {E1 E2 : Fin 10 → R3}
    (h1 : IsPosK4Embedding E1) (h2 : IsPosK4Embedding E2) :
    E1 ≠ reflectZ E2 := by
  intro heq
  have h3 := congrFun heq 3
  rw [h1.2] at h3
  simp only [reflectZ, h2.2, baseP3, Prod.mk.injEq] at h3
  norm_num at h3

lemma reflectZ_injective {V : Type*} : Function.Injective (reflectZ (V := V)) := by
  intro E1 E2 heq
  funext v
  have hv := congrFun heq v
  simp only [reflectZ, Prod.mk.injEq, neg_inj] at hv
  exact Prod.ext hv.1 (Prod.ext hv.2.1 hv.2.2)

-- =========================================================================
-- SE(3) rigidity of the base triangle (baseP0, baseP1, baseP2)
-- =========================================================================

/-- Action of a rigid motion `(R, v) ∈ SE(3)` on `ℝ³`. -/
def applySE3 (R : Fin 3 → Fin 3 → ℝ) (v : R3) (p : R3) : R3 :=
  (R 0 0 * p.1 + R 0 1 * p.2.1 + R 0 2 * p.2.2 + v.1,
   R 1 0 * p.1 + R 1 1 * p.2.1 + R 1 2 * p.2.2 + v.2.1,
   R 2 0 * p.1 + R 2 1 * p.2.1 + R 2 2 * p.2.2 + v.2.2)

/-- Any proper orthogonal transformation `R ∈ SO(3)` and translation `v ∈ ℝ³` fixing the
base triangle `(baseP0, baseP1, baseP2)` is the identity on `ℝ³`. -/
theorem se3_fixing_base_is_id
    (R : Fin 3 → Fin 3 → ℝ) (v : R3)
    (horth : ∀ i j : Fin 3, R 0 i * R 0 j + R 1 i * R 1 j + R 2 i * R 2 j = if i = j then 1 else 0)
    (hdet : R 0 0 * (R 1 1 * R 2 2 - R 1 2 * R 2 1)
          - R 0 1 * (R 1 0 * R 2 2 - R 1 2 * R 2 0)
          + R 0 2 * (R 1 0 * R 2 1 - R 1 1 * R 2 0) = 1)
    (hfix0 : applySE3 R v baseP0 = baseP0)
    (hfix1 : applySE3 R v baseP1 = baseP1)
    (hfix2 : applySE3 R v baseP2 = baseP2) :
    ∀ p : R3, applySE3 R v p = p := by
  have hv : v.1 = 0 ∧ v.2.1 = 0 ∧ v.2.2 = 0 := by
    simp only [applySE3, baseP0, mul_zero, add_zero, zero_add, Prod.mk.injEq] at hfix0
    exact hfix0
  have hc0 : R 0 0 = 1 ∧ R 1 0 = 0 ∧ R 2 0 = 0 := by
    simp only [applySE3, baseP1, hv.1, hv.2.1, hv.2.2, mul_zero, add_zero, Prod.mk.injEq] at hfix1
    refine ⟨by linarith, by linarith, by linarith⟩
  have hc1 : R 0 1 = 0 ∧ R 1 1 = 1 ∧ R 2 1 = 0 := by
    simp only [applySE3, baseP2, hv.1, hv.2.1, hv.2.2, hc0.1, hc0.2.1, hc0.2.2,
               mul_zero, zero_mul, one_mul, add_zero, Prod.mk.injEq] at hfix2
    refine ⟨by linarith, by linarith, by linarith⟩
  have hc2_0 : R 0 2 = 0 := by
    have h := horth 0 2
    simp only [hc0.1, hc0.2.1, hc0.2.2, one_mul, zero_mul, add_zero] at h
    simpa using h
  have hc2_1 : R 1 2 = 0 := by
    have h := horth 1 2
    simp only [hc1.1, hc1.2.1, hc1.2.2, one_mul, zero_mul, add_zero, zero_add] at h
    simpa using h
  have hc2_2 : R 2 2 = 1 := by
    simp only [hc0.1, hc0.2.1, hc0.2.2, hc1.1, hc1.2.1, hc1.2.2, hc2_0, hc2_1] at hdet
    linarith
  intro p
  simp only [applySE3, hv.1, hv.2.1, hv.2.2,
             hc0.1, hc0.2.1, hc0.2.2, hc1.1, hc1.2.1, hc1.2.2, hc2_0, hc2_1, hc2_2]
  ext <;> ring

end SpatialG1664V2
