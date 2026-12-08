import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Normed.Field.Basic
import SpatialG1664V2.Graph

/-!
# Exact Quadratic Krawczyk / Banach Contraction Certification Engine for $G_{1664}$

Provides a purely algebraic, zero-calculus, zero-interval-arithmetic certification theorem
`checkCert_sound` for the 18-variable quadratic squared-distance system `F : (Fin 18 → ℝ) → (Fin 18 → ℝ)`
of $G_{1664}$ with fixed integer $K_4$ base `(baseP0, baseP1, baseP2, baseP3)`.

For each certificate `(cInt, aRows)` (exact dyadic midpoint `c = cInt / 2^48`, exact dyadic
approximate inverse Jacobian `A = aRows / 2^24`, radius `r = 2^-28`), a single pure-kernel
integer check `checkCert cInt aRows = true` unconditionally implies via Mathlib's
`ContractingWith.exists_fixedPoint'` that the closed $\ell_\infty$ ball `Metric.closedBall c r`
contains a unique exact solution `x*` satisfying:
1. `F x* = 0` (hence `unpackEmb x*` is an exact `IsPosK4Embedding`), and
2. the reduced `18 × 18` rigidity Jacobian `DF x*` is injective (hence bijective on `ℝ¹⁸`).
-/

namespace SpatialG1664V2

abbrev Vec18 := Fin 18 → ℝ

-- =========================================================================
-- Dyadic scaling constants (exact powers of 2)
-- =========================================================================

def BC : Nat := 48
def BA : Nat := 24
def BR : Nat := 28

def SC : Int := 2 ^ BC
def SA : Int := 2 ^ BA
def SR : Int := 2 ^ BR
def SC2 : Int := 2 ^ (2 * BC)
def DIAG_SC : Int := 2 ^ (BA + BC)
def AF_RHS : Int := 2 ^ (BA + 2 * BC - BR - 1)
def K_RHS : Int := 2 ^ (BA + BC + BR - 1)

noncomputable def R_RAD : ℝ := 1 / (SR : ℝ)

lemma sc_pos : (0 : ℝ) < (SC : ℝ) := by unfold SC BC; norm_num
lemma sa_pos : (0 : ℝ) < (SA : ℝ) := by unfold SA BA; norm_num
lemma sr_pos : (0 : ℝ) < (SR : ℝ) := by unfold SR BR; norm_num
lemma r_rad_pos : (0 : ℝ) < R_RAD := by unfold R_RAD; exact div_pos one_pos sr_pos

lemma int_natAbs_cast (a : Int) : ((a.natAbs : Int) : ℝ) = |(a : ℝ)| := by
  rcases Int.natAbs_eq a with h | h
  · have ha : (0 : ℝ) ≤ (a : ℝ) := by
      have : (0 : Int) ≤ a := by omega
      exact_mod_cast this
    rw [abs_of_nonneg ha]
    exact_mod_cast h.symm
  · have ha : (a : ℝ) ≤ 0 := by
      have : a ≤ (0 : Int) := by omega
      exact_mod_cast this
    rw [abs_of_nonpos ha]
    have hneg : (a.natAbs : Int) = -a := by omega
    exact_mod_cast hneg

-- =========================================================================
-- Unpacking Vec18 into a 10-vertex spatial embedding, F, and DF
-- =========================================================================

def r3Coord (p : R3) (c : Nat) : ℝ :=
  match c with
  | 0 => p.1
  | 1 => p.2.1
  | _ => p.2.2

/-- Unpack 18 free coordinates `(p4, p5, p6, p7, p8, p9)` together with the fixed integer
$K_4$ base `(baseP0, baseP1, baseP2, baseP3)` into a 10-vertex configuration in `ℝ³`. -/
def unpackEmb (x : Vec18) (v : Fin 10) : R3 :=
  if h : v.val < 4 then
    match v.val with
    | 0 => baseP0
    | 1 => baseP1
    | 2 => baseP2
    | _ => baseP3
  else
    (x ⟨3 * (v.val - 4), by omega⟩,
     x ⟨3 * (v.val - 4) + 1, by omega⟩,
     x ⟨3 * (v.val - 4) + 2, by omega⟩)

lemma unpackEmb_0 (x : Vec18) : unpackEmb x 0 = baseP0 := by simp [unpackEmb]
lemma unpackEmb_1 (x : Vec18) : unpackEmb x 1 = baseP1 := by simp [unpackEmb]
lemma unpackEmb_2 (x : Vec18) : unpackEmb x 2 = baseP2 := by simp [unpackEmb]
lemma unpackEmb_3 (x : Vec18) : unpackEmb x 3 = baseP3 := by simp [unpackEmb]

/-- The 18 free-edge squared-distance residuals `F : ℝ¹⁸ → ℝ¹⁸`. -/
def F (x : Vec18) (r : Fin 18) : ℝ :=
  let e := G1664Edges ⟨r.val + 6, by omega⟩
  distSq (unpackEmb x e.1) (unpackEmb x e.2) - (witnessLenSq ⟨r.val + 6, by omega⟩ : ℝ)

/-- Exact `18 × 18` Jacobian `DF x r c = ∂(F x r)/∂(x c)`. -/
def DF (x : Vec18) (r c : Fin 18) : ℝ :=
  let e := G1664Edges ⟨r.val + 6, by omega⟩
  let w := c.val / 3 + 4
  let coord := c.val % 3
  let diff := vsub (unpackEmb x e.1) (unpackEmb x e.2)
  if e.1.val = w then 2 * r3Coord diff coord
  else if e.2.val = w then -2 * r3Coord diff coord
  else 0

/-- `F x = 0` implies `unpackEmb x` is an exact positively oriented $K_4$-fixed embedding. -/
theorem isPosK4Embedding_of_F_zero {x : Vec18} (hF : ∀ r : Fin 18, F x r = 0) :
    IsPosK4Embedding (unpackEmb x) := by
  refine ⟨⟨unpackEmb_0 x, unpackEmb_1 x, unpackEmb_2 x, ?_⟩, unpackEmb_3 x⟩
  intro e
  by_cases he : e.val < 6
  · fin_cases e
    · simpa [G1664Edges, unpackEmb_0, unpackEmb_1] using base_distSq_01
    · simpa [G1664Edges, unpackEmb_0, unpackEmb_2] using base_distSq_02
    · simpa [G1664Edges, unpackEmb_1, unpackEmb_2] using base_distSq_12
    · simpa [G1664Edges, unpackEmb_0, unpackEmb_3] using base_distSq_03
    · simpa [G1664Edges, unpackEmb_1, unpackEmb_3] using base_distSq_13
    · simpa [G1664Edges, unpackEmb_2, unpackEmb_3] using base_distSq_23
    all_goals (dsimp at he; omega)
  · have hr := hF ⟨e.val - 6, by omega⟩
    unfold F at hr
    have heq : (⟨e.val - 6 + 6, by omega⟩ : Fin 24) = e := by ext; dsimp; omega
    rw [heq] at hr
    linarith

-- =========================================================================
-- Exact quadratic midpoint identity: F(x) - F(y) = DF((x+y)/2) * (x - y)
-- =========================================================================

private lemma sum_fin18_eq_6x3 (f : Fin 18 → ℝ) :
    (∑ c : Fin 18, f c) =
      (f 0 + f 1 + f 2) + (f 3 + f 4 + f 5) + (f 6 + f 7 + f 8) +
      (f 9 + f 10 + f 11) + (f 12 + f 13 + f 14) + (f 15 + f 16 + f 17) := by
  have h18 : (Finset.univ : Finset (Fin 18)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} := by decide
  rw [h18]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma g1664_free_edges_ne (r : Fin 18) :
    (G1664Edges ⟨r.val + 6, by omega⟩).1 ≠ (G1664Edges ⟨r.val + 6, by omega⟩).2 := by
  fin_cases r <;> decide

private lemma unpackEmb_mid (x y : Vec18) (v : Fin 10) :
    unpackEmb (fun k => (x k + y k) / 2) v =
      (((unpackEmb x v).1 + (unpackEmb y v).1) / 2,
       ((unpackEmb x v).2.1 + (unpackEmb y v).2.1) / 2,
       ((unpackEmb x v).2.2 + (unpackEmb y v).2.2) / 2) := by
  unfold unpackEmb
  split_ifs with hv
  · fin_cases v
    · simp [baseP0]
    · simp [baseP1]
    · simp [baseP2]
    · simp [baseP3]
    all_goals (dsimp at hv; omega)
  · rfl

private lemma df_vtx_block_sum (z v : Vec18) (r : Fin 18) (w : Fin 10) (hw : 4 ≤ w.val) :
    let e := G1664Edges ⟨r.val + 6, by omega⟩
    let j0 : Fin 18 := ⟨3 * (w.val - 4), by omega⟩
    let j1 : Fin 18 := ⟨3 * (w.val - 4) + 1, by omega⟩
    let j2 : Fin 18 := ⟨3 * (w.val - 4) + 2, by omega⟩
    let vw : R3 := (v j0, v j1, v j2)
    DF z r j0 * v j0 + DF z r j1 * v j1 + DF z r j2 * v j2 =
      if e.1 = w then 2 * vdot (vsub (unpackEmb z e.1) (unpackEmb z e.2)) vw
      else if e.2 = w then -2 * vdot (vsub (unpackEmb z e.1) (unpackEmb z e.2)) vw
      else 0 := by
  dsimp only
  have hdiv0 : 3 * (w.val - 4) / 3 + 4 = w.val := by omega
  have hdiv1 : (3 * (w.val - 4) + 1) / 3 + 4 = w.val := by omega
  have hdiv2 : (3 * (w.val - 4) + 2) / 3 + 4 = w.val := by omega
  have hmod0 : 3 * (w.val - 4) % 3 = 0 := by omega
  have hmod1 : (3 * (w.val - 4) + 1) % 3 = 1 := by omega
  have hmod2 : (3 * (w.val - 4) + 2) % 3 = 2 := by omega
  unfold DF
  simp only [hdiv0, hdiv1, hdiv2, hmod0, hmod1, hmod2, r3Coord]
  by_cases h1 : (G1664Edges ⟨r.val + 6, by omega⟩).1 = w
  · have h1v : (G1664Edges ⟨r.val + 6, by omega⟩).1.val = w.val := congrArg Fin.val h1
    simp only [h1, h1v, ↓reduceIte, vdot, vsub]; ring
  · have h1v : (G1664Edges ⟨r.val + 6, by omega⟩).1.val ≠ w.val := fun h => h1 (Fin.ext h)
    by_cases h2 : (G1664Edges ⟨r.val + 6, by omega⟩).2 = w
    · have h2v : (G1664Edges ⟨r.val + 6, by omega⟩).2.val = w.val := congrArg Fin.val h2
      simp only [h1, h1v, h2, h2v, ↓reduceIte, vdot, vsub]; ring
    · have h2v : (G1664Edges ⟨r.val + 6, by omega⟩).2.val ≠ w.val := fun h => h2 (Fin.ext h)
      simp only [h1, h1v, h2, h2v, ↓reduceIte]; ring

/-- For any velocity field `v : Vec18` (zero on base vertices `0..3`), `DF z * v` equals
twice the edge-velocity vector `2 * (p_u(z) - p_v(z)) · (v_u - v_v)`. -/
lemma DF_mul_vec_eq (z v : Vec18) (r : Fin 18) :
    let e := G1664Edges ⟨r.val + 6, by omega⟩
    let vExt : Fin 10 → R3 := fun w =>
      if h : w.val < 4 then (0, 0, 0)
      else (v ⟨3 * (w.val - 4), by omega⟩, v ⟨3 * (w.val - 4) + 1, by omega⟩, v ⟨3 * (w.val - 4) + 2, by omega⟩)
    (∑ c : Fin 18, DF z r c * v c) =
      2 * vdot (vsub (unpackEmb z e.1) (unpackEmb z e.2)) (vsub (vExt e.1) (vExt e.2)) := by
  dsimp only
  set e := G1664Edges ⟨r.val + 6, by omega⟩
  set d := vsub (unpackEmb z e.1) (unpackEmb z e.2)
  set vExt : Fin 10 → R3 := fun w =>
    if h : w.val < 4 then (0, 0, 0)
    else (v ⟨3 * (w.val - 4), by omega⟩, v ⟨3 * (w.val - 4) + 1, by omega⟩, v ⟨3 * (w.val - 4) + 2, by omega⟩)
  rw [sum_fin18_eq_6x3]
  have b4 : DF z r 0 * v 0 + DF z r 1 * v 1 + DF z r 2 * v 2 =
      if e.1 = 4 then 2 * vdot d (v 0, v 1, v 2) else if e.2 = 4 then -2 * vdot d (v 0, v 1, v 2) else 0 :=
    df_vtx_block_sum z v r 4 (by decide)
  have b5 : DF z r 3 * v 3 + DF z r 4 * v 4 + DF z r 5 * v 5 =
      if e.1 = 5 then 2 * vdot d (v 3, v 4, v 5) else if e.2 = 5 then -2 * vdot d (v 3, v 4, v 5) else 0 :=
    df_vtx_block_sum z v r 5 (by decide)
  have b6 : DF z r 6 * v 6 + DF z r 7 * v 7 + DF z r 8 * v 8 =
      if e.1 = 6 then 2 * vdot d (v 6, v 7, v 8) else if e.2 = 6 then -2 * vdot d (v 6, v 7, v 8) else 0 :=
    df_vtx_block_sum z v r 6 (by decide)
  have b7 : DF z r 9 * v 9 + DF z r 10 * v 10 + DF z r 11 * v 11 =
      if e.1 = 7 then 2 * vdot d (v 9, v 10, v 11) else if e.2 = 7 then -2 * vdot d (v 9, v 10, v 11) else 0 :=
    df_vtx_block_sum z v r 7 (by decide)
  have b8 : DF z r 12 * v 12 + DF z r 13 * v 13 + DF z r 14 * v 14 =
      if e.1 = 8 then 2 * vdot d (v 12, v 13, v 14) else if e.2 = 8 then -2 * vdot d (v 12, v 13, v 14) else 0 :=
    df_vtx_block_sum z v r 8 (by decide)
  have b9 : DF z r 15 * v 15 + DF z r 16 * v 16 + DF z r 17 * v 17 =
      if e.1 = 9 then 2 * vdot d (v 15, v 16, v 17) else if e.2 = 9 then -2 * vdot d (v 15, v 16, v 17) else 0 :=
    df_vtx_block_sum z v r 9 (by decide)
  have hne : e.1 ≠ e.2 := g1664_free_edges_ne r
  have hsplit : ∀ (w : Fin 10) (vw : R3),
      (if e.1 = w then 2 * vdot d vw else if e.2 = w then -2 * vdot d vw else 0) =
      (if e.1 = w then 2 * vdot d vw else 0) + (if e.2 = w then -2 * vdot d vw else 0) := by
    intro w vw
    by_cases hw1 : e.1 = w
    · have hw2 : e.2 ≠ w := fun h => hne (hw1.trans h.symm)
      simp [hw1, hw2]
    · simp [hw1]
  have h1 : ∀ u : Fin 10,
      (if u = 4 then 2 * vdot d (v 0, v 1, v 2) else 0) +
      (if u = 5 then 2 * vdot d (v 3, v 4, v 5) else 0) +
      (if u = 6 then 2 * vdot d (v 6, v 7, v 8) else 0) +
      (if u = 7 then 2 * vdot d (v 9, v 10, v 11) else 0) +
      (if u = 8 then 2 * vdot d (v 12, v 13, v 14) else 0) +
      (if u = 9 then 2 * vdot d (v 15, v 16, v 17) else 0) =
      2 * vdot d (vExt u) := by
    intro u; fin_cases u <;> simp [vExt, vdot]
  have h2 : ∀ u : Fin 10,
      (if u = 4 then -2 * vdot d (v 0, v 1, v 2) else 0) +
      (if u = 5 then -2 * vdot d (v 3, v 4, v 5) else 0) +
      (if u = 6 then -2 * vdot d (v 6, v 7, v 8) else 0) +
      (if u = 7 then -2 * vdot d (v 9, v 10, v 11) else 0) +
      (if u = 8 then -2 * vdot d (v 12, v 13, v 14) else 0) +
      (if u = 9 then -2 * vdot d (v 15, v 16, v 17) else 0) =
      -2 * vdot d (vExt u) := by
    intro u; fin_cases u <;> simp [vExt, vdot]
  have h1e := h1 e.1
  have h2e := h2 e.2
  have hlin : 2 * vdot d (vsub (vExt e.1) (vExt e.2)) =
      2 * vdot d (vExt e.1) + (-2 * vdot d (vExt e.2)) := by
    unfold vdot vsub; ring
  have s4 := hsplit 4 (v 0, v 1, v 2)
  have s5 := hsplit 5 (v 3, v 4, v 5)
  have s6 := hsplit 6 (v 6, v 7, v 8)
  have s7 := hsplit 7 (v 9, v 10, v 11)
  have s8 := hsplit 8 (v 12, v 13, v 14)
  have s9 := hsplit 9 (v 15, v 16, v 17)
  rw [b4, b5, b6, b7, b8, b9, s4, s5, s6, s7, s8, s9]
  linarith

/-- Exact algebraic midpoint identity for the quadratic map `F`:
`F x r - F y r = ∑ c, DF ((x + y) / 2) r c * (x c - y c)`. -/
theorem F_sub_eq_DF_mid (x y : Vec18) (r : Fin 18) :
    F x r - F y r = ∑ c : Fin 18, DF (fun k => (x k + y k) / 2) r c * (x c - y c) := by
  have hmul := DF_mul_vec_eq (fun k => (x k + y k) / 2) (fun k => x k - y k) r
  dsimp only at hmul
  rw [hmul]
  set e := G1664Edges ⟨r.val + 6, by omega⟩
  have hvsub : ∀ w : Fin 10,
      (if h : w.val < 4 then ((0 : ℝ), (0 : ℝ), (0 : ℝ))
       else (x ⟨3 * (w.val - 4), by omega⟩ - y ⟨3 * (w.val - 4), by omega⟩,
             x ⟨3 * (w.val - 4) + 1, by omega⟩ - y ⟨3 * (w.val - 4) + 1, by omega⟩,
             x ⟨3 * (w.val - 4) + 2, by omega⟩ - y ⟨3 * (w.val - 4) + 2, by omega⟩)) =
      vsub (unpackEmb x w) (unpackEmb y w) := by
    intro w
    unfold unpackEmb vsub
    split_ifs with hw
    · fin_cases w
      · simp [baseP0]
      · simp [baseP1]
      · simp [baseP2]
      · simp [baseP3]
      all_goals (dsimp at hw; omega)
    · rfl
  rw [hvsub e.1, hvsub e.2, unpackEmb_mid x y e.1, unpackEmb_mid x y e.2]
  unfold F distSq vdot vsub
  ring

-- =========================================================================
-- Exact Lipschitz bound on DF: |(DF z - DF c) * v|_inf <= 24 * δ * M
-- =========================================================================

private lemma abs_r3Coord_vsub_le {z c : Vec18} {δ : ℝ} (hδ : 0 ≤ δ)
    (hzc : ∀ k : Fin 18, |z k - c k| ≤ δ) (v : Fin 10) (coord : Nat) :
    |r3Coord (unpackEmb z v) coord - r3Coord (unpackEmb c v) coord| ≤ δ := by
  unfold unpackEmb
  split_ifs with hv
  · simp [hδ]
  · match coord with
    | 0 => simpa [r3Coord] using hzc ⟨3 * (v.val - 4), by omega⟩
    | 1 => simpa [r3Coord] using hzc ⟨3 * (v.val - 4) + 1, by omega⟩
    | _ + 2 => simpa [r3Coord] using hzc ⟨3 * (v.val - 4) + 2, by omega⟩

private lemma abs_DF_sub_le {z c : Vec18} {δ : ℝ} (hδ : 0 ≤ δ)
    (hzc : ∀ k : Fin 18, |z k - c k| ≤ δ) (r k : Fin 18) :
    |DF z r k - DF c r k| ≤
      if (G1664Edges ⟨r.val + 6, by omega⟩).1.val = k.val / 3 + 4 ∨
         (G1664Edges ⟨r.val + 6, by omega⟩).2.val = k.val / 3 + 4 then 4 * δ else 0 := by
  set e := G1664Edges ⟨r.val + 6, by omega⟩
  set w := k.val / 3 + 4
  set coord := k.val % 3
  have h1 := abs_r3Coord_vsub_le hδ hzc e.1 coord
  have h2 := abs_r3Coord_vsub_le hδ hzc e.2 coord
  have hdiff : |r3Coord (vsub (unpackEmb z e.1) (unpackEmb z e.2)) coord -
                r3Coord (vsub (unpackEmb c e.1) (unpackEmb c e.2)) coord| ≤ 2 * δ := by
    have heq : r3Coord (vsub (unpackEmb z e.1) (unpackEmb z e.2)) coord -
               r3Coord (vsub (unpackEmb c e.1) (unpackEmb c e.2)) coord =
               (r3Coord (unpackEmb z e.1) coord - r3Coord (unpackEmb c e.1) coord) -
               (r3Coord (unpackEmb z e.2) coord - r3Coord (unpackEmb c e.2) coord) := by
      cases coord with
      | zero => simp [r3Coord, vsub]; ring
      | succ n => cases n <;> (simp [r3Coord, vsub]; ring)
    rw [heq]
    calc |(r3Coord (unpackEmb z e.1) coord - r3Coord (unpackEmb c e.1) coord) -
          (r3Coord (unpackEmb z e.2) coord - r3Coord (unpackEmb c e.2) coord)|
        ≤ |r3Coord (unpackEmb z e.1) coord - r3Coord (unpackEmb c e.1) coord| +
          |r3Coord (unpackEmb z e.2) coord - r3Coord (unpackEmb c e.2) coord| := abs_sub _ _
      _ ≤ δ + δ := add_le_add h1 h2
      _ = 2 * δ := by ring
  unfold DF
  dsimp only
  by_cases he1 : e.1.val = w
  · simp only [e, w, he1, ↓reduceIte, true_or]
    have : 2 * r3Coord (vsub (unpackEmb z e.1) (unpackEmb z e.2)) coord -
           2 * r3Coord (vsub (unpackEmb c e.1) (unpackEmb c e.2)) coord =
           2 * (r3Coord (vsub (unpackEmb z e.1) (unpackEmb z e.2)) coord -
                r3Coord (vsub (unpackEmb c e.1) (unpackEmb c e.2)) coord) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · by_cases he2 : e.2.val = w
    · simp only [e, w, he1, he2, ↓reduceIte, or_true]
      have : -2 * r3Coord (vsub (unpackEmb z e.1) (unpackEmb z e.2)) coord -
             -2 * r3Coord (vsub (unpackEmb c e.1) (unpackEmb c e.2)) coord =
             -(2 * (r3Coord (vsub (unpackEmb z e.1) (unpackEmb z e.2)) coord -
                    r3Coord (vsub (unpackEmb c e.1) (unpackEmb c e.2)) coord)) := by ring
      rw [this, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · simp [e, w, he1, he2]

private lemma count_incident_coords_le_6 (r : Fin 18) :
    (Finset.univ.filter (fun k : Fin 18 =>
      (G1664Edges ⟨r.val + 6, by omega⟩).1.val = k.val / 3 + 4 ∨
      (G1664Edges ⟨r.val + 6, by omega⟩).2.val = k.val / 3 + 4)).card ≤ 6 := by
  fin_cases r <;> decide

theorem DF_sub_row_bound {z c v : Vec18} {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M)
    (hzc : ∀ k : Fin 18, |z k - c k| ≤ δ) (hv : ∀ k : Fin 18, |v k| ≤ M) (r : Fin 18) :
    |∑ k : Fin 18, (DF z r k - DF c r k) * v k| ≤ 24 * δ * M := by
  let P : Fin 18 → Prop := fun k =>
    (G1664Edges ⟨r.val + 6, by omega⟩).1.val = k.val / 3 + 4 ∨
    (G1664Edges ⟨r.val + 6, by omega⟩).2.val = k.val / 3 + 4
  have h1 : |∑ k : Fin 18, (DF z r k - DF c r k) * v k| ≤
      ∑ k : Fin 18, |(DF z r k - DF c r k) * v k| := Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ k : Fin 18, |(DF z r k - DF c r k) * v k| ≤
      ∑ k : Fin 18, (if P k then 4 * δ * M else 0) := by
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul]
    have hdk : |DF z r k - DF c r k| ≤ if P k then 4 * δ else 0 := abs_DF_sub_le hδ hzc r k
    by_cases hp : P k
    · simp only [hp, ↓reduceIte] at hdk ⊢
      calc |DF z r k - DF c r k| * |v k| ≤ (4 * δ) * M :=
            mul_le_mul hdk (hv k) (abs_nonneg _) (by linarith)
        _ = 4 * δ * M := by ring
    · simp only [hp, ↓reduceIte] at hdk ⊢
      have h0 : |DF z r k - DF c r k| = 0 := le_antisymm hdk (abs_nonneg _)
      simp [h0]
  have h3 : (∑ k : Fin 18, if P k then 4 * δ * M else 0) =
      ((Finset.univ.filter P).card : ℝ) * (4 * δ * M) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter P).card : ℝ) ≤ 6 := by
    exact_mod_cast count_incident_coords_le_6 r
  have h4 : ((Finset.univ.filter P).card : ℝ) * (4 * δ * M) ≤ 6 * (4 * δ * M) :=
    mul_le_mul_of_nonneg_right hcard (by nlinarith)
  linarith

-- =========================================================================
-- Abstract real-space Krawczyk / Banach Contraction theorem (zero big constants!)
-- =========================================================================

theorem krawczyk_abstract (c : Vec18) (A : Fin 18 → Fin 18 → ℝ) (rad : ℝ) (hrad : 0 < rad)
    (hAF : ∀ i : Fin 18, |∑ j : Fin 18, A i j * F c j| ≤ rad / 2)
    (hK : ∀ i : Fin 18,
      (∑ k : Fin 18, |(if i = k then (1 : ℝ) else 0) - ∑ j : Fin 18, A i j * DF c j k|) +
      24 * (∑ j : Fin 18, |A i j|) * rad ≤ 1 / 2) :
    ∃ x : Vec18,
      x ∈ Metric.closedBall c rad ∧
      (∀ r : Fin 18, F x r = 0) ∧
      (∀ v : Vec18, (∀ r : Fin 18, (∑ k : Fin 18, DF x r k * v k) = 0) → v = 0) := by
  have hOpBound : ∀ (z v : Vec18) (M : ℝ), 0 ≤ M →
      z ∈ Metric.closedBall c rad → (∀ k : Fin 18, |v k| ≤ M) →
      ∀ i : Fin 18, |v i - ∑ j : Fin 18, A i j * (∑ k : Fin 18, DF z j k * v k)| ≤ (1 / 2) * M := by
    intro z v M hM hz hv i
    have hzc : ∀ k : Fin 18, |z k - c k| ≤ rad := by
      intro k
      exact le_trans (dist_le_pi_dist z c k) (Metric.mem_closedBall.mp hz)
    have hsplit : v i - ∑ j : Fin 18, A i j * (∑ k : Fin 18, DF z j k * v k) =
        (∑ k : Fin 18, ((if i = k then (1 : ℝ) else 0) - ∑ j : Fin 18, A i j * DF c j k) * v k) -
        (∑ j : Fin 18, A i j * (∑ k : Fin 18, (DF z j k - DF c j k) * v k)) := by
      have h1 : (∑ k : Fin 18, (if i = k then (1 : ℝ) else 0) * v k) = v i := by simp
      have h2 : ∑ k : Fin 18, (∑ j : Fin 18, A i j * DF c j k) * v k =
          ∑ j : Fin 18, A i j * (∑ k : Fin 18, DF c j k * v k) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      have h3 : ∑ k : Fin 18, ((if i = k then (1 : ℝ) else 0) - ∑ j : Fin 18, A i j * DF c j k) * v k =
          v i - ∑ j : Fin 18, A i j * (∑ k : Fin 18, DF c j k * v k) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2]
      have h4 : ∑ j : Fin 18, A i j * (∑ k : Fin 18, (DF z j k - DF c j k) * v k) =
          (∑ j : Fin 18, A i j * (∑ k : Fin 18, DF z j k * v k)) -
          (∑ j : Fin 18, A i j * (∑ k : Fin 18, DF c j k * v k)) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
      rw [h3, h4]; ring
    rw [hsplit]
    have hterm1 : |∑ k : Fin 18, ((if i = k then (1 : ℝ) else 0) - ∑ j : Fin 18, A i j * DF c j k) * v k| ≤
        (∑ k : Fin 18, |(if i = k then (1 : ℝ) else 0) - ∑ j : Fin 18, A i j * DF c j k|) * M := by
      calc |∑ k : Fin 18, ((if i = k then (1 : ℝ) else 0) - ∑ j : Fin 18, A i j * DF c j k) * v k|
          ≤ ∑ k : Fin 18, |((if i = k then (1 : ℝ) else 0) - ∑ j : Fin 18, A i j * DF c j k) * v k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin 18, |(if i = k then (1 : ℝ) else 0) - ∑ j : Fin 18, A i j * DF c j k| * M := by
            apply Finset.sum_le_sum; intro k _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hv k) (abs_nonneg _)
        _ = (∑ k : Fin 18, |(if i = k then (1 : ℝ) else 0) - ∑ j : Fin 18, A i j * DF c j k|) * M :=
            (Finset.sum_mul _ _ _).symm
    have hterm2 : |∑ j : Fin 18, A i j * (∑ k : Fin 18, (DF z j k - DF c j k) * v k)| ≤
        (24 * (∑ j : Fin 18, |A i j|) * rad) * M := by
      calc |∑ j : Fin 18, A i j * (∑ k : Fin 18, (DF z j k - DF c j k) * v k)|
          ≤ ∑ j : Fin 18, |A i j * (∑ k : Fin 18, (DF z j k - DF c j k) * v k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 18, |A i j| * (24 * rad * M) := by
            apply Finset.sum_le_sum; intro j _
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (DF_sub_row_bound (le_of_lt hrad) hM hzc hv j) (abs_nonneg _)
        _ = (24 * (∑ j : Fin 18, |A i j|) * rad) * M := by
            rw [← Finset.sum_mul]; ring
    have htri := abs_sub
      (∑ k : Fin 18, ((if i = k then (1 : ℝ) else 0) - ∑ j : Fin 18, A i j * DF c j k) * v k)
      (∑ j : Fin 18, A i j * (∑ k : Fin 18, (DF z j k - DF c j k) * v k))
    have hKi := hK i
    nlinarith
  let T : Vec18 → Vec18 := fun x i => x i - ∑ j : Fin 18, A i j * F x j
  let s : Set Vec18 := Metric.closedBall c rad
  have hLip : ∀ x ∈ s, ∀ y ∈ s, dist (T x) (T y) ≤ (1 / 2 : ℝ) * dist x y := by
    intro x hx y hy
    rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
    intro i
    let mid : Vec18 := fun k => (x k + y k) / 2
    have hmid : mid ∈ s := by
      rw [Metric.mem_closedBall, dist_pi_le_iff (le_of_lt hrad)]
      intro k
      have hxk : |x k - c k| ≤ rad := le_trans (dist_le_pi_dist x c k) (Metric.mem_closedBall.mp hx)
      have hyk : |y k - c k| ≤ rad := le_trans (dist_le_pi_dist y c k) (Metric.mem_closedBall.mp hy)
      have hsub : mid k - c k = ((x k - c k) + (y k - c k)) / 2 := by dsimp [mid]; ring
      rw [Real.dist_eq, hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := abs_add_le (x k - c k) (y k - c k)
      linarith
    have hTeq : T x i - T y i =
        (x i - y i) - ∑ j : Fin 18, A i j * (∑ k : Fin 18, DF mid j k * (x k - y k)) := by
      dsimp only [T]
      have hFsub : ∑ j : Fin 18, A i j * F x j - ∑ j : Fin 18, A i j * F y j =
          ∑ j : Fin 18, A i j * (F x j - F y j) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      have : x i - ∑ j : Fin 18, A i j * F x j - (y i - ∑ j : Fin 18, A i j * F y j) =
          (x i - y i) - (∑ j : Fin 18, A i j * F x j - ∑ j : Fin 18, A i j * F y j) := by ring
      rw [this, hFsub]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [F_sub_eq_DF_mid x y j]
    rw [Real.dist_eq, hTeq]
    exact hOpBound mid (fun k => x k - y k) (dist x y) dist_nonneg hmid
      (fun k => by simpa [Real.dist_eq] using dist_le_pi_dist x y k) i
  have hc_mem : c ∈ s := Metric.mem_closedBall_self (le_of_lt hrad)
  have hTc : dist (T c) c ≤ rad / 2 := by
    rw [dist_pi_le_iff (by linarith [hrad])]
    intro i
    rw [Real.dist_eq]
    have : T c i - c i = -(∑ j : Fin 18, A i j * F c j) := by dsimp [T]; ring
    rw [this, abs_neg]
    exact hAF i
  have hMaps : Set.MapsTo T s s := by
    intro x hx
    rw [Metric.mem_closedBall]
    calc dist (T x) c ≤ dist (T x) (T c) + dist (T c) c := dist_triangle _ _ _
      _ ≤ (1 / 2) * dist x c + rad / 2 := add_le_add (hLip x hx c hc_mem) hTc
      _ ≤ (1 / 2) * rad + rad / 2 := by linarith [Metric.mem_closedBall.mp hx]
      _ = rad := by ring
  let K : NNReal := ⟨1 / 2, by norm_num⟩
  have hContract : ContractingWith K (hMaps.restrict T s s) := by
    refine ⟨?_, ?_⟩
    · change (1 / 2 : ℝ) < 1; norm_num
    · rw [lipschitzWith_iff_dist_le_mul]
      intro ⟨x, hx⟩ ⟨y, hy⟩
      exact hLip x hx y hy
  have hComplete : IsComplete s := Metric.isClosed_closedBall.isComplete
  obtain ⟨x, hx_mem, hx_fix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' hComplete hMaps hContract hc_mem (edist_ne_top _ _)
  have hADF_inj : ∀ v : Vec18,
      (∀ i : Fin 18, (∑ j : Fin 18, A i j * (∑ k : Fin 18, DF x j k * v k)) = 0) → v = 0 := by
    intro v hv0
    by_contra hne
    have hex : ∃ k : Fin 18, v k ≠ 0 := by
      by_contra hall; push_neg at hall; exact hne (funext hall)
    obtain ⟨i0, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 18))
      (fun k => |v k|) Finset.univ_nonempty
    have hpos : 0 < |v i0| := by
      rcases hex with ⟨k, hk⟩
      exact lt_of_lt_of_le (abs_pos.mpr hk) (hmax k (Finset.mem_univ k))
    have hb := hOpBound x v |v i0| (abs_nonneg _) hx_mem (fun k => hmax k (Finset.mem_univ k)) i0
    rw [hv0 i0, sub_zero] at hb
    linarith
  have hDF_inj : ∀ v : Vec18, (∀ r : Fin 18, (∑ k : Fin 18, DF x r k * v k) = 0) → v = 0 := by
    intro v hv
    apply hADF_inj v
    intro i
    simp [hv]
  let LA : Vec18 →ₗ[ℝ] Vec18 :=
    { toFun := fun w i => ∑ j : Fin 18, A i j * w j
      map_add' := fun u w => by
        ext i; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring }
  let LDF : Vec18 →ₗ[ℝ] Vec18 :=
    { toFun := fun v r => ∑ k : Fin 18, DF x r k * v k
      map_add' := fun u w => by
        ext r; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun s w => by
        ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring }
  have hComp_inj : Function.Injective (LA.comp LDF) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact hADF_inj v (fun i => congrFun hv i)
  have hComp_surj : Function.Surjective (LA.comp LDF) :=
    LinearMap.injective_iff_surjective.mp hComp_inj
  have hLA_surj : Function.Surjective LA := fun y =>
    let ⟨v, hv⟩ := hComp_surj y
    ⟨LDF v, hv⟩
  have hLA_inj : Function.Injective LA :=
    LinearMap.injective_iff_surjective.mpr hLA_surj
  have hFx_zero : ∀ r : Fin 18, F x r = 0 := by
    have hLA_Fx : LA (F x) = 0 := by
      ext i
      have hxi := congrFun hx_fix i
      dsimp only [T, LA, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hxi ⊢
      linarith
    have hFx_eq : F x = 0 := hLA_inj (by rw [hLA_Fx, map_zero])
    intro r
    exact congrFun hFx_eq r
  exact ⟨x, hx_mem, hFx_zero, hDF_inj⟩

-- =========================================================================
-- Pure-kernel exact integer certificate evaluator & checker
-- =========================================================================

def listAt (xs : List Int) (i : Nat) : Int := xs.getD i 0

def dotInt : List Int → List Int → Int
  | a :: as, b :: bs =>
    let rest := dotInt as bs
    if b == 0 then rest else a * b + rest
  | _, _ => 0

def sumAbsInt : List Int → Int
  | [] => 0
  | a :: as => (Int.natAbs a : Int) + sumAbsInt as

/-- Point coordinates scaled by `2^48` from `cInt : List Int` (length 18). -/
def ptScaled (cInt : List Int) (v : Nat) : Int × Int × Int :=
  if v < 4 then
    let b := baseInt v
    (b.1 * SC, b.2.1 * SC, b.2.2 * SC)
  else
    let k := 3 * (v - 4)
    (listAt cInt k, listAt cInt (k + 1), listAt cInt (k + 2))

/-- Exact integer residual `F(c) * 2^96` for free edge `r`. -/
def evalFScRow (cInt : List Int) (r : Fin 18) : Int :=
  let (u, v, l2) := freeEdgeData r
  let pu := ptScaled cInt u
  let pv := ptScaled cInt v
  let dx := pu.1 - pv.1
  let dy := pu.2.1 - pv.2.1
  let dz := pu.2.2 - pv.2.2
  dx * dx + dy * dy + dz * dz - l2 * SC2

/-- Exact integer Jacobian entry `DF(c)_{r, k} * 2^48`. -/
def evalJScEntry (cInt : List Int) (r k : Fin 18) : Int :=
  let (u, v, _) := freeEdgeData r
  let w := k.val / 3 + 4
  let coord := k.val % 3
  if u = w then
    2 * (match coord with
      | 0 => (ptScaled cInt u).1 - (ptScaled cInt v).1
      | 1 => (ptScaled cInt u).2.1 - (ptScaled cInt v).2.1
      | _ => (ptScaled cInt u).2.2 - (ptScaled cInt v).2.2)
  else if v = w then
    -2 * (match coord with
      | 0 => (ptScaled cInt u).1 - (ptScaled cInt v).1
      | 1 => (ptScaled cInt u).2.1 - (ptScaled cInt v).2.1
      | _ => (ptScaled cInt u).2.2 - (ptScaled cInt v).2.2)
  else 0

def fin18List : List (Fin 18) := List.finRange 18

def evalFScList (cInt : List Int) : List Int :=
  fin18List.map (evalFScRow cInt)

def evalJScCols (cInt : List Int) : List (List Int) :=
  fin18List.map (fun k => fin18List.map (fun r => evalJScEntry cInt r k))

def errRowSumGo (i : Nat) (aRow : List Int) : Nat → List (List Int) → Int
  | _, [] => 0
  | k, col :: rest =>
    let prod := dotInt aRow col
    let diff := if k == i then DIAG_SC - prod else -prod
    (Int.natAbs diff : Int) + errRowSumGo i aRow (k + 1) rest

/-- Row-wise `∑_k |(I*2^(BA+BC) - A*J_sc)_{i,k}|`. -/
def errRowSum (i : Nat) (aRow : List Int) (jCols : List (List Int)) : Int :=
  errRowSumGo i aRow 0 jCols

/-- Check a single row `i` of `A` against the Krawczyk self-map and contraction bounds. -/
def checkRow (i : Nat) (aRow : List Int) (fSc : List Int) (jCols : List (List Int)) : Bool :=
  aRow.length == 18 &&
  ((Int.natAbs (dotInt aRow fSc) : Int) ≤ AF_RHS) &&
  (errRowSum i aRow jCols * SR + 24 * sumAbsInt aRow * SC ≤ K_RHS)

def checkRowsAux (fSc : List Int) (jCols : List (List Int)) : Nat → List (List Int) → Bool
  | _, [] => true
  | i, row :: rest => checkRow i row fSc jCols && checkRowsAux fSc jCols (i + 1) rest

/-- Pure-kernel Krawczyk certificate checker for one embedding `(cInt, aRows)`. -/
def checkCert (cInt : List Int) (aRows : List (List Int)) : Bool :=
  if cInt.length == 18 && aRows.length == 18 then
    checkRowsAux (evalFScList cInt) (evalJScCols cInt) 0 aRows
  else
    false

/-- Midpoint `c : Vec18` represented by `cInt / 2^48`. -/
noncomputable def certMid (cInt : List Int) : Vec18 :=
  fun i => (listAt cInt i.val : ℝ) / (SC : ℝ)

/-- Matrix `A : Fin 18 → Fin 18 → ℝ` represented by `aRows / 2^24`. -/
noncomputable def certA (aRows : List (List Int)) (i j : Fin 18) : ℝ :=
  (listAt (aRows.getD i.val []) j.val : ℝ) / (SA : ℝ)

-- =========================================================================
-- Bridges between pure-kernel Int computations and exact ℝ sums
-- =========================================================================

private lemma listAt_cons_zero (a : Int) (as : List Int) : listAt (a :: as) 0 = a := rfl
private lemma listAt_cons_succ (a : Int) (as : List Int) (n : Nat) :
    listAt (a :: as) (n + 1) = listAt as n := rfl

private lemma dotInt_cast_eq : ∀ (xs ys : List Int), xs.length = ys.length →
    (dotInt xs ys : ℝ) = ∑ k : Fin xs.length, (listAt xs k.val : ℝ) * (listAt ys k.val : ℝ)
  | [], [], _ => by simp [dotInt]
  | a :: as, b :: bs, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ih := dotInt_cast_eq as bs hlen
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, listAt_cons_zero, listAt_cons_succ, dotInt]
    split_ifs with hb
    · have hb0 : b = 0 := beq_iff_eq.mp hb
      simp only [hb0, Int.cast_zero, mul_zero, zero_add]
      exact ih
    · push_cast
      rw [ih]

private lemma sumAbsInt_cast_eq : ∀ (xs : List Int),
    (sumAbsInt xs : ℝ) = ∑ k : Fin xs.length, |(listAt xs k.val : ℝ)|
  | [] => by simp [sumAbsInt]
  | a :: as => by
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, sumAbsInt, listAt_cons_zero, listAt_cons_succ]
    push_cast
    rw [sumAbsInt_cast_eq as]

private lemma dotInt_fin18 (xs ys : List Int) (hx : xs.length = 18) (hy : ys.length = 18) :
    (dotInt xs ys : ℝ) = ∑ k : Fin 18, (listAt xs k.val : ℝ) * (listAt ys k.val : ℝ) := by
  rw [dotInt_cast_eq xs ys (hx.trans hy.symm)]
  refine Finset.sum_equiv (finCongr hx) (fun _ => by simp) ?_
  intro k _
  rfl

private lemma sumAbsInt_fin18 (xs : List Int) (hx : xs.length = 18) :
    (sumAbsInt xs : ℝ) = ∑ k : Fin 18, |(listAt xs k.val : ℝ)| := by
  rw [sumAbsInt_cast_eq xs]
  refine Finset.sum_equiv (finCongr hx) (fun _ => by simp) ?_
  intro k _
  rfl

private lemma ptScaled_eq (cInt : List Int) (v : Fin 10) :
    ((ptScaled cInt v.val).1 : ℝ) = (unpackEmb (certMid cInt) v).1 * (SC : ℝ) ∧
    ((ptScaled cInt v.val).2.1 : ℝ) = (unpackEmb (certMid cInt) v).2.1 * (SC : ℝ) ∧
    ((ptScaled cInt v.val).2.2 : ℝ) = (unpackEmb (certMid cInt) v).2.2 * (SC : ℝ) := by
  have hSC : (SC : ℝ) ≠ 0 := ne_of_gt sc_pos
  unfold ptScaled unpackEmb certMid
  split_ifs with hv
  · fin_cases v
    · simp [baseInt, baseP0]
    · simp [baseInt, baseP1]
    · simp [baseInt, baseP2]
    · simp [baseInt, baseP3]
    all_goals (dsimp at hv; omega)
  · refine ⟨?_, ?_, ?_⟩ <;> field_simp [hSC]

private lemma evalFScRow_eq (cInt : List Int) (r : Fin 18) :
    (evalFScRow cInt r : ℝ) = F (certMid cInt) r * (SC : ℝ) ^ 2 := by
  unfold evalFScRow freeEdgeData F distSq vdot vsub
  set e := G1664Edges ⟨r.val + 6, by omega⟩
  have hu := ptScaled_eq cInt e.1
  have hv := ptScaled_eq cInt e.2
  have hSC2 : (SC2 : ℝ) = (SC : ℝ) ^ 2 := by unfold SC2 SC BC; norm_num
  dsimp only
  push_cast
  rw [hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2, hSC2]
  ring

private lemma evalJScEntry_eq (cInt : List Int) (r k : Fin 18) :
    (evalJScEntry cInt r k : ℝ) = DF (certMid cInt) r k * (SC : ℝ) := by
  unfold evalJScEntry freeEdgeData DF
  have hu := ptScaled_eq cInt (G1664Edges ⟨r.val + 6, by omega⟩).1
  have hv := ptScaled_eq cInt (G1664Edges ⟨r.val + 6, by omega⟩).2
  dsimp only
  by_cases h1 : (G1664Edges ⟨r.val + 6, by omega⟩).1.val = k.val / 3 + 4
  · rw [if_pos h1, if_pos h1]
    cases hmod : k.val % 3 with
    | zero => simp only [r3Coord, vsub]; push_cast; rw [hu.1, hv.1]; ring
    | succ n =>
      cases n with
      | zero => simp only [r3Coord, vsub]; push_cast; rw [hu.2.1, hv.2.1]; ring
      | succ _ => simp only [r3Coord, vsub]; push_cast; rw [hu.2.2, hv.2.2]; ring
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : (G1664Edges ⟨r.val + 6, by omega⟩).2.val = k.val / 3 + 4
    · rw [if_pos h2, if_pos h2]
      cases hmod : k.val % 3 with
      | zero => simp only [r3Coord, vsub]; push_cast; rw [hu.1, hv.1]; ring
      | succ n =>
        cases n with
        | zero => simp only [r3Coord, vsub]; push_cast; rw [hu.2.1, hv.2.1]; ring
        | succ _ => simp only [r3Coord, vsub]; push_cast; rw [hu.2.2, hv.2.2]; ring
    · rw [if_neg h2, if_neg h2]; simp

private lemma listAt_evalFScList (cInt : List Int) (j : Fin 18) :
    listAt (evalFScList cInt) j.val = evalFScRow cInt j := by
  unfold listAt evalFScList fin18List
  simp [List.getD]

private lemma listAt_evalJScCol (cInt : List Int) (k j : Fin 18) :
    listAt (fin18List.map (fun r => evalJScEntry cInt r k)) j.val = evalJScEntry cInt j k := by
  unfold listAt fin18List
  simp [List.getD]

private lemma errRowSumGo_eq (cInt : List Int) (i : Fin 18) (aRow : List Int)
    (ha : aRow.length = 18) (ks : List (Fin 18)) (k0 : Nat)
    (hks : ∀ (t : Nat) (ht : t < ks.length), (ks[t]'ht).val = k0 + t) :
    (errRowSumGo i.val aRow k0 (ks.map (fun k => fin18List.map (fun r => evalJScEntry cInt r k))) : ℝ) =
      ∑ t : Fin ks.length,
        |(if k0 + t.val = i.val then (DIAG_SC : ℝ) else 0) -
          ∑ j : Fin 18, (listAt aRow j.val : ℝ) * (evalJScEntry cInt j (ks[t.val]'t.isLt) : ℝ)| := by
  induction ks generalizing k0 with
  | nil => simp [errRowSumGo]
  | cons k rest ih =>
    simp only [List.map_cons, errRowSumGo, List.length_cons]
    rw [Fin.sum_univ_succ]
    push_cast
    have hrest : ∀ (t : Nat) (ht : t < rest.length), (rest[t]'ht).val = (k0 + 1) + t := by
      intro t ht
      have h := hks (t + 1) (Nat.succ_lt_succ ht)
      simp only [List.getElem_cons_succ] at h
      omega
    rw [ih (k0 + 1) hrest]
    have hdot : (dotInt aRow (fin18List.map (fun r => evalJScEntry cInt r k)) : ℝ) =
        ∑ j : Fin 18, (listAt aRow j.val : ℝ) * (evalJScEntry cInt j k : ℝ) := by
      rw [dotInt_fin18 _ _ ha (by simp [fin18List])]
      apply Finset.sum_congr rfl; intro j _
      rw [listAt_evalJScCol]
    congr 1
    · by_cases hki : k0 = i.val
      · simp only [hki, beq_self_eq_true, ↓reduceIte, Fin.val_zero, add_zero, List.getElem_cons_zero]
        push_cast; rw [hdot]
      · have hkb : (k0 == i.val) = false := beq_false_of_ne hki
        simp only [hki, hkb, ↓reduceIte, Bool.false_eq_true, Fin.val_zero, add_zero, zero_sub,
          List.getElem_cons_zero]
        push_cast; rw [hdot]
    · apply Finset.sum_congr rfl; intro t _
      have hadd : k0 + (t.val + 1) = k0 + 1 + t.val := by omega
      simp only [Fin.val_succ, hadd, List.getElem_cons_succ]

private lemma errRowSum_eq (cInt : List Int) (i : Fin 18) (aRow : List Int) (ha : aRow.length = 18) :
    (errRowSum i.val aRow (evalJScCols cInt) : ℝ) =
      (SA : ℝ) * (SC : ℝ) *
        ∑ k : Fin 18, |(if i = k then (1 : ℝ) else 0) -
          ∑ j : Fin 18, ((listAt aRow j.val : ℝ) / (SA : ℝ)) * DF (certMid cInt) j k| := by
  unfold errRowSum evalJScCols
  have hgo := errRowSumGo_eq cInt i aRow ha fin18List 0 (fun t ht => by simp [fin18List])
  rw [hgo]
  have hSASC : (DIAG_SC : ℝ) = (SA : ℝ) * (SC : ℝ) := by unfold DIAG_SC SA SC BA BC; norm_num
  have hpos : (0 : ℝ) < (SA : ℝ) * (SC : ℝ) := mul_pos sa_pos sc_pos
  rw [Finset.mul_sum]
  have hlen : fin18List.length = 18 := by simp [fin18List]
  refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) ?_
  intro t _
  have hkt : (fin18List[t.val]'t.isLt) = finCongr hlen t := by
    apply Fin.ext
    simp [fin18List]
    rfl
  rw [hkt]
  set k := finCongr hlen t
  have hcond : (0 + t.val = i.val) ↔ (i = k) := by
    constructor
    · intro h; apply Fin.ext; dsimp [k]; omega
    · intro h; have hv := congrArg Fin.val h; dsimp [k] at hv; omega
  have hinner : ∑ j : Fin 18, (listAt aRow j.val : ℝ) * (evalJScEntry cInt j k : ℝ) =
      (SA : ℝ) * (SC : ℝ) * ∑ j : Fin 18, ((listAt aRow j.val : ℝ) / (SA : ℝ)) * DF (certMid cInt) j k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [evalJScEntry_eq]
    have hSA : (SA : ℝ) ≠ 0 := ne_of_gt sa_pos
    field_simp [hSA]
  rw [hinner]
  have hmul : (SA : ℝ) * (SC : ℝ) * |(if i = k then (1 : ℝ) else 0) -
      ∑ j : Fin 18, ((listAt aRow j.val : ℝ) / (SA : ℝ)) * DF (certMid cInt) j k| =
      |((SA : ℝ) * (SC : ℝ)) * ((if i = k then (1 : ℝ) else 0) -
        ∑ j : Fin 18, ((listAt aRow j.val : ℝ) / (SA : ℝ)) * DF (certMid cInt) j k)| := by
    rw [abs_mul, abs_of_pos hpos]
  rw [hmul]
  congr 1
  by_cases hik : i = k
  · have h0t : 0 + t.val = i.val := hcond.mpr hik
    simp only [hik, h0t, ↓reduceIte, hSASC]; ring
  · have h0t : ¬ (0 + t.val = i.val) := fun h => hik (hcond.mp h)
    simp only [hik, h0t, ↓reduceIte]; ring

private lemma checkRowsAux_implies (fSc : List Int) (jCols : List (List Int)) :
    ∀ (base : Nat) (rows : List (List Int)),
      checkRowsAux fSc jCols base rows = true →
      ∀ (t : Nat) (ht : t < rows.length), checkRow (base + t) (rows[t]'ht) fSc jCols = true
  | _, [], _, _, ht => by simp at ht
  | base, row :: rest, h, t, ht => by
    simp only [checkRowsAux, Bool.and_eq_true] at h
    cases t with
    | zero => simpa using h.1
    | succ t' =>
      have ih := checkRowsAux_implies fSc jCols (base + 1) rest h.2 t' (Nat.lt_of_succ_lt_succ ht)
      have hadd : base + 1 + t' = base + (t' + 1) := by omega
      simpa [hadd] using ih

-- =========================================================================
-- Main Pure-Kernel Soundness Theorem
-- =========================================================================

/-- If `checkCert cInt aRows = true`, then inside `Metric.closedBall (certMid cInt) R_RAD`
there exists an exact solution `x*` of `F x* = 0` whose reduced `18 × 18` Jacobian `DF x*`
is injective (hence bijective on `ℝ¹⁸`). -/
theorem checkCert_sound (cInt : List Int) (aRows : List (List Int))
    (hcert : checkCert cInt aRows = true) :
    ∃ x : Vec18,
      x ∈ Metric.closedBall (certMid cInt) R_RAD ∧
      (∀ r : Fin 18, F x r = 0) ∧
      (∀ v : Vec18, (∀ r : Fin 18, (∑ k : Fin 18, DF x r k * v k) = 0) → v = 0) := by
  unfold checkCert at hcert
  split_ifs at hcert with hlen
  · simp only [Bool.and_eq_true, beq_iff_eq] at hlen
    rcases hlen with ⟨_, haLen⟩
    have hrow_ok : ∀ i : Fin 18,
        checkRow i.val (aRows.getD i.val []) (evalFScList cInt) (evalJScCols cInt) = true := by
      intro i
      have hi : i.val < aRows.length := by omega
      have hget : aRows.getD i.val [] = aRows[i.val]'hi := by simp [List.getD, hi]
      rw [hget]
      simpa using checkRowsAux_implies (evalFScList cInt) (evalJScCols cInt) 0 aRows hcert i.val hi
    have hSA : (0 : ℝ) < (SA : ℝ) := sa_pos
    have hSC : (0 : ℝ) < (SC : ℝ) := sc_pos
    have hSR : (0 : ℝ) < (SR : ℝ) := sr_pos
    have hAF_bound : ∀ i : Fin 18, |∑ j : Fin 18, certA aRows i j * F (certMid cInt) j| ≤ R_RAD / 2 := by
      intro i
      have hr := hrow_ok i
      unfold checkRow at hr
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
      rcases hr with ⟨⟨hrowLen, hAF_int⟩, _⟩
      have hdot : (dotInt (aRows.getD i.val []) (evalFScList cInt) : ℝ) =
          (SA : ℝ) * (SC : ℝ) ^ 2 * ∑ j : Fin 18, certA aRows i j * F (certMid cInt) j := by
        rw [dotInt_fin18 _ _ hrowLen (by simp [evalFScList, fin18List]), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [listAt_evalFScList, evalFScRow_eq]
        unfold certA
        have hSAn : (SA : ℝ) ≠ 0 := ne_of_gt hSA
        field_simp [hSAn]
      have hAF_R : |(dotInt (aRows.getD i.val []) (evalFScList cInt) : ℝ)| ≤ (AF_RHS : ℝ) := by
        have hcast : ((Int.natAbs (dotInt (aRows.getD i.val []) (evalFScList cInt)) : Int) : ℝ) ≤ (AF_RHS : ℝ) := by
          exact_mod_cast hAF_int
        rwa [int_natAbs_cast] at hcast
      rw [hdot, abs_mul, abs_of_pos (mul_pos hSA (pow_pos hSC 2))] at hAF_R
      have hRHS_eq : (AF_RHS : ℝ) = (SA : ℝ) * (SC : ℝ) ^ 2 * (R_RAD / 2) := by
        unfold AF_RHS SA SC R_RAD SR BA BC BR; norm_num
      rw [hRHS_eq] at hAF_R
      exact le_of_mul_le_mul_left hAF_R (mul_pos hSA (pow_pos hSC 2))
    have hK_bound : ∀ i : Fin 18,
        (∑ k : Fin 18, |(if i = k then (1 : ℝ) else 0) - ∑ j : Fin 18, certA aRows i j * DF (certMid cInt) j k|) +
        24 * (∑ j : Fin 18, |certA aRows i j|) * R_RAD ≤ 1 / 2 := by
      intro i
      have hr := hrow_ok i
      unfold checkRow at hr
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
      rcases hr with ⟨⟨hrowLen, _⟩, hK_int⟩
      have hK_R : (errRowSum i.val (aRows.getD i.val []) (evalJScCols cInt) : ℝ) * (SR : ℝ) +
          24 * (sumAbsInt (aRows.getD i.val []) : ℝ) * (SC : ℝ) ≤ (K_RHS : ℝ) := by
        exact_mod_cast hK_int
      rw [errRowSum_eq cInt i (aRows.getD i.val []) hrowLen, sumAbsInt_fin18 _ hrowLen] at hK_R
      have hA_sum : ∑ j : Fin 18, |(listAt (aRows.getD i.val []) j.val : ℝ)| =
          (SA : ℝ) * ∑ j : Fin 18, |certA aRows i j| := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        unfold certA
        rw [abs_div, abs_of_pos hSA]
        have hSAn : (SA : ℝ) ≠ 0 := ne_of_gt hSA
        field_simp [hSAn]
      rw [hA_sum] at hK_R
      have hScale : (SA : ℝ) * (SC : ℝ) * (SR : ℝ) > 0 := mul_pos (mul_pos hSA hSC) hSR
      have hKR : (K_RHS : ℝ) = (SA : ℝ) * (SC : ℝ) * (SR : ℝ) * (1 / 2) := by
        unfold K_RHS SA SC SR BA BC BR; norm_num
      have hLHS : (SA : ℝ) * (SC : ℝ) * (∑ k : Fin 18, |(if i = k then (1 : ℝ) else 0) -
          ∑ j : Fin 18, certA aRows i j * DF (certMid cInt) j k|) * (SR : ℝ) +
          24 * ((SA : ℝ) * ∑ j : Fin 18, |certA aRows i j|) * (SC : ℝ) =
          (SA : ℝ) * (SC : ℝ) * (SR : ℝ) *
            ((∑ k : Fin 18, |(if i = k then (1 : ℝ) else 0) - ∑ j : Fin 18, certA aRows i j * DF (certMid cInt) j k|) +
             24 * (∑ j : Fin 18, |certA aRows i j|) * R_RAD) := by
        unfold R_RAD
        have hSRn : (SR : ℝ) ≠ 0 := ne_of_gt hSR
        field_simp [hSRn]
      have hAeq : (∑ k : Fin 18, |(if i = k then (1 : ℝ) else 0) -
          ∑ j : Fin 18, ((listAt (aRows.getD i.val []) j.val : ℝ) / (SA : ℝ)) * DF (certMid cInt) j k|) =
          ∑ k : Fin 18, |(if i = k then (1 : ℝ) else 0) - ∑ j : Fin 18, certA aRows i j * DF (certMid cInt) j k| := rfl
      rw [hAeq, hLHS, hKR] at hK_R
      exact le_of_mul_le_mul_left hK_R hScale
    exact krawczyk_abstract (certMid cInt) (certA aRows) R_RAD r_rad_pos hAF_bound hK_bound

-- =========================================================================
-- Pairwise separation checker between two dyadic centers c1, c2
-- =========================================================================

/-- Strict separation threshold: `2 * r * 2^BC = 2^(BC - BR + 1) = 2^21`. -/
def TWO_R_SC : Int := 2 ^ (BC - BR + 1)

def sepIntList : List Int → List Int → Bool
  | a :: as, b :: bs =>
    ((Int.natAbs (a - b) : Int) > TWO_R_SC) || sepIntList as bs
  | _, _ => false

private lemma sepIntList_implies : ∀ (xs ys : List Int),
    sepIntList xs ys = true →
    ∃ k : Nat, k < xs.length ∧ k < ys.length ∧ (Int.natAbs (listAt xs k - listAt ys k) : Int) > TWO_R_SC
  | [], _, h => by simp [sepIntList] at h
  | _, [], h => by simp [sepIntList] at h
  | a :: as, b :: bs, h => by
    simp only [sepIntList, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h0 | hrest
    · exact ⟨0, by simp, by simp, by simpa [listAt] using h0⟩
    · rcases sepIntList_implies as bs hrest with ⟨k, hk1, hk2, hgt⟩
      exact ⟨k + 1, Nat.succ_lt_succ hk1, Nat.succ_lt_succ hk2, by simpa [listAt] using hgt⟩

/-- If `sepIntList c1 c2 = true` and `c1.length = 18`, then any two points in the respective
closed balls `Metric.closedBall (certMid c1) R_RAD` and `Metric.closedBall (certMid c2) R_RAD`
have distinct unpacked embeddings. -/
theorem sepIntList_sound {c1 c2 : List Int} {x1 x2 : Vec18}
    (h1len : c1.length = 18)
    (hsep : sepIntList c1 c2 = true)
    (hx1 : x1 ∈ Metric.closedBall (certMid c1) R_RAD)
    (hx2 : x2 ∈ Metric.closedBall (certMid c2) R_RAD) :
    unpackEmb x1 ≠ unpackEmb x2 := by
  rcases sepIntList_implies c1 c2 hsep with ⟨k, hk1, _, hgt⟩
  have hk18 : k < 18 := by omega
  let kf : Fin 18 := ⟨k, hk18⟩
  have hgtR : (TWO_R_SC : ℝ) < |(listAt c1 k : ℝ) - (listAt c2 k : ℝ)| := by
    have hcast : (TWO_R_SC : ℝ) < ((Int.natAbs (listAt c1 k - listAt c2 k) : Int) : ℝ) := by
      exact_mod_cast hgt
    rw [int_natAbs_cast] at hcast
    simpa using hcast
  have hmid : 2 * R_RAD < |certMid c1 kf - certMid c2 kf| := by
    unfold certMid
    have hSC : (0 : ℝ) < (SC : ℝ) := sc_pos
    rw [← sub_div, abs_div, abs_of_pos hSC]
    have h2r : 2 * R_RAD = (TWO_R_SC : ℝ) / (SC : ℝ) := by
      unfold R_RAD TWO_R_SC SR SC BC BR; norm_num
    rw [h2r]
    exact div_lt_div_of_pos_right hgtR hSC
  have hd1 : |x1 kf - certMid c1 kf| ≤ R_RAD :=
    le_trans (dist_le_pi_dist x1 (certMid c1) kf) (Metric.mem_closedBall.mp hx1)
  have hd2 : |x2 kf - certMid c2 kf| ≤ R_RAD :=
    le_trans (dist_le_pi_dist x2 (certMid c2) kf) (Metric.mem_closedBall.mp hx2)
  have hxne : x1 kf ≠ x2 kf := by
    intro heq
    have htri : |certMid c1 kf - certMid c2 kf| ≤ |certMid c1 kf - x1 kf| + |x2 kf - certMid c2 kf| := by
      rw [← heq]
      have : certMid c1 kf - certMid c2 kf = (certMid c1 kf - x1 kf) + (x1 kf - certMid c2 kf) := by ring
      rw [this]
      exact abs_add_le _ _
    rw [abs_sub_comm (certMid c1 kf) (x1 kf)] at htri
    linarith
  intro hemb
  let v : Fin 10 := ⟨k / 3 + 4, by omega⟩
  have hvEq := congrFun hemb v
  unfold unpackEmb at hvEq
  have hnot : ¬ v.val < 4 := by dsimp [v]; omega
  simp only [hnot, ↓reduceDIte, Prod.mk.injEq] at hvEq
  rcases hvEq with ⟨hx0, hx1', hx2'⟩
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · have hkf : (⟨3 * (v.val - 4), by omega⟩ : Fin 18) = kf := by ext; dsimp [v, kf]; omega
    rw [hkf] at hx0; exact hxne hx0
  · have hkf : (⟨3 * (v.val - 4) + 1, by omega⟩ : Fin 18) = kf := by ext; dsimp [v, kf]; omega
    rw [hkf] at hx1'; exact hxne hx1'
  · have hkf : (⟨3 * (v.val - 4) + 2, by omega⟩ : Fin 18) = kf := by ext; dsimp [v, kf]; omega
    rw [hkf] at hx2'; exact hxne hx2'

end SpatialG1664V2
