import SpatialG1664V2.Krawczyk

/-!
# Exact Infinitesimal Rigidity, Edge Independence (Minimality), and Fan-Gluing Preservation

Defines infinitesimal flexes, trivial rigid motions (`ω × p + c`), infinitesimal rigidity, and
surjectivity of the rigidity map (edge independence / minimality) for arbitrary spatial
bar-and-joint frameworks in `ℝ³`.

Proves:
1. `base_k4_trivial_flex` & `base_k4_surjective`: our exact integer $K_4$ base tetrahedron
   `(baseP0, baseP1, baseP2, baseP3)` (`Q = 2000`) is minimally infinitesimally rigid.
2. `minimallyRigid_of_DF_injective`: for any `x : Vec18` with injective reduced `18 × 18`
   Jacobian `DF x`, the embedding `unpackEmb x` is BOTH infinitesimally rigid AND has surjective
   rigidity map (and the same holds for its $z$-reflection `reflectZ (unpackEmb x)`).
-/

namespace SpatialG1664V2

-- =========================================================================
-- General spatial infinitesimal rigidity definitions
-- =========================================================================

/-- Edge-length first-order constraint `(p u - p w) · (v u - v w)`. -/
def edgeVel {V : Type*} (p v : V → R3) (e : V × V) : ℝ :=
  vdot (vsub (p e.1) (p e.2)) (vsub (v e.1) (v e.2))

/-- `v` is an infinitesimal flex of the framework `(V, edges, p)` in `ℝ³`. -/
def IsInfinitesimalFlex {V E : Type*} (edges : E → V × V) (p v : V → R3) : Prop :=
  ∀ e : E, edgeVel p v (edges e) = 0

/-- `v` is a trivial infinitesimal rigid motion `v(u) = ω × p(u) + c` in `se(3)`. -/
def IsTrivialFlex {V : Type*} (p v : V → R3) : Prop :=
  ∃ ω c : R3, ∀ u : V, v u = vadd (vcross ω (p u)) c

/-- A spatial framework is infinitesimally rigid iff every infinitesimal flex is trivial. -/
def IsInfinitesimallyRigid {V E : Type*} (edges : E → V × V) (p : V → R3) : Prop :=
  ∀ v : V → R3, IsInfinitesimalFlex edges p v → IsTrivialFlex p v

/-- The rigidity map `v ↦ (e ↦ edgeVel p v (edges e))` is surjective (edges are independent). -/
def RigidityMapSurjective {V E : Type*} (edges : E → V × V) (p : V → R3) : Prop :=
  ∀ δ : E → ℝ, ∃ v : V → R3, ∀ e : E, edgeVel p v (edges e) = δ e

/-- Every trivial infinitesimal rigid motion has zero edge velocities on every pair. -/
lemma edgeVel_trivial {V : Type*} (p : V → R3) (ω c : R3) (u w : V) :
    edgeVel p (fun x => vadd (vcross ω (p x)) c) (u, w) = 0 := by
  unfold edgeVel vdot vsub vadd vcross
  ring

/-- Surjectivity of the rigidity map implies removing any edge creates a non-trivial flex. -/
theorem nonTrivialFlex_without_edge {V E : Type*} [DecidableEq E]
    (edges : E → V × V) (p : V → R3)
    (hsurj : RigidityMapSurjective edges p) (e0 : E) :
    ∃ v : V → R3, (∀ e : E, e ≠ e0 → edgeVel p v (edges e) = 0) ∧ ¬ IsTrivialFlex p v := by
  obtain ⟨v, hv⟩ := hsurj (fun e => if e = e0 then 1 else 0)
  refine ⟨v, ?_, ?_⟩
  · intro e hne
    simpa [hne] using hv e
  · rintro ⟨ω, c, htriv⟩
    have hv_eq : v = fun x => vadd (vcross ω (p x)) c := funext htriv
    have h1 : edgeVel p v (edges e0) = 1 := by simpa using hv e0
    have h0 : edgeVel p v (edges e0) = 0 := by
      rw [hv_eq]
      exact edgeVel_trivial p ω c (edges e0).1 (edges e0).2
    linarith

/-- Reflection across `z = 0` preserves infinitesimal rigidity. -/
theorem reflectZ_infinitesimallyRigid {V E : Type*} (edges : E → V × V) {p : V → R3}
    (hrig : IsInfinitesimallyRigid edges p) :
    IsInfinitesimallyRigid edges (reflectZ p) := by
  intro v hv
  let v' : V → R3 := fun u => ((v u).1, (v u).2.1, -(v u).2.2)
  have hv' : IsInfinitesimalFlex edges p v' := by
    intro e
    have h := hv e
    unfold edgeVel reflectZ vdot vsub at h
    unfold edgeVel v' vdot vsub
    linarith
  obtain ⟨ω, c, htriv⟩ := hrig v' hv'
  refine ⟨(-ω.1, -ω.2.1, ω.2.2), (c.1, c.2.1, -c.2.2), fun u => ?_⟩
  have hu := htriv u
  simp only [v', vadd, vcross, Prod.mk.injEq] at hu
  simp only [reflectZ, vadd, vcross]
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

/-- Reflection across `z = 0` preserves surjectivity of the rigidity map. -/
theorem reflectZ_rigidityMapSurjective {V E : Type*} (edges : E → V × V) {p : V → R3}
    (hsurj : RigidityMapSurjective edges p) :
    RigidityMapSurjective edges (reflectZ p) := by
  intro δ
  obtain ⟨v', hv'⟩ := hsurj δ
  refine ⟨fun u => ((v' u).1, (v' u).2.1, -(v' u).2.2), fun e => ?_⟩
  have h := hv' e
  unfold edgeVel vdot vsub at h
  unfold edgeVel reflectZ vdot vsub
  linarith

-- =========================================================================
-- Exact K4 base tetrahedron (baseP0, baseP1, baseP2, baseP3) rigidity & surjectivity
-- =========================================================================

/-- Any infinitesimal flex on our integer $K_4$ base tetrahedron extends uniquely to a
trivial infinitesimal rigid motion `(ω, c) ∈ se(3)`. -/
lemma base_k4_trivial_flex (v0 v1 v2 v3 : R3)
    (h01 : vdot (vsub baseP0 baseP1) (vsub v0 v1) = 0)
    (h02 : vdot (vsub baseP0 baseP2) (vsub v0 v2) = 0)
    (h12 : vdot (vsub baseP1 baseP2) (vsub v1 v2) = 0)
    (h03 : vdot (vsub baseP0 baseP3) (vsub v0 v3) = 0)
    (h13 : vdot (vsub baseP1 baseP3) (vsub v1 v3) = 0)
    (h23 : vdot (vsub baseP2 baseP3) (vsub v2 v3) = 0) :
    ∃ ω c : R3,
      v0 = vadd (vcross ω baseP0) c ∧
      v1 = vadd (vcross ω baseP1) c ∧
      v2 = vadd (vcross ω baseP2) c ∧
      v3 = vadd (vcross ω baseP3) c := by
  simp only [vdot, vsub, baseP0, baseP1, baseP2, baseP3] at h01 h02 h12 h03 h13 h23
  let ωz : ℝ := (v1.2.1 - v0.2.1) / 407
  let ωy : ℝ := -(v1.2.2 - v0.2.2) / 407
  let ωx : ℝ := (v2.2.2 - v0.2.2 + 244 * ωy) / 2000
  refine ⟨(ωx, ωy, ωz), v0, ?_, ?_, ?_, ?_⟩
  · simp only [vadd, vcross, baseP0, mul_zero, sub_self, zero_add]
  · simp only [vadd, vcross, baseP1]
    dsimp only [ωx, ωy, ωz]
    exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
  · simp only [vadd, vcross, baseP2]
    dsimp only [ωx, ωy, ωz]
    exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
  · simp only [vadd, vcross, baseP3]
    dsimp only [ωx, ωy, ωz]
    exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

/-- The 6 base-tetrahedron edge constraints are linearly independent (surjective onto `ℝ⁶`). -/
lemma base_k4_surjective (d0 d1 d2 d3 d4 d5 : ℝ) :
    ∃ v0 v1 v2 v3 : R3,
      vdot (vsub baseP0 baseP1) (vsub v0 v1) = d0 ∧
      vdot (vsub baseP0 baseP2) (vsub v0 v2) = d1 ∧
      vdot (vsub baseP1 baseP2) (vsub v1 v2) = d2 ∧
      vdot (vsub baseP0 baseP3) (vsub v0 v3) = d3 ∧
      vdot (vsub baseP1 baseP3) (vsub v1 v3) = d4 ∧
      vdot (vsub baseP2 baseP3) (vsub v2 v3) = d5 := by
  let v1x : ℝ := d0 / 407
  let v2x : ℝ := (d1 - d2 + 163 * v1x) / 407
  let v2y : ℝ := (d1 - 244 * v2x) / 2000
  let v3x : ℝ := (d3 - d4 + 270 * v1x) / 407
  let v3y : ℝ := (d3 - d5 - 244 * v3x + 107 * v2x + 1663 * v2y) / 2000
  let v3z : ℝ := (d3 - 137 * v3x - 337 * v3y) / 316
  refine ⟨(0, 0, 0), (v1x, 0, 0), (v2x, v2y, 0), (v3x, v3y, v3z), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold vdot vsub baseP0 baseP1; dsimp only [v1x]; ring
  · unfold vdot vsub baseP0 baseP2; dsimp only [v1x, v2x, v2y]; ring
  · unfold vdot vsub baseP1 baseP2; dsimp only [v1x, v2x, v2y]; ring
  · unfold vdot vsub baseP0 baseP3; dsimp only [v1x, v2x, v2y, v3x, v3y, v3z]; ring
  · unfold vdot vsub baseP1 baseP3; dsimp only [v1x, v2x, v2y, v3x, v3y, v3z]; ring
  · unfold vdot vsub baseP2 baseP3; dsimp only [v1x, v2x, v2y, v3x, v3y, v3z]; ring

-- =========================================================================
-- Minimal infinitesimal rigidity of G1664 from injectivity of DF x
-- =========================================================================

/-- For any `x : Vec18` whose `18 × 18` Jacobian `DF x` is injective, the embedding `unpackEmb x`
is both infinitesimally rigid AND has a surjective rigidity map (minimal infinitesimal rigidity). -/
theorem minimallyRigid_of_DF_injective {x : Vec18}
    (hinj : ∀ v : Vec18, (∀ r : Fin 18, (∑ k : Fin 18, DF x r k * v k) = 0) → v = 0) :
    IsInfinitesimallyRigid G1664Edges (unpackEmb x) ∧
    RigidityMapSurjective G1664Edges (unpackEmb x) := by
  let LDF : Vec18 →ₗ[ℝ] Vec18 :=
    { toFun := fun v r => ∑ k : Fin 18, DF x r k * v k
      map_add' := fun u w => by ext r; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun s w => by
        ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _; ring }
  have hLDF_inj : Function.Injective LDF := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact hinj v (fun r => congrFun hv r)
  have hLDF_surj : Function.Surjective LDF :=
    LinearMap.injective_iff_surjective.mp hLDF_inj
  constructor
  · -- Part 1: Infinitesimal rigidity
    intro v hflex
    have h01 : vdot (vsub baseP0 baseP1) (vsub (v 0) (v 1)) = 0 := by
      simpa [edgeVel, G1664Edges, unpackEmb_0, unpackEmb_1] using hflex 0
    have h02 : vdot (vsub baseP0 baseP2) (vsub (v 0) (v 2)) = 0 := by
      simpa [edgeVel, G1664Edges, unpackEmb_0, unpackEmb_2] using hflex 1
    have h12 : vdot (vsub baseP1 baseP2) (vsub (v 1) (v 2)) = 0 := by
      simpa [edgeVel, G1664Edges, unpackEmb_1, unpackEmb_2] using hflex 2
    have h03 : vdot (vsub baseP0 baseP3) (vsub (v 0) (v 3)) = 0 := by
      simpa [edgeVel, G1664Edges, unpackEmb_0, unpackEmb_3] using hflex 3
    have h13 : vdot (vsub baseP1 baseP3) (vsub (v 1) (v 3)) = 0 := by
      simpa [edgeVel, G1664Edges, unpackEmb_1, unpackEmb_3] using hflex 4
    have h23 : vdot (vsub baseP2 baseP3) (vsub (v 2) (v 3)) = 0 := by
      simpa [edgeVel, G1664Edges, unpackEmb_2, unpackEmb_3] using hflex 5
    obtain ⟨ω, c, htr0, htr1, htr2, htr3⟩ := base_k4_trivial_flex (v 0) (v 1) (v 2) (v 3)
      h01 h02 h12 h03 h13 h23
    let w : Fin 10 → R3 := fun u => vsub (v u) (vadd (vcross ω (unpackEmb x u)) c)
    have hw_zero_base : w 0 = (0, 0, 0) ∧ w 1 = (0, 0, 0) ∧ w 2 = (0, 0, 0) ∧ w 3 = (0, 0, 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [w, unpackEmb_0, htr0, vsub]
      · simp [w, unpackEmb_1, htr1, vsub]
      · simp [w, unpackEmb_2, htr2, vsub]
      · simp [w, unpackEmb_3, htr3, vsub]
    let wVec : Vec18 := fun k => r3Coord (w ⟨k.val / 3 + 4, by omega⟩) (k.val % 3)
    have hw_ext : ∀ u : Fin 10,
        (if h : u.val < 4 then ((0 : ℝ), (0 : ℝ), (0 : ℝ))
         else (wVec ⟨3 * (u.val - 4), by omega⟩, wVec ⟨3 * (u.val - 4) + 1, by omega⟩,
               wVec ⟨3 * (u.val - 4) + 2, by omega⟩)) = w u := by
      intro u
      split_ifs with hu
      · fin_cases u
        · exact hw_zero_base.1.symm
        · exact hw_zero_base.2.1.symm
        · exact hw_zero_base.2.2.1.symm
        · exact hw_zero_base.2.2.2.symm
        all_goals (dsimp at hu; omega)
      · have hd0 : 3 * (u.val - 4) / 3 + 4 = u.val := by omega
        have hd1 : (3 * (u.val - 4) + 1) / 3 + 4 = u.val := by omega
        have hd2 : (3 * (u.val - 4) + 2) / 3 + 4 = u.val := by omega
        have hm0 : 3 * (u.val - 4) % 3 = 0 := by omega
        have hm1 : (3 * (u.val - 4) + 1) % 3 = 1 := by omega
        have hm2 : (3 * (u.val - 4) + 2) % 3 = 2 := by omega
        simp only [wVec, hd0, hd1, hd2, hm0, hm1, hm2, r3Coord]
    have hw_ker : ∀ r : Fin 18, (∑ k : Fin 18, DF x r k * wVec k) = 0 := by
      intro r
      have hmul := DF_mul_vec_eq x wVec r
      dsimp only at hmul
      rw [hmul, hw_ext, hw_ext]
      set e := G1664Edges ⟨r.val + 6, by omega⟩
      have hv_e := hflex ⟨r.val + 6, by omega⟩
      have htr_e := edgeVel_trivial (unpackEmb x) ω c e.1 e.2
      unfold edgeVel at hv_e htr_e
      dsimp only at htr_e
      unfold vdot vsub at hv_e
      unfold vdot vsub vadd at htr_e
      unfold w vdot vsub vadd
      linarith
    have hwVec0 : wVec = 0 := hinj wVec hw_ker
    refine ⟨ω, c, fun u => ?_⟩
    have hwu0 : w u = (0, 0, 0) := by
      rw [← hw_ext u]
      split_ifs with hu
      · rfl
      · simp [hwVec0]
    unfold w vsub at hwu0
    simp only [Prod.mk.injEq] at hwu0
    exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
  · -- Part 2: Surjectivity of rigidity map (edge independence / minimality)
    intro δ
    obtain ⟨v0, v1, v2, v3, h01, h02, h12, h03, h13, h23⟩ :=
      base_k4_surjective (δ 0) (δ 1) (δ 2) (δ 3) (δ 4) (δ 5)
    let vBase : Fin 10 → R3 := fun u =>
      match u.val with
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | _ => (0, 0, 0)
    let rhs : Vec18 := fun r => 2 * (δ ⟨r.val + 6, by omega⟩ - edgeVel (unpackEmb x) vBase (G1664Edges ⟨r.val + 6, by omega⟩))
    obtain ⟨vFree, hvFree⟩ := hLDF_surj rhs
    let vFreeExt : Fin 10 → R3 := fun u =>
      if h : u.val < 4 then (0, 0, 0)
      else (vFree ⟨3 * (u.val - 4), by omega⟩, vFree ⟨3 * (u.val - 4) + 1, by omega⟩,
            vFree ⟨3 * (u.val - 4) + 2, by omega⟩)
    refine ⟨fun u => vadd (vBase u) (vFreeExt u), fun e => ?_⟩
    by_cases he : e.val < 6
    · fin_cases e
      · simpa [edgeVel, G1664Edges, unpackEmb_0, unpackEmb_1, vBase, vFreeExt, vadd] using h01
      · simpa [edgeVel, G1664Edges, unpackEmb_0, unpackEmb_2, vBase, vFreeExt, vadd] using h02
      · simpa [edgeVel, G1664Edges, unpackEmb_1, unpackEmb_2, vBase, vFreeExt, vadd] using h12
      · simpa [edgeVel, G1664Edges, unpackEmb_0, unpackEmb_3, vBase, vFreeExt, vadd] using h03
      · simpa [edgeVel, G1664Edges, unpackEmb_1, unpackEmb_3, vBase, vFreeExt, vadd] using h13
      · simpa [edgeVel, G1664Edges, unpackEmb_2, unpackEmb_3, vBase, vFreeExt, vadd] using h23
      all_goals (dsimp at he; omega)
    · let r : Fin 18 := ⟨e.val - 6, by omega⟩
      have heq : (⟨r.val + 6, by omega⟩ : Fin 24) = e := by ext; dsimp [r]; omega
      have hmul := DF_mul_vec_eq x vFree r
      dsimp only at hmul
      have hr := congrFun hvFree r
      dsimp only [LDF, LinearMap.coe_mk, AddHom.coe_mk, rhs] at hr
      rw [hmul] at hr
      rw [← heq]
      have hadd_vel : edgeVel (unpackEmb x) (fun u => vadd (vBase u) (vFreeExt u)) (G1664Edges ⟨r.val + 6, by omega⟩) =
          edgeVel (unpackEmb x) vBase (G1664Edges ⟨r.val + 6, by omega⟩) +
          vdot (vsub (unpackEmb x (G1664Edges ⟨r.val + 6, by omega⟩).1) (unpackEmb x (G1664Edges ⟨r.val + 6, by omega⟩).2))
               (vsub (vFreeExt (G1664Edges ⟨r.val + 6, by omega⟩).1) (vFreeExt (G1664Edges ⟨r.val + 6, by omega⟩).2)) := by
        unfold edgeVel vdot vsub vadd; ring
      rw [hadd_vel]
      have hfeq : vFreeExt = (fun w : Fin 10 =>
          if h : w.val < 4 then (0, 0, 0)
          else (vFree ⟨3 * (w.val - 4), by omega⟩, vFree ⟨3 * (w.val - 4) + 1, by omega⟩,
                vFree ⟨3 * (w.val - 4) + 2, by omega⟩)) := rfl
      linarith

end SpatialG1664V2
