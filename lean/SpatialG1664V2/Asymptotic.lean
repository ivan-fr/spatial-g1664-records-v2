import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SpatialG1664V2.Rigidity

/-!
# $K_4$-Fan Gluing (`63-fan`) and Asymptotic Lower Bound $\Omega(396^{|V|/6}) = \Omega(2.70987^{|V|})$

Gluing $k$ copies of $G_{1664}$ along their shared rigid base tetrahedron $K_4$ (`{0, 1, 2, 3}`)
produces a $(6k + 4)$-vertex, $(18k + 6)$-edge spatial graph `FanG1664 k` satisfying the exact
Maxwell count $|E| + 6 = 3|V|$, with at least $2 \cdot 396^k$ pairwise distinct $SE(3)$-normalized
real embeddings in $\mathbb{R}^3$ — EVERY ONE certified minimally infinitesimally rigid
(infinitesimally rigid + surjective rigidity map).

Also proves the certified strict separation of asymptotic growth bases over ALL prior records:
$$132^{1/5} < 2.65533 < 144^{1/5} < 2.70193 < 390^{1/6} < 2.70299 < 2.70987 < 396^{1/6}.$$
-/

namespace SpatialG1664V2

/-- Vertices of the $k$-copy $K_4$-fan graph `FanG1664 k`: 4 shared $K_4$ base vertices plus 6 per copy. -/
abbrev FanVertex (k : Nat) := Fin 4 ⊕ (Fin k × Fin 6)

/-- Edges of `FanG1664 k`: 6 shared $K_4$ base edges plus 18 private edges per copy. -/
abbrev FanEdge (k : Nat) := Fin 6 ⊕ (Fin k × Fin 18)

theorem fanVertex_card (k : Nat) : Fintype.card (FanVertex k) = 6 * k + 4 := by
  simp only [FanVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem fanEdge_card (k : Nat) : Fintype.card (FanEdge k) = 18 * k + 6 := by
  simp only [FanEdge, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

theorem fan_maxwell_count (k : Nat) :
    Fintype.card (FanEdge k) + 6 = 3 * Fintype.card (FanVertex k) := by
  rw [fanEdge_card, fanVertex_card]
  ring

/-- Embed vertex `v ∈ Fin 10` of copy `c : Fin k` into `FanVertex k`. -/
def liftVertex {k : Nat} (c : Fin k) (v : Fin 10) : FanVertex k :=
  if h : v.val < 4 then
    Sum.inl ⟨v.val, h⟩
  else
    Sum.inr (c, ⟨v.val - 4, by omega⟩)

/-- Endpoints of each edge of `FanG1664 k`. -/
def fanEdgeEndpoints (k : Nat) : FanEdge k → FanVertex k × FanVertex k
  | Sum.inl i =>
    match i.val with
    | 0 => (Sum.inl 0, Sum.inl 1)
    | 1 => (Sum.inl 0, Sum.inl 2)
    | 2 => (Sum.inl 1, Sum.inl 2)
    | 3 => (Sum.inl 0, Sum.inl 3)
    | 4 => (Sum.inl 1, Sum.inl 3)
    | _ => (Sum.inl 2, Sum.inl 3)
  | Sum.inr (c, j) =>
    let p := G1664Edges ⟨j.val + 6, by omega⟩
    (liftVertex c p.1, liftVertex c p.2)

/-- Exact positive integer squared edge lengths for `FanG1664 k` inherited from `witnessLenSq`. -/
def fanEdgeLenSq (k : Nat) : FanEdge k → Nat
  | Sum.inl i => witnessLenSq ⟨i.val, by omega⟩
  | Sum.inr (_, j) => witnessLenSq ⟨j.val + 6, by omega⟩

/-- An $SE(3)$-normalized real spatial embedding of `FanG1664 k` (fixing the base triangle `0, 1, 2`). -/
def IsFanNormalizedEmbedding (k : Nat) (P : FanVertex k → R3) : Prop :=
  P (Sum.inl 0) = baseP0 ∧ P (Sum.inl 1) = baseP1 ∧ P (Sum.inl 2) = baseP2 ∧
  ∀ e : FanEdge k,
    distSq (P (fanEdgeEndpoints k e).1) (P (fanEdgeEndpoints k e).2) = (fanEdgeLenSq k e : ℝ)

/-- Glue `k` independently chosen positive-$K_4$ embeddings of $G_{1664}$ along the shared $K_4$ base. -/
noncomputable def gluePos {k N : Nat}
    (emb : Fin N → (Fin 10 → R3)) (choice : Fin k → Fin N) : FanVertex k → R3
  | Sum.inl 0 => baseP0
  | Sum.inl 1 => baseP1
  | Sum.inl 2 => baseP2
  | Sum.inl 3 => baseP3
  | Sum.inr (c, j) => emb (choice c) ⟨j.val + 4, by omega⟩

/-- Full $2 \cdot N^k$ family: both `z_3 = +316` (`sign = false`) and its mirror `z_3 = -316` (`sign = true`). -/
noncomputable def glueEmbedding {k N : Nat}
    (emb : Fin N → (Fin 10 → R3)) (cfg : Bool × (Fin k → Fin N)) : FanVertex k → R3 :=
  if cfg.1 then reflectZ (gluePos emb cfg.2) else gluePos emb cfg.2

private lemma gluePos_liftVertex {k N : Nat}
    (emb : Fin N → (Fin 10 → R3)) (hpos : ∀ i, IsPosK4Embedding (emb i))
    (choice : Fin k → Fin N) (c : Fin k) (v : Fin 10) :
    gluePos emb choice (liftVertex c v) = emb (choice c) v := by
  have ⟨⟨h0, h1, h2, _⟩, h3⟩ := hpos (choice c)
  unfold liftVertex
  split_ifs with hv
  · fin_cases v
    · simp [gluePos, h0]
    · simp [gluePos, h1]
    · simp [gluePos, h2]
    · simp [gluePos, h3]
    all_goals (dsimp at hv; omega)
  · simp only [gluePos]
    congr 1
    ext
    dsimp only
    omega

theorem gluePos_isNormalized {k N : Nat}
    (emb : Fin N → (Fin 10 → R3)) (hpos : ∀ i, IsPosK4Embedding (emb i))
    (choice : Fin k → Fin N) :
    IsFanNormalizedEmbedding k (gluePos emb choice) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro e
  cases e with
  | inl i =>
    fin_cases i
    · simpa [fanEdgeEndpoints, fanEdgeLenSq, gluePos] using base_distSq_01
    · simpa [fanEdgeEndpoints, fanEdgeLenSq, gluePos] using base_distSq_02
    · simpa [fanEdgeEndpoints, fanEdgeLenSq, gluePos] using base_distSq_12
    · simpa [fanEdgeEndpoints, fanEdgeLenSq, gluePos] using base_distSq_03
    · simpa [fanEdgeEndpoints, fanEdgeLenSq, gluePos] using base_distSq_13
    · simpa [fanEdgeEndpoints, fanEdgeLenSq, gluePos] using base_distSq_23
  | inr cj =>
    rcases cj with ⟨c, j⟩
    simp only [fanEdgeEndpoints, fanEdgeLenSq, gluePos_liftVertex emb hpos]
    exact (hpos (choice c)).1.2.2.2 ⟨j.val + 6, by omega⟩

theorem glueEmbedding_isNormalized {k N : Nat}
    (emb : Fin N → (Fin 10 → R3)) (hpos : ∀ i, IsPosK4Embedding (emb i))
    (cfg : Bool × (Fin k → Fin N)) :
    IsFanNormalizedEmbedding k (glueEmbedding emb cfg) := by
  unfold glueEmbedding
  split_ifs
  · rcases gluePos_isNormalized emb hpos cfg.2 with ⟨h0, h1, h2, hedge⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [reflectZ, h0, baseP0]
    · simp [reflectZ, h1, baseP1]
    · simp [reflectZ, h2, baseP2]
    · intro e
      simpa [reflectZ, distSq_reflectZ] using hedge e
  · exact gluePos_isNormalized emb hpos cfg.2

theorem gluePos_injective {k N : Nat}
    (emb : Fin N → (Fin 10 → R3))
    (hinj : Function.Injective emb)
    (hpos : ∀ i, IsPosK4Embedding (emb i)) :
    Function.Injective (gluePos (k := k) emb) := by
  intro ch1 ch2 hEq
  funext c
  apply hinj
  funext v
  by_cases hv : v.val < 4
  · have h1 := hpos (ch1 c)
    have h2 := hpos (ch2 c)
    fin_cases v
    · exact h1.1.1.trans h2.1.1.symm
    · exact h1.1.2.1.trans h2.1.2.1.symm
    · exact h1.1.2.2.1.trans h2.1.2.2.1.symm
    · exact h1.2.trans h2.2.symm
    all_goals (dsimp at hv; omega)
  · have hvEq := congrFun hEq (Sum.inr (c, ⟨v.val - 4, by omega⟩))
    simp only [gluePos] at hvEq
    have hfin : (⟨v.val - 4 + 4, by omega⟩ : Fin 10) = v := by ext; dsimp only; omega
    rwa [hfin] at hvEq

theorem glueEmbedding_injective {k N : Nat}
    (emb : Fin N → (Fin 10 → R3))
    (hinj : Function.Injective emb)
    (hpos : ∀ i, IsPosK4Embedding (emb i)) :
    Function.Injective (glueEmbedding (k := k) emb) := by
  rintro ⟨s1, ch1⟩ ⟨s2, ch2⟩ hEq
  cases s1 <;> cases s2
  · simp only [glueEmbedding, Bool.false_eq_true, ↓reduceIte] at hEq
    exact Prod.ext rfl (gluePos_injective emb hinj hpos hEq)
  · simp only [glueEmbedding, Bool.false_eq_true, ↓reduceIte] at hEq
    have h3 := congrFun hEq (Sum.inl 3)
    simp only [gluePos, reflectZ, baseP3, Prod.mk.injEq] at h3
    norm_num at h3
  · simp only [glueEmbedding, Bool.false_eq_true, ↓reduceIte] at hEq
    have h3 := congrFun hEq (Sum.inl 3)
    simp only [gluePos, reflectZ, baseP3, Prod.mk.injEq] at h3
    norm_num at h3
  · simp only [glueEmbedding, ↓reduceIte] at hEq
    exact Prod.ext rfl (gluePos_injective emb hinj hpos (reflectZ_injective hEq))

-- =========================================================================
-- Fan-gluing preservation of infinitesimal rigidity and edge independence
-- =========================================================================

theorem gluePos_infinitesimallyRigid {k N : Nat}
    (emb : Fin N → (Fin 10 → R3))
    (hpos : ∀ i, IsPosK4Embedding (emb i))
    (hrig : ∀ i, IsInfinitesimallyRigid G1664Edges (emb i))
    (choice : Fin k → Fin N) :
    IsInfinitesimallyRigid (fanEdgeEndpoints k) (gluePos emb choice) := by
  intro v hflex
  have h01 : vdot (vsub baseP0 baseP1) (vsub (v (Sum.inl 0)) (v (Sum.inl 1))) = 0 := by
    simpa [edgeVel, fanEdgeEndpoints, gluePos] using hflex (Sum.inl 0)
  have h02 : vdot (vsub baseP0 baseP2) (vsub (v (Sum.inl 0)) (v (Sum.inl 2))) = 0 := by
    simpa [edgeVel, fanEdgeEndpoints, gluePos] using hflex (Sum.inl 1)
  have h12 : vdot (vsub baseP1 baseP2) (vsub (v (Sum.inl 1)) (v (Sum.inl 2))) = 0 := by
    simpa [edgeVel, fanEdgeEndpoints, gluePos] using hflex (Sum.inl 2)
  have h03 : vdot (vsub baseP0 baseP3) (vsub (v (Sum.inl 0)) (v (Sum.inl 3))) = 0 := by
    simpa [edgeVel, fanEdgeEndpoints, gluePos] using hflex (Sum.inl 3)
  have h13 : vdot (vsub baseP1 baseP3) (vsub (v (Sum.inl 1)) (v (Sum.inl 3))) = 0 := by
    simpa [edgeVel, fanEdgeEndpoints, gluePos] using hflex (Sum.inl 4)
  have h23 : vdot (vsub baseP2 baseP3) (vsub (v (Sum.inl 2)) (v (Sum.inl 3))) = 0 := by
    simpa [edgeVel, fanEdgeEndpoints, gluePos] using hflex (Sum.inl 5)
  obtain ⟨ω, c0, htr0, htr1, htr2, htr3⟩ := base_k4_trivial_flex
    (v (Sum.inl 0)) (v (Sum.inl 1)) (v (Sum.inl 2)) (v (Sum.inl 3))
    h01 h02 h12 h03 h13 h23
  refine ⟨ω, c0, fun u => ?_⟩
  cases u with
  | inl b =>
    fin_cases b
    · exact htr0
    · exact htr1
    · exact htr2
    · exact htr3
  | inr cj =>
    rcases cj with ⟨copy, j⟩
    let vc : Fin 10 → R3 := fun x => v (liftVertex copy x)
    have hvc_flex : IsInfinitesimalFlex G1664Edges (emb (choice copy)) vc := by
      intro e
      by_cases he : e.val < 6
      · fin_cases e
        · have h := hflex (Sum.inl 0)
          simpa [edgeVel, fanEdgeEndpoints, G1664Edges, vc, liftVertex, gluePos,
            (hpos (choice copy)).1.1, (hpos (choice copy)).1.2.1] using h
        · have h := hflex (Sum.inl 1)
          simpa [edgeVel, fanEdgeEndpoints, G1664Edges, vc, liftVertex, gluePos,
            (hpos (choice copy)).1.1, (hpos (choice copy)).1.2.2.1] using h
        · have h := hflex (Sum.inl 2)
          simpa [edgeVel, fanEdgeEndpoints, G1664Edges, vc, liftVertex, gluePos,
            (hpos (choice copy)).1.2.1, (hpos (choice copy)).1.2.2.1] using h
        · have h := hflex (Sum.inl 3)
          simpa [edgeVel, fanEdgeEndpoints, G1664Edges, vc, liftVertex, gluePos,
            (hpos (choice copy)).1.1, (hpos (choice copy)).2] using h
        · have h := hflex (Sum.inl 4)
          simpa [edgeVel, fanEdgeEndpoints, G1664Edges, vc, liftVertex, gluePos,
            (hpos (choice copy)).1.2.1, (hpos (choice copy)).2] using h
        · have h := hflex (Sum.inl 5)
          simpa [edgeVel, fanEdgeEndpoints, G1664Edges, vc, liftVertex, gluePos,
            (hpos (choice copy)).1.2.2.1, (hpos (choice copy)).2] using h
        all_goals (dsimp at he; omega)
      · have h := hflex (Sum.inr (copy, ⟨e.val - 6, by omega⟩))
        have heq : (⟨e.val - 6 + 6, by omega⟩ : Fin 24) = e := by ext; dsimp; omega
        simpa [edgeVel, fanEdgeEndpoints, vc, gluePos_liftVertex emb hpos, heq] using h
    obtain ⟨ωc, cc, htrc⟩ := hrig (choice copy) vc hvc_flex
    have heq0 : vadd (vcross ωc baseP0) cc = vadd (vcross ω baseP0) c0 := by
      have h1 := htrc 0; rw [(hpos (choice copy)).1.1] at h1
      simpa [vc, liftVertex, htr0] using h1.symm
    have heq1 : vadd (vcross ωc baseP1) cc = vadd (vcross ω baseP1) c0 := by
      have h1 := htrc 1; rw [(hpos (choice copy)).1.2.1] at h1
      simpa [vc, liftVertex, htr1] using h1.symm
    have heq2 : vadd (vcross ωc baseP2) cc = vadd (vcross ω baseP2) c0 := by
      have h1 := htrc 2; rw [(hpos (choice copy)).1.2.2.1] at h1
      simpa [vc, liftVertex, htr2] using h1.symm
    simp only [vadd, vcross, baseP0, baseP1, baseP2, Prod.mk.injEq] at heq0 heq1 heq2
    have hω : ωc = ω := Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
    have hc : cc = c0 := Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))
    have hj := htrc ⟨j.val + 4, by omega⟩
    rw [hω, hc] at hj
    have hlift : liftVertex copy ⟨j.val + 4, by omega⟩ = Sum.inr (copy, j) := by
      unfold liftVertex
      have hn : ¬ j.val + 4 < 4 := by omega
      simp [hn]
    simpa [vc, hlift, gluePos] using hj

theorem gluePos_rigidityMapSurjective {k N : Nat}
    (emb : Fin N → (Fin 10 → R3))
    (hpos : ∀ i, IsPosK4Embedding (emb i))
    (hsurj : ∀ i, RigidityMapSurjective G1664Edges (emb i))
    (choice : Fin k → Fin N) :
    RigidityMapSurjective (fanEdgeEndpoints k) (gluePos emb choice) := by
  intro δ
  obtain ⟨v0, v1, v2, v3, h01, h02, h12, h03, h13, h23⟩ :=
    base_k4_surjective (δ (Sum.inl 0)) (δ (Sum.inl 1)) (δ (Sum.inl 2))
      (δ (Sum.inl 3)) (δ (Sum.inl 4)) (δ (Sum.inl 5))
  have hcopy : ∀ c : Fin k, ∃ vc : Fin 10 → R3,
      vc 0 = v0 ∧ vc 1 = v1 ∧ vc 2 = v2 ∧ vc 3 = v3 ∧
      ∀ j : Fin 18, edgeVel (emb (choice c)) vc (G1664Edges ⟨j.val + 6, by omega⟩) = δ (Sum.inr (c, j)) := by
    intro c
    let δc : Fin 24 → ℝ := fun e =>
      if he : e.val < 6 then δ (Sum.inl ⟨e.val, he⟩)
      else δ (Sum.inr (c, ⟨e.val - 6, by omega⟩))
    obtain ⟨w, hw⟩ := hsurj (choice c) δc
    have d01 : vdot (vsub baseP0 baseP1) (vsub (vsub (w 0) v0) (vsub (w 1) v1)) = 0 := by
      have h : vdot (vsub (emb (choice c) 0) (emb (choice c) 1)) (vsub (w 0) (w 1)) = δ (Sum.inl 0) := hw 0
      rw [(hpos (choice c)).1.1, (hpos (choice c)).1.2.1] at h
      unfold vdot vsub at h h01 ⊢; linarith
    have d02 : vdot (vsub baseP0 baseP2) (vsub (vsub (w 0) v0) (vsub (w 2) v2)) = 0 := by
      have h : vdot (vsub (emb (choice c) 0) (emb (choice c) 2)) (vsub (w 0) (w 2)) = δ (Sum.inl 1) := hw 1
      rw [(hpos (choice c)).1.1, (hpos (choice c)).1.2.2.1] at h
      unfold vdot vsub at h h02 ⊢; linarith
    have d12 : vdot (vsub baseP1 baseP2) (vsub (vsub (w 1) v1) (vsub (w 2) v2)) = 0 := by
      have h : vdot (vsub (emb (choice c) 1) (emb (choice c) 2)) (vsub (w 1) (w 2)) = δ (Sum.inl 2) := hw 2
      rw [(hpos (choice c)).1.2.1, (hpos (choice c)).1.2.2.1] at h
      unfold vdot vsub at h h12 ⊢; linarith
    have d03 : vdot (vsub baseP0 baseP3) (vsub (vsub (w 0) v0) (vsub (w 3) v3)) = 0 := by
      have h : vdot (vsub (emb (choice c) 0) (emb (choice c) 3)) (vsub (w 0) (w 3)) = δ (Sum.inl 3) := hw 3
      rw [(hpos (choice c)).1.1, (hpos (choice c)).2] at h
      unfold vdot vsub at h h03 ⊢; linarith
    have d13 : vdot (vsub baseP1 baseP3) (vsub (vsub (w 1) v1) (vsub (w 3) v3)) = 0 := by
      have h : vdot (vsub (emb (choice c) 1) (emb (choice c) 3)) (vsub (w 1) (w 3)) = δ (Sum.inl 4) := hw 4
      rw [(hpos (choice c)).1.2.1, (hpos (choice c)).2] at h
      unfold vdot vsub at h h13 ⊢; linarith
    have d23 : vdot (vsub baseP2 baseP3) (vsub (vsub (w 2) v2) (vsub (w 3) v3)) = 0 := by
      have h : vdot (vsub (emb (choice c) 2) (emb (choice c) 3)) (vsub (w 2) (w 3)) = δ (Sum.inl 5) := hw 5
      rw [(hpos (choice c)).1.2.2.1, (hpos (choice c)).2] at h
      unfold vdot vsub at h h23 ⊢; linarith
    obtain ⟨ω, c0, ht0, ht1, ht2, ht3⟩ := base_k4_trivial_flex _ _ _ _ d01 d02 d12 d03 d13 d23
    refine ⟨fun u => vsub (w u) (vadd (vcross ω (emb (choice c) u)) c0), ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; rw [(hpos (choice c)).1.1, ← ht0]; unfold vsub; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · dsimp only; rw [(hpos (choice c)).1.2.1, ← ht1]; unfold vsub; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · dsimp only; rw [(hpos (choice c)).1.2.2.1, ← ht2]; unfold vsub; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · dsimp only; rw [(hpos (choice c)).2, ← ht3]; unfold vsub; exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    · intro j
      have hwj := hw ⟨j.val + 6, by omega⟩
      have htr := edgeVel_trivial (emb (choice c)) ω c0 (G1664Edges ⟨j.val + 6, by omega⟩).1 (G1664Edges ⟨j.val + 6, by omega⟩).2
      have hδ : δc ⟨j.val + 6, by omega⟩ = δ (Sum.inr (c, j)) := by
        dsimp only [δc]
        have hn : ¬ j.val + 6 < 6 := by omega
        simp only [hn, ↓reduceDIte]
        congr 2
      rw [hδ] at hwj
      unfold edgeVel at hwj htr ⊢
      dsimp only at htr ⊢
      unfold vdot vsub at hwj htr ⊢
      linarith
  choose vc hvc0 hvc1 hvc2 hvc3 hvc_edge using hcopy
  let vFan : FanVertex k → R3
    | Sum.inl 0 => v0
    | Sum.inl 1 => v1
    | Sum.inl 2 => v2
    | Sum.inl 3 => v3
    | Sum.inr (c, j) => vc c ⟨j.val + 4, by omega⟩
  have hvFan_lift : ∀ (c : Fin k) (u : Fin 10), vFan (liftVertex c u) = vc c u := by
    intro c u
    unfold liftVertex
    split_ifs with hu
    · fin_cases u
      · exact (hvc0 c).symm
      · exact (hvc1 c).symm
      · exact (hvc2 c).symm
      · exact (hvc3 c).symm
      all_goals (dsimp at hu; omega)
    · simp only [vFan]
      congr 1; ext; dsimp; omega
  refine ⟨vFan, fun e => ?_⟩
  cases e with
  | inl i =>
    fin_cases i
    · simpa [edgeVel, fanEdgeEndpoints, gluePos, vFan] using h01
    · simpa [edgeVel, fanEdgeEndpoints, gluePos, vFan] using h02
    · simpa [edgeVel, fanEdgeEndpoints, gluePos, vFan] using h12
    · simpa [edgeVel, fanEdgeEndpoints, gluePos, vFan] using h03
    · simpa [edgeVel, fanEdgeEndpoints, gluePos, vFan] using h13
    · simpa [edgeVel, fanEdgeEndpoints, gluePos, vFan] using h23
  | inr cj =>
    rcases cj with ⟨c, j⟩
    simp only [edgeVel, fanEdgeEndpoints, gluePos_liftVertex emb hpos, hvFan_lift]
    exact hvc_edge c j

theorem glueEmbedding_infinitesimallyRigid {k N : Nat}
    (emb : Fin N → (Fin 10 → R3))
    (hpos : ∀ i, IsPosK4Embedding (emb i))
    (hrig : ∀ i, IsInfinitesimallyRigid G1664Edges (emb i))
    (cfg : Bool × (Fin k → Fin N)) :
    IsInfinitesimallyRigid (fanEdgeEndpoints k) (glueEmbedding emb cfg) := by
  unfold glueEmbedding
  split_ifs
  · exact reflectZ_infinitesimallyRigid _ (gluePos_infinitesimallyRigid emb hpos hrig cfg.2)
  · exact gluePos_infinitesimallyRigid emb hpos hrig cfg.2

theorem glueEmbedding_rigidityMapSurjective {k N : Nat}
    (emb : Fin N → (Fin 10 → R3))
    (hpos : ∀ i, IsPosK4Embedding (emb i))
    (hsurj : ∀ i, RigidityMapSurjective G1664Edges (emb i))
    (cfg : Bool × (Fin k → Fin N)) :
    RigidityMapSurjective (fanEdgeEndpoints k) (glueEmbedding emb cfg) := by
  unfold glueEmbedding
  split_ifs
  · exact reflectZ_rigidityMapSurjective _ (gluePos_rigidityMapSurjective emb hpos hsurj cfg.2)
  · exact gluePos_rigidityMapSurjective emb hpos hsurj cfg.2

-- =========================================================================
-- Certified growth-rate separation over ALL prior records:
--   132^(1/5) < 2.65533 < 144^(1/5) < 2.70193 < 390^(1/6) < 2.70299 < 2.70987 < 396^(1/6)
-- =========================================================================

theorem growth_base_132_lt : (132 : ℝ) ^ ((1 : ℝ) / 5) < (265533 : ℝ) / 100000 := by
  have hpos : (0 : ℝ) < (265533 : ℝ) / 100000 := by norm_num
  have hpow : (((265533 : ℝ) / 100000) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) = (265533 : ℝ) / 100000 := by
    rw [← Real.rpow_mul (le_of_lt hpos)]; norm_num
  have hlt : (132 : ℝ) < ((265533 : ℝ) / 100000) ^ (5 : ℝ) := by
    have hnat : ((265533 : ℝ) / 100000) ^ (5 : Nat) = ((265533 : ℝ) / 100000) ^ (5 : ℝ) :=
      (Real.rpow_natCast _ 5).symm
    rw [← hnat]; norm_num
  calc (132 : ℝ) ^ ((1 : ℝ) / 5)
      < (((265533 : ℝ) / 100000) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) :=
        Real.rpow_lt_rpow (by norm_num) hlt (by norm_num)
    _ = (265533 : ℝ) / 100000 := hpow

theorem growth_base_144_lt : (144 : ℝ) ^ ((1 : ℝ) / 5) < (270193 : ℝ) / 100000 := by
  have hpos : (0 : ℝ) < (270193 : ℝ) / 100000 := by norm_num
  have hpow : (((270193 : ℝ) / 100000) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) = (270193 : ℝ) / 100000 := by
    rw [← Real.rpow_mul (le_of_lt hpos)]; norm_num
  have hlt : (144 : ℝ) < ((270193 : ℝ) / 100000) ^ (5 : ℝ) := by
    have hnat : ((270193 : ℝ) / 100000) ^ (5 : Nat) = ((270193 : ℝ) / 100000) ^ (5 : ℝ) :=
      (Real.rpow_natCast _ 5).symm
    rw [← hnat]; norm_num
  calc (144 : ℝ) ^ ((1 : ℝ) / 5)
      < (((270193 : ℝ) / 100000) ^ (5 : ℝ)) ^ ((1 : ℝ) / 5) :=
        Real.rpow_lt_rpow (by norm_num) hlt (by norm_num)
    _ = (270193 : ℝ) / 100000 := hpow

theorem growth_base_390_gt : (270298 : ℝ) / 100000 < (390 : ℝ) ^ ((1 : ℝ) / 6) := by
  have hpos : (0 : ℝ) < (270298 : ℝ) / 100000 := by norm_num
  have hpow : (((270298 : ℝ) / 100000) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) = (270298 : ℝ) / 100000 := by
    rw [← Real.rpow_mul (le_of_lt hpos)]; norm_num
  have hlt : ((270298 : ℝ) / 100000) ^ (6 : ℝ) < (390 : ℝ) := by
    have hnat : ((270298 : ℝ) / 100000) ^ (6 : Nat) = ((270298 : ℝ) / 100000) ^ (6 : ℝ) :=
      (Real.rpow_natCast _ 6).symm
    rw [← hnat]; norm_num
  calc (270298 : ℝ) / 100000
      = (((270298 : ℝ) / 100000) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) := hpow.symm
    _ < (390 : ℝ) ^ ((1 : ℝ) / 6) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hpos) _) hlt (by norm_num)

theorem growth_base_390_lt : (390 : ℝ) ^ ((1 : ℝ) / 6) < (270299 : ℝ) / 100000 := by
  have hpos : (0 : ℝ) < (270299 : ℝ) / 100000 := by norm_num
  have hpow : (((270299 : ℝ) / 100000) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) = (270299 : ℝ) / 100000 := by
    rw [← Real.rpow_mul (le_of_lt hpos)]; norm_num
  have hlt : (390 : ℝ) < ((270299 : ℝ) / 100000) ^ (6 : ℝ) := by
    have hnat : ((270299 : ℝ) / 100000) ^ (6 : Nat) = ((270299 : ℝ) / 100000) ^ (6 : ℝ) :=
      (Real.rpow_natCast _ 6).symm
    rw [← hnat]; norm_num
  calc (390 : ℝ) ^ ((1 : ℝ) / 6)
      < (((270299 : ℝ) / 100000) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) :=
        Real.rpow_lt_rpow (by norm_num) hlt (by norm_num)
    _ = (270299 : ℝ) / 100000 := hpow

theorem growth_base_396_gt : (270987 : ℝ) / 100000 < (396 : ℝ) ^ ((1 : ℝ) / 6) := by
  have hpos : (0 : ℝ) < (270987 : ℝ) / 100000 := by norm_num
  have hpow : (((270987 : ℝ) / 100000) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) = (270987 : ℝ) / 100000 := by
    rw [← Real.rpow_mul (le_of_lt hpos)]; norm_num
  have hlt : ((270987 : ℝ) / 100000) ^ (6 : ℝ) < (396 : ℝ) := by
    have hnat : ((270987 : ℝ) / 100000) ^ (6 : Nat) = ((270987 : ℝ) / 100000) ^ (6 : ℝ) :=
      (Real.rpow_natCast _ 6).symm
    rw [← hnat]; norm_num
  calc (270987 : ℝ) / 100000
      = (((270987 : ℝ) / 100000) ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) := hpow.symm
    _ < (396 : ℝ) ^ ((1 : ℝ) / 6) :=
        Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hpos) _) hlt (by norm_num)

theorem growth_base_strict_record :
    (132 : ℝ) ^ ((1 : ℝ) / 5) < (265533 : ℝ) / 100000 ∧
    (144 : ℝ) ^ ((1 : ℝ) / 5) < (270193 : ℝ) / 100000 ∧
    (390 : ℝ) ^ ((1 : ℝ) / 6) < (270299 : ℝ) / 100000 ∧
    (270987 : ℝ) / 100000 < (396 : ℝ) ^ ((1 : ℝ) / 6) ∧
    (132 : ℝ) ^ ((1 : ℝ) / 5) < (144 : ℝ) ^ ((1 : ℝ) / 5) ∧
    (144 : ℝ) ^ ((1 : ℝ) / 5) < (390 : ℝ) ^ ((1 : ℝ) / 6) ∧
    (390 : ℝ) ^ ((1 : ℝ) / 6) < (396 : ℝ) ^ ((1 : ℝ) / 6) := by
  have h1 := growth_base_132_lt
  have h2 := growth_base_144_lt
  have h3lo := growth_base_390_gt
  have h3hi := growth_base_390_lt
  have h4 := growth_base_396_gt
  have h12 : (132 : ℝ) ^ ((1 : ℝ) / 5) < (144 : ℝ) ^ ((1 : ℝ) / 5) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h1, h2, h3hi, h4, h12, by linarith, by linarith⟩

end SpatialG1664V2
