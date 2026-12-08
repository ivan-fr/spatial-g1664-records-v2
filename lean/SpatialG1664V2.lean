import SpatialG1664V2.Graph
import SpatialG1664V2.Krawczyk
import SpatialG1664V2.Rigidity
import SpatialG1664V2.Asymptotic
import SpatialG1664V2.Embeddings792

/-!
# Spatial $G_{1664}$ (v2): 792 Minimally Infinitesimally Rigid Real Embeddings in $\mathbb{R}^3$
# and New World-Record Asymptotic Lower Bound $\Omega(396^{|V|/6}) = \Omega(2.70987^{|V|})$

Root module exporting the complete unconditional Lean 4.36.0 formal proofs (pure kernel
reduction, standard Lean foundations `[propext, Classical.choice, Quot.sound]` only):
- `SpatialG1664V2.se3_fixing_base_is_id`: Any proper rigid motion `(R, v) ∈ SE(3)` fixing the
  integer base triangle `(baseP0, baseP1, baseP2)` is the identity.
- `SpatialG1664V2.g1664_has_396_posK4_minimally_rigid_embeddings`: 396 pairwise distinct
  positively oriented $K_4$-fixed real embeddings, every one minimally infinitesimally rigid.
- `SpatialG1664V2.g1664_has_792_minimally_rigid_embeddings`: The 10-vertex, 24-edge spatial graph
  $G_{1664}$ (`code = 4894450217603`) with exact integer squared edge lengths `witnessLenSq`
  (`Q = 2000`) has at least **792** pairwise distinct $SE(3)$-normalized real embeddings in
  $\mathbb{R}^3$ (396 per $K_4$-base orientation), EVERY ONE certified minimally infinitesimally rigid.
- `SpatialG1664V2.fan_g1664_asymptotic_lower_bound`: For every $k \in \mathbb{N}$, the
  $(6k + 4)$-vertex, $(18k + 6)$-edge $K_4$-fan graph `FanG1664 k` (satisfying $|E| + 6 = 3|V|$)
  has at least $2 \cdot 396^k$ pairwise distinct $SE(3)$-normalized real embeddings in $\mathbb{R}^3$,
  EVERY ONE certified **minimally infinitesimally rigid** (infinitesimally rigid + surjective
  rigidity map, so removing any single edge yields a strictly non-trivial infinitesimal flex).
- `SpatialG1664V2.asymptotic_growth_rate_record`: Certified strict separation over ALL prior records
  $$132^{1/5} < 144^{1/5} < 390^{1/6} < 396^{1/6} \quad (2.70987 < 396^{1/6}).$$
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
