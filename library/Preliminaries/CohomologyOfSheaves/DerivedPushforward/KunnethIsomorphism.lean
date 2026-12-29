/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/KunnethIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.BifunctorProdMap
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.AdjunctionAlongAComposite
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.LerayForDerivedSections
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Mathlib.AlgebraicGeometry.Pullbacks
import Preliminaries.Tags.StacksAttribute

/-!
# Factoring the relative Künneth map through two projection formulas

Let `a : X ⟶ S` and `b : Y ⟶ S` be morphisms of ringed spaces and let `p : W ⟶ X`, `q : W ⟶ Y`
satisfy `q ≫ b = p ≫ a`.  The relative Künneth morphism of Tag 0FLP,

`Ra_*K ⊗^𝐋_{𝒪_S} Rb_*M ⟶ R(p ≫ a)_*(Lp^*K ⊗^𝐋_{𝒪_W} Lq^*M)`,

is the adjoint transpose of a single map under `L(p ≫ a)^* ⊣ R(p ≫ a)_*`.  The first proof of
Tag 0FLQ instead exhibits a chain of three comparisons, the projection formula for `a`, the
base-change map for the square, and the projection formula for `p`, and asserts without
verification that their composite is the Künneth map.  That verification is what is proved here,
at the level of abstract adjunctions where it lives: transposition under a composite of two
adjunctions turns the two-sided counit map into exactly that chain.

## Main definitions

* `DCAG.Cohomology.DerivedKunneth.adjunctionTensorMapRight`: the projection-formula map
  `A(H, R G) ⟶ R (B(L H, G))` of an adjunction `L ⊣ R` with the tensor factors in the order
  opposite to `CategoryTheory.adjunctionTensorMap`, so that no
  braiding of the two tensor products is needed to compose the two projection formulas.

## Main results

* `DCAG.Cohomology.DerivedKunneth.homEquiv_comp_bitensor_eq`: for adjunctions `L₁ ⊣ R₁` and
  `L₂ ⊣ R₂`, successive transposition of the two-sided counit map equals the composite of the
  projection-formula map of `L₁ ⊣ R₁`, the transpose of the second leg, and the opposite-order
  projection-formula map of `L₂ ⊣ R₂`.

## Implementation notes

*Why the comparisons are hypotheses here.*  The quasi-compactness, quasi-separatedness,
Tor-independence and quasi-coherence hypotheses of the source enter its first proof only through
Lemma 36.22.1 (Tag 08EU) and Lemma 36.22.5 (Tag 08IB).  At the generality of this file, an
arbitrary commuting square of ringed spaces, those lemmas do not apply (for a square that is not
cartesian the base change of Tag 08IB is false), so the three comparisons are explicit
hypotheses `hproj₁`, `hproj₂` and `hbase`, alongside the monoidality coherence `hcoh`.  What is
proved is the step the source states and omits: that the composite of those three comparisons is
the Künneth map of Tag 0FLP.  The coherence `hcoh` is proved in general by
`DCAG.Cohomology.DerivedKunneth.pullbackTensorComparisonComp`, and the three comparisons are
discharged at a cartesian square of schemes from the proved Tags 08EU and 08IB in
`StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/`.

*Where the content lives.*  That identification is a fact about a composite of two adjunctions
and two monoidality comparisons, with no sheaf or derived-category input, so it is proved at that
level of generality in `homEquiv_comp_bitensor_eq`; the geometric statements are single
applications of it.  The opposite-order projection formula `adjunctionTensorMapRight` is what
makes the chain composable without a braiding of the derived tensor product.

*The factorizations are data.*  As in `DCAG.Cohomology.DerivedKunneth.kunnethMap`, the two
projections and the square are taken as data rather than as a fibre product; `f` is specialized
to `p ≫ a`, which is the source's situation and removes the transport along `hp`.

## References

* [Stacks Project, Tag 0FLQ](https://stacks.math.columbia.edu/tag/0FLQ)
* [Stacks Project, Tag 0FLP](https://stacks.math.columbia.edu/tag/0FLP)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 0G7V](https://stacks.math.columbia.edu/tag/0G7V)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite
open DCAG.Cohomology.DerivedProjectionFormula
open DCAG.DerivedPullback.Composition
open scoped CategoryTheory.Prod

universe u

namespace DCAG.Cohomology.DerivedKunneth

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- The projection-formula map `A(H, R G) ⟶ R (B(L H, G))` of an adjunction `L ⊣ R` equipped
with bifunctors `A` on the source, `B` on the target and a monoidality comparison
`α : A ⋙ L ⟶ (L × L) ⋙ B`: the adjoint transpose of `α` followed by the counit in the *second*
tensor factor.  It is `CategoryTheory.adjunctionTensorMap` with the
two factors interchanged. -/
def adjunctionTensorMapRight {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B) (H : C) (G : D) :
    A.obj (H, R.obj G) ⟶ R.obj (B.obj (L.obj H, G)) :=
  adj.homEquiv _ _ (α.app (H, R.obj G) ≫ B.map (𝟙 (L.obj H) ×ₘ adj.counit.app G))

variable {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D}

/-- **The chain of three comparisons is the transpose of the two-sided counit map.**

For adjunctions `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂`, bifunctors `TA`, `TD`, `TE` on the three
categories with monoidality comparisons `α₁` for `L₁` and `α₂` for `L₂`, an object `K` of the
middle category, an object `N` of the first, an object `G` of the last and a morphism
`v : L₂(L₁N) ⟶ G`, successive transposition under `adj₂` and then `adj₁` of

`L₂(α₁) ≫ α₂ ≫ (L₂(ε₁) ⊗ v)`

is the composite of the projection-formula map of `adj₁` at `(K, N)`, the transpose of `v` in
the second tensor factor, and the opposite-order projection-formula map of `adj₂` at `(K, G)`.
This is the verification omitted in the first proof of Tag 0FLQ. -/
theorem homEquiv_comp_bitensor_eq (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (TA : C × C ⥤ C) (TD : D × D ⥤ D) (TE : E × E ⥤ E)
    (α₁ : TA ⋙ L₁ ⟶ L₁.prod L₁ ⋙ TD) (α₂ : TD ⋙ L₂ ⟶ L₂.prod L₂ ⋙ TE)
    (K : D) (N : C) (G : E) (v : L₂.obj (L₁.obj N) ⟶ G) :
    adj₁.homEquiv (TA.obj (R₁.obj K, N)) (R₂.obj (TE.obj (L₂.obj K, G)))
        (adj₂.homEquiv (L₁.obj (TA.obj (R₁.obj K, N))) (TE.obj (L₂.obj K, G))
        (L₂.map (α₁.app (R₁.obj K, N)) ≫
          α₂.app (L₁.obj (R₁.obj K), L₁.obj N) ≫
            TE.map (L₂.map (adj₁.counit.app K) ×ₘ v))) =
      CategoryTheory.adjunctionTensorMap adj₁ TA TD α₁ K N ≫
        R₁.map (TD.map (𝟙 K ×ₘ adj₂.homEquiv _ _ v)) ≫
          R₁.map (adjunctionTensorMapRight adj₂ TD TE α₂ K G) := by
  -- The inner transposition is the last two legs of the chain.
  have key : adj₂.homEquiv ((L₁.prod L₁ ⋙ TD).obj (R₁.obj K, N))
        (TE.obj (L₂.obj K, G))
        (α₂.app (L₁.obj (R₁.obj K), L₁.obj N) ≫
          TE.map (L₂.map (adj₁.counit.app K) ×ₘ v)) =
      TD.map (adj₁.counit.app K ×ₘ 𝟙 (L₁.obj N)) ≫
        TD.map (𝟙 K ×ₘ adj₂.homEquiv (L₁.obj N) G v) ≫
          adjunctionTensorMapRight adj₂ TD TE α₂ K G := by
    rw [adjunctionTensorMapRight, ← Category.assoc, ← Functor.map_comp,
      ← Adjunction.homEquiv_naturality_left]
    congr 1
    have hprod : ((adj₁.counit.app K ×ₘ 𝟙 (L₁.obj N)) ≫
        (𝟙 K ×ₘ adj₂.homEquiv (L₁.obj N) G v)) =
        (adj₁.counit.app K ×ₘ adj₂.homEquiv (L₁.obj N) G v) := by
      simp
    rw [hprod]
    have hnat := α₂.naturality (adj₁.counit.app K ×ₘ adj₂.homEquiv (L₁.obj N) G v)
    simp only [Functor.comp_map, Functor.prod_map, Functor.comp_obj, Functor.id_obj] at hnat
    rw [← Category.assoc, hnat, Category.assoc, ← Functor.map_comp]
    congr 2
    refine CategoryTheory.Prod.hom_ext (by simp) ?_
    have hcounit := (adj₂.homEquiv (L₁.obj N) G).symm_apply_apply v
    rw [Adjunction.homEquiv_counit] at hcounit
    exact hcounit.symm
  rw [Adjunction.homEquiv_naturality_left, key]
  conv_rhs => rw [CategoryTheory.adjunctionTensorMap,
    ← Category.assoc, ← Adjunction.homEquiv_naturality_right,
    ← Adjunction.homEquiv_naturality_right]
  congr 1
  simp only [Category.assoc]

end DCAG.Cohomology.DerivedKunneth

end
