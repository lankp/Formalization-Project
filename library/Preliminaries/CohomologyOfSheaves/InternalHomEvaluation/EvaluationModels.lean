/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHomEvaluation/EvaluationModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.CohomologyOnSites.Slice.QuasiIsomorphismLocality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexCompositionComparison

/-!
# When derived evaluation on a ringed site is invertible

Let `X` be a ringed site and let `K`, `L`, `M` be objects of `D(O)`. The evaluation morphism of
Stacks 0A97

`RSheafHom(L, M) ⊗^L_O K ⟶ RSheafHom(RSheafHom(K, L), M)`

is, on a K-flat representative `A` of `K` and K-injective representatives `B` and `C` of `L` and
`M`, the class of the evaluation morphism of internal Hom complexes of Stacks 0A92, conjugated by
the two comparisons identifying its source and its target with classes of complexes
(`AlgebraicGeometry.RingedSite.derivedEvaluation_model`). Conjugating by isomorphisms does not
change invertibility, so the derived morphism is invertible exactly when that one morphism of
complexes is a quasi-isomorphism — a condition on cohomology sheaves with no derived category
left in it, and therefore one that is **local on the site**.

The local step that this makes possible — invertibility of derived evaluation checked over the
members of a covering through quasi-isomorphy of the evaluation morphism of complexes — is
`AlgebraicGeometry.RingedSite.isIso_derivedSheafHomEvaluation_of_coversTop` of
`Preliminaries.CohomologyOnSites.InternalHom.EvaluationLocality`.

## Implementation notes

The statements are the ringed-*space* ones of
`StacksFrontier.Topology.Sheaves.Cohomology.InternalHomEvaluation.EvaluationCriteria` with the
ringed space replaced by an arbitrary ringed site and the canonical derived tensor product and
derived internal Hom replaced by arbitrary data `T` and `Hd`. That generality is what the local
step of Stacks 0G40 needs: the criterion has to be applied on the slice site `X.over U`, which is
a ringed site and not a ringed space, and the ringed-space form does not reach it. The
ringed-space declarations are kept, as the one-line instantiations of these at
`DCAG.SheafOfModules.ringedSite`.

The transport along isomorphisms of the three objects needs a single application of the
three-variable functoriality `derivedSheafHomEvaluation_natural`, rather than one per variable,
because evaluation is a natural transformation of trifunctors. The intermediate object is
contravariant on both sides, so its isomorphism enters through its inverse.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u d

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]
  [HasDerivedCategory.{d}
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O))]
  (T : DCAG.SheafOfModules.DerivedTensorProduct.{u, u, u, d} X)
  (Hd : DerivedInternalHom.{u, d} X)

omit [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)] in
/-- **The morphism induced on derived internal Homs by an isomorphism in each variable is an
isomorphism**, with inverse the morphism induced by the two inverses, for a derived internal Hom
datum at an arbitrary universe of morphisms. -/
theorem isIso_derivedSheafHomMap_of_isIso
    {A A' B B' : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
    (a : A' ⟶ A) (b : B ⟶ B') [IsIso a] [IsIso b] :
    IsIso (derivedSheafHomMap X Hd a b) := by
  refine ⟨⟨derivedSheafHomMap X Hd (inv a) (inv b), ?_, ?_⟩⟩
  · refine Eq.trans (derivedSheafHomMap_comp X Hd a b (inv a) (inv b)) ?_
    rw [IsIso.inv_hom_id, IsIso.hom_inv_id]
    exact derivedSheafHomMap_id X Hd A B
  · refine Eq.trans (derivedSheafHomMap_comp X Hd (inv a) (inv b) a b) ?_
    rw [IsIso.hom_inv_id, IsIso.inv_hom_id]
    exact derivedSheafHomMap_id X Hd A' B'

end AlgebraicGeometry.RingedSite

end
