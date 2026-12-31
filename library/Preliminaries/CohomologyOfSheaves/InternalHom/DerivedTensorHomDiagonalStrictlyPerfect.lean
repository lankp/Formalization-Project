/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonalStrictlyPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorHomDiagonalModels
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeStrictlyPerfect

/-!
# The morphism `K ⊗^L RSheafHom(M, L) ⟶ RSheafHom(M, K ⊗^L L)` for a strictly perfect complex

## Main results

* `AlgebraicGeometry.RingedSite.isIso_derivedTensorHomDiagonal_of_isFiniteFreeSummand`: on a ringed
  site, the canonical morphism is an isomorphism if `M` is represented by a strictly perfect
  complex.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-- Let `M` be represented by a complex with finitely many nonzero terms, all direct summands of
finite free modules. Then the canonical morphism `K ⊗^L RSheafHom(M, L) ⟶ RSheafHom(M, K ⊗^L L)` is
an isomorphism for all `K` and `L`. -/
theorem isIso_derivedTensorHomDiagonal_of_isFiniteFreeSummand
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {N : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (eN : DerivedCategory.Q.obj N ≅ M)
    (hNbdd : {i : ℤ | ¬ IsZero (N.X i)}.Finite)
    (hNterm : ∀ i, IsFiniteFreeSummand X (N.X i)) :
    IsIso (derivedTensorHomDiagonal X K L M) := by
  have hqI : IsIso (DerivedCategory.Q.map ((kInjectiveAugmentation X).app
      (tensorTotal X (kFlatModel X K) (kInjectiveModel X L)))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  exact (isIso_derivedTensorHomDiagonal_iff_quasiIso_tensorHomInterchange_of_isFiniteFreeSummand
    X K L M (isKFlat_kFlatModel X K) (kFlatModelIso X K) (kInjectiveModelIso X L) eN
    ((kInjectiveAugmentation X).app _) hqI hNbdd hNterm).2
    (tensorHomInterchange_quasiIso_of_isFiniteFreeSummand X _ _ N hNbdd hNterm)

end AlgebraicGeometry.RingedSite

end
