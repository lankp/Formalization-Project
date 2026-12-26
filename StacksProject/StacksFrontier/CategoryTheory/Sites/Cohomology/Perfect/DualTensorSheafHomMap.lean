/-
This file is part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316,
released under Apache 2.0 license as described in the file LICENSE.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.DualTensorSheafHom

/-!
# The canonical map of Stacks 08JD as a transformation of bifunctors

For a ringed site `(C, O)` and objects `K, M` of `D(O)`, the canonical map
`M ⊗^L_O K^∨ ⟶ RSheafHom_O(K, M)` of Stacks 08JD,
`AlgebraicGeometry.RingedSite.derivedTensorDualToSheafHom` at the canonical derived tensor
product, assembled into a transformation of bifunctors: it is natural in `M` and contravariantly
natural in `K`. Its component at a perfect `K` is invertible by
`AlgebraicGeometry.RingedSite.isIso_derivedTensorDualToSheafHom_of_isPerfect` (the third
assertion of Stacks 08JJ).

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomTrans`: the canonical map of
  Stacks 08JD as a transformation of bifunctors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.SheafOfModules.Tensor (sheafTensor)
open Stacks.Cohomology.ModuleSections

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [(sheafTensor.{u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]

/-- **The canonical map of Stacks 08JD as a transformation of bifunctors**, natural in the
dualized object `K` (contravariantly) and in `M`: `M ⊗^L_O K^∨ ⟶ RSheafHom_O(K, M)`. Its
components are `derivedTensorDualToSheafHom` at the canonical derived tensor product. -/
def derivedDualTensorSheafHomTrans :
    (derivedSheafHomBifunctor X).flip.obj (derivedStructureSheaf X) ⋙
        (Stacks.SheafOfModules.derivedTensorProductFunctor X).flip ⟶
      derivedSheafHomBifunctor X where
  app K :=
    { app M := derivedTensorDualToSheafHom X
        (Stacks.SheafOfModules.canonicalDerivedTensorProduct X) K.unop M
      naturality _ _ f := derivedTensorDualToSheafHom_naturality X
        (Stacks.SheafOfModules.canonicalDerivedTensorProduct X) K.unop f }
  naturality _ _ g := by
    ext M
    exact derivedTensorDualToSheafHom_naturality_source X
      (Stacks.SheafOfModules.canonicalDerivedTensorProduct X) g.unop M

omit [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
  [∀ V : X.C, (X.J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The components of `derivedDualTensorSheafHomTrans` are the canonical maps of Stacks 08JD. -/
@[simp]
lemma derivedDualTensorSheafHomTrans_app_app
    (K : (DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O)))ᵒᵖ)
    (M : DerivedCategory (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf X.O))) :
    ((derivedDualTensorSheafHomTrans X).app K).app M =
      derivedTensorDualToSheafHom X (Stacks.SheafOfModules.canonicalDerivedTensorProduct X)
        K.unop M :=
  rfl

end AlgebraicGeometry.RingedSite

end
