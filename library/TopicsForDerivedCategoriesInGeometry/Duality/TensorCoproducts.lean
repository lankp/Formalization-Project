/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoproductQuasicoherent
public import TopicsForDerivedCategoriesInGeometry.Duality.Sigma
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.ProjectiveCoproducts

/-!
# The derived tensor product with a fixed object

For an object `G` of `D_qc(X)`, the functor `- ⊗^L G : D_qc(X) ⥤ D_qc(X)` is exact and respects
coproducts.

## Main results

* `DCAG.Duality.isTriangulated_tensorQcBi_flip_obj`
* `DCAG.Duality.preservesCoproducts_tensorQcBi_flip_obj`
* `DCAG.Duality.preservesCoproducts_pullQc_tensorQcBi_pullQc`

## References

* [Stacks, Tag 08F3]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `- ⊗^L G : D_qc(X) ⥤ D_qc(X)` is exact (AxiomMath's `liftBifunctor_isTriangulatedLeft`, for
the restriction of the derived tensor product). -/
theorem isTriangulated_tensorQcBi_flip_obj (X : AlgebraicSpaces B S hS)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    ((quasicoherentDerivedTensor B S hS X).flip.obj G).IsTriangulated :=
  CategoryTheory.Pretriangulated.K0.liftBifunctor_isTriangulatedLeft (QcohDerived B S hS X)
    (smallEtaleDerivedTensor B S hS X)
    (fun K L hK hL ↦ qcohDerived_smallEtaleDerivedTensor X K L hK hL)
    (smallEtaleDerivedTensorProduct B S hS X).commShift_left
    (smallEtaleDerivedTensorProduct B S hS X).exact_left G

/-- `- ⊗^L G : D_qc(X) ⥤ D_qc(X)` respects coproducts: it does on `D(𝒪_X)`, and `D_qc(X)` is
closed under coproducts there (Stacks 08F3). -/
theorem preservesCoproducts_tensorQcBi_flip_obj (X : AlgebraicSpaces B S hS)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (J : Type u) :
    PreservesColimitsOfShape (Discrete J) ((quasicoherentDerivedTensor B S hS X).flip.obj G) := by
  have : HasColimitsOfShape (Discrete J) (DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)) :=
    hasCoproducts_derivedCategory_modules B S hS X J
  have := isClosedUnderColimitsOfShape_qcohDerived B S hS X J
  have := isGrothendieckAbelian_modules_ringUniverse B S hS X.1 X.2
  have : PreservesColimitsOfShape (Discrete J)
      ((smallEtaleDerivedTensor B S hS X).flip.obj G.obj) :=
    DCAG.SheafOfModules.DerivedTensorProduct.preservesColimitsOfShape_tensor_flip_obj _ _ J
  have : PreservesColimitsOfShape (Discrete J)
      ((quasicoherentDerivedTensor B S hS X).flip.obj G ⋙ (QcohDerived B S hS X).ι) :=
    preservesColimitsOfShape_of_natIso
      (CategoryTheory.Pretriangulated.K0.liftBifunctorFlipObjCompιIso (QcohDerived B S hS X)
        (smallEtaleDerivedTensor B S hS X)
        (fun K L hK hL ↦ qcohDerived_smallEtaleDerivedTensor X K L hK hL) G).symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (QcohDerived B S hS X).ι

/-- `Lk^*(Lg^*(-) ⊗^L G) : D_qc(Z) ⥤ D_qc(V)` respects coproducts, for quasi-compact quasi-separated
morphisms `k : V ⟶ X` and `g : X ⟶ Z`. -/
theorem preservesCoproducts_pullQc_tensorQcBi_pullQc {V X Z : AlgebraicSpaces B S hS} (g : X ⟶ Z)
    (hgqc : IsQuasiCompact B S hS g.hom) (hgqs : IsQuasiSeparated B S hS g.hom) (k : V ⟶ X)
    (hkqc : IsQuasiCompact B S hS k.hom) (hkqs : IsQuasiSeparated B S hS k.hom)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (J : Type u) :
    PreservesColimitsOfShape (Discrete J)
      ((quasicoherentDerivedModulePullback g ⋙ (quasicoherentDerivedTensor B S hS X).flip.obj G) ⋙
        quasicoherentDerivedModulePullback k) := by
  have : PreservesColimitsOfShape (Discrete J) (quasicoherentDerivedModulePullback g) :=
    preservesCoproducts_pullQc g hgqc hgqs J
  have : PreservesColimitsOfShape (Discrete J) (quasicoherentDerivedModulePullback k) :=
    preservesCoproducts_pullQc k hkqc hkqs J
  have := preservesCoproducts_tensorQcBi_flip_obj X G J
  infer_instance

end DCAG.Duality
