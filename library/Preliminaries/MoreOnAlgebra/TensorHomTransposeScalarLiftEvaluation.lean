/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorHomTransposeScalarLiftEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ChangeOfRingsTranspose
public import Preliminaries.MoreOnAlgebra.TensorHomTransposeScalarLift

/-!
# The change-of-rings map of [stacks 0E1W] as the transpose of a restricted evaluation

## Main results

* `DCAG.DerivedHom.BaseChange.Q_map_homComplexChangeOfRingsMap_scalarLift_evaluation` -- the
  localized [stacks 0E1W] chain map as the [stacks 0A63] transpose of a restricted
  evaluation, with no occurrence of
  `CochainComplex.ExtendScalars.extendScalarsMonoidalIso` at an internal-Hom argument.

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory DCAG.DerivedHom
open CochainComplex.DerivedTensor
open CochainComplex.ExtendScalars

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Dualizing.extendScalarsAdditiveOfRingHom

universe uR uA uM

namespace DCAG.DerivedHom.BaseChange

/-- The localized [stacks 0E1W] chain map as the [stacks 0A63] transpose of a restricted
evaluation. -/
theorem Q_map_homComplexChangeOfRingsMap_scalarLift_evaluation
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
    (L : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (hL : IsKFlat.{uR, max uR uA uM} L) :
    let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
      (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
    let K₀ := ((ModuleCat.restrictScalars.{max uR uA uM}
        (ULift.ringEquiv : ULift.{max uR uA uM} R ≃+* R).toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L
    ∀ (J : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ)
      (I : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} R)) ℤ)
      [I.IsKInjective]
      (q : (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
        f').obj J ⟶ I),
    let EK := (CochainComplex.extendScalarsLarge.{max uR uA uM, max uR uA uM,
      max uR uA uM} f').obj K₀
    let Z := CochainComplex.HomComplexR (ULift.{max uR uA uM} A) EK J
    let P := (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM}
      f').obj Z
    let W := (𝟙 P ⊗ₘ ((ModuleCat.extendRestrictScalarsAdj.{max uR uA uM} f').mapHomologicalComplex
          (ComplexShape.up ℤ)).unit.app K₀) ≫
      restrictScalarsLaxTensor f' Z EK ≫
        (CochainComplex.restrictScalarsLarge.{max uR uA uM, max uR uA uM, max uR uA uM} f').map
            (DCAG.HomComplex.MonoidalClosed.evaluation EK J) ≫ q
    DerivedCategory.Q.map
          (DCAG.DerivedHom.BaseChange.homComplexChangeOfRingsMap f' K₀ J I q) =
      (DerivedInternalHom.Model.homEquiv (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj K₀)
            (DerivedCategory.Q.obj I)).symm
          (((DerivedInternalHom.Model.adjunction (ULift.{max uR uA uM} R)).tensorIso P K₀
              (kFlat_scalarLift.{uR, max uR uA uM} R L hL)).hom ≫
            DerivedCategory.Q.map W) ≫
        ((DerivedInternalHom.Model.adjunction (ULift.{max uR uA uM} R)).homIso K₀ I).hom := by
  intro f' K₀ J I hI q EK Z P W
  refine (Q_map_homComplexChangeOfRingsMap_scalarLift.{uR, uA, uM} f L hL J I q).trans ?_
  exact congrArg
    (fun z ↦ (DerivedInternalHom.Model.homEquiv (DerivedCategory.Q.obj P)
          (DerivedCategory.Q.obj K₀) (DerivedCategory.Q.obj I)).symm
        (((DerivedInternalHom.Model.adjunction (ULift.{max uR uA uM} R)).tensorIso P K₀
            (kFlat_scalarLift.{uR, max uR uA uM} R L hL)).hom ≫ DerivedCategory.Q.map z) ≫
      ((DerivedInternalHom.Model.adjunction (ULift.{max uR uA uM} R)).homIso K₀ I).hom)
    (DCAG.DerivedHom.BaseChangeIso.homEquiv_monoidalIso_inv_uncurry_counit_comp f' K₀ J q)

end DCAG.DerivedHom.BaseChange
