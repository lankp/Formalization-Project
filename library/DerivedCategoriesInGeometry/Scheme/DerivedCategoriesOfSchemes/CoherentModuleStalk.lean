/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalkPseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Splitting
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.GenericFreeNeighbourhood
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport

/-!
# The stalk of a coherent module

## Main results

* `DCAG.AlgebraicGeometry.DerivedStalk.module_finite_stalkFunctor_obj_of_isCoherent`: the stalk of a
  coherent module on a scheme is a finite module over the stalk of the structure sheaf.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.DerivedStalk

/-- The stalk at `x` of a coherent `𝒪_X`-module is finite over the stalk at `x` of `𝒪_X` as a sheaf
of rings. -/
theorem module_finite_stalkFunctor_obj_of_isCoherent (X : Scheme.{u})
    (F : SheafOfModules.{u} X.ringCatSheaf) (hF : F.IsCoherent) (x : X) :
    Module.Finite (ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x))
      ((SheafOfModules.stalkFunctor X.ringCatSheaf x).obj F) := by
  have : F.IsFiniteType := hF.isFiniteType
  let _ : Module (ToType (X.presheaf.stalk x))
      ((SheafOfModules.stalkFunctor X.ringCatSheaf x).obj F) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val x
  exact IrreducibleDevissage.module_finite_of_ringEquiv
    (SemilinearStalk.commStalkRingEquiv X.presheaf x)
    (fun a m ↦ SemilinearStalk.comm_smul_eq X.presheaf x F.val a m)
    (SheafOfModules.finite_stalk X.sheaf F x)

end DCAG.AlgebraicGeometry.DerivedStalk
