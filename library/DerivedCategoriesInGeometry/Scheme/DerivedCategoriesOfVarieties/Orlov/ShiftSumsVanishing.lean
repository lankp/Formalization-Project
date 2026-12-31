/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/BoxHomVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.InternalHom.DerivedBoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.BoxSingle
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.PullbackTwistShiftSums
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDual

/-!
# Vanishing of morphisms into finite sums of shifts, and lower bounds of derived tensor products

## Main definitions

* `AlgebraicGeometry.subsingletonHomProp`: the objects `Z` without nonzero morphisms `A ⟶ Z`.

## Main results

* `AlgebraicGeometry.subsingleton_hom_of_shiftSums`: `Hom(A, -)` vanishes on `smd(add(B[a, b]))`
  when `Hom(A[p], B)` vanishes for `p ∈ [a, b]`.
* `AlgebraicGeometry.isGE_derivedDual_single`: the derived dual of a module in degree zero lies in
  degrees `≥ 0`.
* `AlgebraicGeometry.isGE_dtenR_single_of_isFlat`: a derived tensor product with a flat module in
  degree zero preserves `D^{≥ 0}`.

## References

* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
* [Stacks Project, Tag 0FXZ](https://stacks.math.columbia.edu/tag/0FXZ)
* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Vanishing on a closure of shifts -/

section Closure

variable {C : Type*} [Category C] (A : C)

/-- The objects `Z` with `Hom(A, Z)` a subsingleton. -/
def subsingletonHomProp : ObjectProperty C := fun Z ↦ Subsingleton (A ⟶ Z)

/-- `subsingletonHomProp A` is closed under isomorphisms. -/
instance : (subsingletonHomProp A).IsClosedUnderIsomorphisms where
  of_iso e h := @Equiv.subsingleton _ _ (Iso.homCongr (Iso.refl A) e).symm h

/-- `subsingletonHomProp A` is stable under retracts. -/
instance : (subsingletonHomProp A).IsStableUnderRetracts where
  of_retract h hY := by
    have : Subsingleton (A ⟶ _) := hY
    refine ⟨fun f g ↦ ?_⟩
    calc f = (f ≫ h.i) ≫ h.r := by simp
      _ = (g ≫ h.i) ≫ h.r := by rw [Subsingleton.elim (f ≫ h.i) (g ≫ h.i)]
      _ = g := by simp

/-- `subsingletonHomProp A` is closed under limits of shape `J`. -/
instance (J : Type*) [Category J] : (subsingletonHomProp A).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    have : ∀ j, Subsingleton (A ⟶ h.diag.obj j) := h.prop_diag_obj
    exact ⟨fun f g ↦ h.isLimit.hom_ext fun j ↦ Subsingleton.elim _ _⟩

/-- A hom-set is a subsingleton if the hom-set between isomorphic objects is. -/
private theorem subsingleton_hom_of_iso {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y')
    (h : Subsingleton (X' ⟶ Y')) : Subsingleton (X ⟶ Y) :=
  (Iso.homCongr e e').subsingleton

variable [HasShift C ℤ]

/-- `Hom(A, -)` vanishes on `smd(add(B[a, b]))` when every `Hom(A[p], B)`, `p ∈ [a, b]`,
vanishes. -/
theorem subsingleton_hom_of_shiftSums (B : C) (a b : ℤ)
    (h : ∀ p : ℤ, a ≤ p → p ≤ b → Subsingleton (A⟦p⟧ ⟶ B)) {Z : C}
    (hZ : shiftSums B a b Z) : Subsingleton (A ⟶ Z) := by
  refine ((ObjectProperty.retractClosure_le_iff (P := _) (subsingletonHomProp A)).2
    (ObjectProperty.limitsClosure_le ?_)) Z hZ
  refine iSup₂_le fun p hp Z' hZ' ↦ ?_
  obtain ⟨Y, hY, ⟨e⟩⟩ := hZ'
  obtain rfl := (ObjectProperty.singleton_iff _ _).1 hY
  have := h p hp.1 hp.2
  have : Subsingleton (A⟦p⟧ ⟶ Z'⟦p⟧) := subsingleton_hom_of_iso (Iso.refl _) e ‹_›
  exact ⟨fun f g ↦ (shiftFunctor C p).map_injective (Subsingleton.elim _ _)⟩

end Closure

/-! ### The vanishing -/

section Vanishing

attribute [local instance] CategoryTheory.Functor.flip_obj_additive
attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

open DCAG.Cohomology.PerfectComplexes (IsPerfect)

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))

/-- The derived dual of a module placed in degree zero lies in degrees `≥ 0`. -/
theorem isGE_derivedDual_single (E : X.Modules) :
    (DCAG.SheafOfModules.derivedDual X.toRingedSpace.sheaf
      ((DerivedCategory.singleFunctor X.Modules 0).obj E)).IsGE 0 := by
  have h := DCAG.SheafOfModules.isGE_derivedSheafHom X.toRingedSpace.sheaf
    ((DerivedCategory.singleFunctor X.Modules 0).obj E)
    (AlgebraicGeometry.RingedSite.derivedStructureSheaf
      (AlgebraicGeometry.RingedSpace.toRingedSite X.toRingedSpace)) 0 0
    (inferInstance : ((DerivedCategory.singleFunctor X.Modules 0).obj E).IsLE 0)
    (inferInstance : ((DerivedCategory.singleFunctor (SheafOfModules
      (DCAG.SheafOfModules.Tensor.ringSheaf
        (AlgebraicGeometry.RingedSpace.toRingedSite X.toRingedSpace).O)) 0).obj
        (SheafOfModules.unit _)).IsGE 0)
  rwa [sub_self] at h

/-- A derived tensor product with a flat module in degree zero preserves `D^{≥ 0}`. -/
theorem isGE_dtenR_single_of_isFlat (K : DerivedCategory X.Modules) (hK : K.IsGE 0)
    (N : X.Modules)
    (hN : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u, u, u} (O := X.toRingedSpace.sheaf) N) :
    (((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj K).obj
      ((DerivedCategory.singleFunctor X.Modules 0).obj N)).IsGE 0 := by
  rw [DerivedCategory.isGE_iff]
  intro i hi
  let L := DerivedCategory.Q.objPreimage K
  let e : DerivedCategory.Q.obj L ≅ K := DerivedCategory.Q.objObjPreimageIso K
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor X.Modules i).mapIso
    (((derivedTensorProductFunctor X.toRingedSpace.sheaf).mapIso e.symm).app _ ≪≫
      ((derivedTensorProductFunctor X.toRingedSpace.sheaf).obj _).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app N)))
  exact isZero_homology_tensor_single_of_isFlat X.toRingedSpace.sheaf L N hN i
    ((DerivedCategory.isZero_of_isGE K 0 i hi).of_iso
      (((DerivedCategory.homologyFunctorFactors X.Modules i).app L).symm ≪≫
        (DerivedCategory.homologyFunctor X.Modules i).mapIso e))

end Vanishing

end AlgebraicGeometry
