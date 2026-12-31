/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackSections/Stalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# The spectrum of a local ring of a scheme

Let `y` be a point of a scheme `Y`. The morphism `Spec 𝒪_{Y,y} ⟶ Y` factors through every open
neighbourhood `U` of `y`. On sections over `U` it is the germ map. If `U` is affine, `𝒪_{Y,y}` is
the localization of `Γ(Y, U)` at the prime of `y`.

## Main results

* `AlgebraicGeometry.fromSpecStalk_appLE_top`: the map on sections is the germ map.
* `AlgebraicGeometry.isLocalization_sections_fromSpecStalk`: the global functions on `Spec 𝒪_{Y,y}`
  are a localization of `Γ(Y, U)`.

## References

* [Stacks Project, Tag 01HX](https://stacks.math.columbia.edu/tag/01HX)
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct Opposite TopologicalSpace
open scoped ChangeOfRings

universe u

namespace AlgebraicGeometry

/-! ### The spectrum of a stalk -/

/-- **The whole of `Spec 𝒪_{Y,y}` lies over every open neighbourhood of `y`.** The range of
`Spec 𝒪_{Y,y} ⟶ Y` is the set of points specialising to `y`. -/
theorem le_preimage_fromSpecStalk_of_mem {Y : Scheme.{u}} (y : Y) (U : Y.Opens)
    (hy : y ∈ U) :
    (⊤ : (Spec (Y.presheaf.stalk y)).Opens) ≤ Y.fromSpecStalk y ⁻¹ᵁ U := by
  intro p _
  have hmem : (Y.fromSpecStalk y).base p ∈ Set.range (Y.fromSpecStalk y).base := ⟨p, rfl⟩
  rw [Scheme.range_fromSpecStalk] at hmem
  exact hmem.mem_open U.isOpen hy

/-- **The map on sections of `Spec 𝒪_{Y,y} ⟶ Y`, from an open neighbourhood of `y` to the whole of
`Spec 𝒪_{Y,y}`, is the germ map at `y`** followed by the identification of `𝒪_{Y,y}` with the
global functions on its spectrum. -/
theorem fromSpecStalk_appLE_top {Y : Scheme.{u}} (y : Y) {U : Y.Opens} (hy : y ∈ U) :
    (Y.fromSpecStalk y).appLE U ⊤ (le_preimage_fromSpecStalk_of_mem y U hy) =
      Y.presheaf.germ U y hy ≫ (Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv := by
  rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hy]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [show ((homOfLE le_top : (Y.fromSpecStalk y) ⁻¹ᵁ U ⟶ ⊤)).op ≫
      (homOfLE (le_preimage_fromSpecStalk_of_mem y U hy)).op
      = (𝟙 (op (⊤ : (Spec (Y.presheaf.stalk y)).Opens))) from Subsingleton.elim _ _]
  simp

/-- `AlgebraicGeometry.fromSpecStalk_appLE_top` read on an element. -/
theorem fromSpecStalk_appLE_top_apply {Y : Scheme.{u}} (y : Y) {U : Y.Opens} (hy : y ∈ U)
    (r : Γ(Y, U)) :
    ((Y.fromSpecStalk y).appLE U ⊤ (le_preimage_fromSpecStalk_of_mem y U hy)).hom r =
      (Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv.hom ((Y.presheaf.germ U y hy).hom r) :=
  (ConcreteCategory.congr_hom (fromSpecStalk_appLE_top y hy) r).trans
    (CommRingCat.comp_apply _ _ r)

/-- **The global functions on `Spec 𝒪_{Y,y}` are the localisation of the functions on an affine
neighbourhood of `y` at the prime of `y`.** -/
theorem isLocalization_sections_fromSpecStalk {Y : Scheme.{u}} (y : Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (hy : y ∈ U) :
    letI : Algebra Γ(Y, U) Γ(Spec (Y.presheaf.stalk y), ⊤) :=
      ((Y.fromSpecStalk y).appLE U ⊤ (le_preimage_fromSpecStalk_of_mem y U hy)).hom.toAlgebra
    IsLocalization (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      Γ(Spec (Y.presheaf.stalk y), ⊤) := by
  let : Algebra Γ(Y, U) (Y.presheaf.stalk y) := (Y.presheaf.germ U y hy).hom.toAlgebra
  let : Algebra Γ(Y, U) Γ(Spec (Y.presheaf.stalk y), ⊤) :=
    ((Y.fromSpecStalk y).appLE U ⊤ (le_preimage_fromSpecStalk_of_mem y U hy)).hom.toAlgebra
  let : IsLocalization.AtPrime (Y.presheaf.stalk y) (hU.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hU.isLocalization_stalk ⟨y, hy⟩
  exact (IsLocalization.isLocalization_iff_of_algEquiv _
    (AlgEquiv.ofRingEquiv
      (f := (Scheme.ΓSpecIso (Y.presheaf.stalk y)).symm.commRingCatIsoToRingEquiv)
      fun r ↦ (fromSpecStalk_appLE_top_apply y hy r).symm)).mp inferInstance

end AlgebraicGeometry
