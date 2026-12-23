/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.RingTheory.Finiteness.Ideal
import FourierMukai.ForStacks.RingTheory.Dualizing.DerivedLocalization
import FourierMukai.WeakApproximability.Affine.SupportedAisle
import Mathlib.Algebra.Category.ModuleCat.Descent
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology

/-!
# The Koszul cone of an element

For an element `f` of a commutative ring `A`, multiplication by `f` on `A[0]` is a morphism of
`D(A)` (`derivedMultiplication`), and its cone `K(f)` is a perfect object supported on `V(f)`
which lies in `D^{≤0}(A)`.  The support is detected after inverting `f`: an object of `D(A)`
whose derived localization at `f` vanishes has `f`-power-torsion cohomology.

## Main definitions

* `RelativeWeakApprox.Affine.derivedMultiplication`: multiplication by `f` on `A[0]`.
* `RelativeWeakApprox.Affine.KoszulConeData`, `RelativeWeakApprox.Affine.koszulConeData`: a cone
  of `derivedMultiplication A f` with its distinguished triangle.
* `RelativeWeakApprox.Affine.supportedGenerator`: `K(f)` as an object of `D_{V(f)}(A)`.

## Main results

* `RelativeWeakApprox.Affine.isSupported_koszulConeData_obj`: `K(f)` is supported on `V(f)`.
* `RelativeWeakApprox.Affine.koszulConeData_obj_mem_le_zero`: `K(f)` lies in `D^{≤0}(A)`.
* `RelativeWeakApprox.Affine.perf_supportedGenerator_obj`: `K(f)` is perfect.
-/

@[expose] public section

namespace RelativeWeakApprox.Affine

open RelativeFM
open Ideal (fg_span_singleton)
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject
open scoped ChangeOfRings

universe u₁ u₂ u v

noncomputable section

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- Multiplication by a ring element on the regular module. -/
def regularMultiplication (A : Type u₁) [CommRing A] (f : A) :
    ModuleCat.of A A ⟶ ModuleCat.of A A :=
  ModuleCat.ofHom (LinearMap.lsmul A _ f)

/-- Extension of scalars turns regular multiplication by `f` into scalar
multiplication by the image of `f`. -/
lemma extendScalars_map_regularMultiplication
    {A : Type u₁} [CommRing A] {B : Type u₂} [CommRing B]
    (φ : A →+* B) (f : A) :
    (ModuleCat.extendScalars φ).map (regularMultiplication A f) =
      φ f • 𝟙 ((ModuleCat.extendScalars φ).obj (ModuleCat.of A A)) := by
  let := φ.toAlgebra
  let : Module B (TensorProduct A B (ModuleCat.of A A)) :=
    inferInstanceAs (Module B ((ModuleCat.extendScalars φ).obj (ModuleCat.of A A)))
  apply ModuleCat.ExtendScalars.hom_ext
  intro a
  change (1 : B) ⊗ₜ[A,φ] (f * a) =
    φ f • ((1 : B) ⊗ₜ[A,φ] a)
  rw [show f * a = f • a by rfl, TensorProduct.tmul_smul,
    ← IsScalarTower.algebraMap_smul B f]
  rfl

/-- Scalar multiplication on a module by a unit is an isomorphism. -/
lemma isIso_smul_id_of_isUnit {B : Type u₂} [CommRing B]
    (N : ModuleCat.{v} B) (b : B) (hb : IsUnit b) :
    IsIso (b • 𝟙 N) := by
  have hbij : Function.Bijective (fun x : N => b • x) := hb.smul_bijective
  let : Mono (b • 𝟙 N) := (ModuleCat.mono_iff_injective _).mpr hbij.injective
  let : Epi (b • 𝟙 N) := (ModuleCat.epi_iff_surjective _).mpr hbij.surjective
  exact isIso_of_mono_of_epi _

/-- In particular, regular multiplication becomes invertible after extension
of scalars whenever its defining element becomes a unit. -/
lemma isIso_extendScalars_map_regularMultiplication
    {A : Type u₁} [CommRing A] {B : Type u₂} [CommRing B]
    (φ : A →+* B) (f : A) (hf : IsUnit (φ f)) :
    IsIso ((ModuleCat.extendScalars φ).map (regularMultiplication A f)) := by
  rw [extendScalars_map_regularMultiplication]
  exact isIso_smul_id_of_isUnit _ _ hf

/-- Multiplication by `f` on the derived regular module in degree zero. -/
noncomputable def derivedMultiplication (A : Type u) [CommRing A] (f : A) :
    ringObject A ⟶ ringObject A :=
  (DerivedCategory.singleFunctor (ModuleCat A) 0).map (regularMultiplication A f)

/-- Derived extension of scalars to `A[1/f]` makes derived multiplication by `f` an
isomorphism. -/
lemma isIso_mapDerivedCategory_derivedMultiplication (A : Type u) [CommRing A]
    (f : A) [(ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away f))).Additive]
    [PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away f)))] :
    IsIso ((ModuleCat.extendScalars (algebraMap A (Localization.Away f))).mapDerivedCategory.map
      (derivedMultiplication A f)) := by
  let F := ModuleCat.extendScalars (algebraMap A (Localization.Away f))
  let e := F.mapDerivedCategorySingleFunctor 0
  have : IsIso ((DerivedCategory.singleFunctor (ModuleCat.{u} (Localization.Away f)) 0).map
      (F.map (regularMultiplication A f))) := by
    let : IsIso (F.map (regularMultiplication A f)) :=
      isIso_extendScalars_map_regularMultiplication (algebraMap A (Localization.Away f)) f
        (IsLocalization.map_units (M := Submonoid.powers f)
          (Localization.Away f) ⟨f, 1, by simp⟩)
    infer_instance
  have heq : F.mapDerivedCategory.map
      ((DerivedCategory.singleFunctor (ModuleCat A) 0).map (regularMultiplication A f)) =
      e.hom.app (ModuleCat.of A A) ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} (Localization.Away f)) 0).map
          (F.map (regularMultiplication A f)) ≫
        e.inv.app (ModuleCat.of A A) := by
    rw [← cancel_mono (e.hom.app (ModuleCat.of A A))]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    exact e.hom.naturality (regularMultiplication A f)
  change IsIso (F.mapDerivedCategory.map
    ((DerivedCategory.singleFunctor (ModuleCat A) 0).map (regularMultiplication A f)))
  rw [heq]
  infer_instance

/-- If derived extension of scalars to `A[1/f]` kills a complex, then all of its cohomology
modules are `f`-power torsion. -/
lemma derivedPowerTorsionProperty_of_isZero_extendScalars
    (A : Type u) [CommRing A] (f : A)
    [(ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away f))).Additive]
    [PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away f)))]
    {X : AffineD A}
    (hX : IsZero
      ((ModuleCat.extendScalars (algebraMap A (Localization.Away f))).mapDerivedCategory.obj X)) :
    Dualizing.derivedPowerTorsionProperty A (Ideal.span {f}) (fg_span_singleton f) X := by
  intro n
  apply isIPowerTorsion_span_singleton_of_isZero_extendScalars f
  exact ((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.Away f)) n).map_isZero
    hX).of_iso (((ModuleCat.extendScalars
      (algebraMap A (Localization.Away f))).mapDerivedCategoryHomologyIso n).app X).symm

/-- A chosen perfect cone of multiplication by `f` on the regular module.
This is the Koszul complex of `f`, in the convention
`A[0] --f--> A[0] --> K(f) --> A[0][1]`. -/
structure KoszulConeData (A : Type u) [CommRing A] (f : A) where
  /-- The cone `K(f)`. -/
  obj : AffineD A
  /-- `K(f)` is perfect. -/
  perfect : Perf A obj
  /-- The map `A[0] ⟶ K(f)`. -/
  second : ringObject A ⟶ obj
  /-- The map `K(f) ⟶ A[1]`. -/
  third : obj ⟶ ringObject A⟦(1 : ℤ)⟧
  /-- The triangle `A[0] ⟶ A[0] ⟶ K(f) ⟶ A[1]` is distinguished. -/
  distinguished : Triangle.mk (derivedMultiplication A f) second third ∈
    distTriang (AffineD A)

/-- A chosen Koszul cone of `f`. -/
noncomputable def koszulConeData (A : Type u) [CommRing A] (f : A) : KoszulConeData A f := by
  let h := perf_exists_cone (A := A) (derivedMultiplication A f)
    (ringObject_mem_perf A) (ringObject_mem_perf A)
  exact
    { obj := h.choose
      perfect := h.choose_spec.choose
      second := h.choose_spec.choose_spec.choose
      third := h.choose_spec.choose_spec.choose_spec.choose
      distinguished := h.choose_spec.choose_spec.choose_spec.choose_spec }

/-- The Koszul cone has `f`-power-torsion cohomology: multiplication by `f`
becomes an isomorphism after localization, so its cone localizes to zero. -/
lemma isSupported_koszulConeData_obj (A : Type u) [CommRing A] (f : A) :
    Dualizing.derivedPowerTorsionProperty A (Ideal.span {f}) (fg_span_singleton f)
      (koszulConeData A f).obj := by
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away f))
  let : F.Additive := (ModuleCat.extendRestrictScalarsAdj.{u, u, u}
    (algebraMap A (Localization.Away f))).left_adjoint_additive
  let : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers f)))
  apply derivedPowerTorsionProperty_of_isZero_extendScalars A f
  apply Triangle.isZero₃_of_isIso₁ (F.mapDerivedCategory.mapTriangle.obj
    (Triangle.mk (derivedMultiplication A f) (koszulConeData A f).second
      (koszulConeData A f).third))
    (F.mapDerivedCategory.map_distinguished _ (koszulConeData A f).distinguished)
  exact isIso_mapDerivedCategory_derivedMultiplication A f

/-- The Koszul cone lies in the standard degree-zero aisle. -/
lemma koszulConeData_obj_mem_le_zero (A : Type u) [CommRing A] (f : A) :
    (AffineD.standardTStructure A).le 0 (koszulConeData A f).obj := by
  let t : TStructure (AffineD A) := DerivedCategory.TStructure.t
  let T := Triangle.mk (derivedMultiplication A f) (koszulConeData A f).second
    (koszulConeData A f).third
  have hA : t.le 0 (ringObject A) := by
    change DerivedCategory.TStructure.t.le 0 (ringObject A)
    exact (isLE_zero_ringObject A).le
  have hAshift : t.le 0 ((ringObject A)⟦(1 : ℤ)⟧) :=
    t.le_monotone (show (-1 : ℤ) ≤ 0 by omega) _
      (t.le_shift 0 1 (-1) (by omega) _ hA)
  exact (t.isLE₂ T.rotate (rot_of_distTriang _ (koszulConeData A f).distinguished) 0
    ⟨hA⟩ ⟨hAshift⟩).le

/-- The Koszul cone `K(f)` as an object of `D_{V(f)}(A)`. -/
noncomputable def supportedGenerator (A : Type u) [CommRing A] (f : A) :
    Dualizing.PowerTorsionDerivedCategory.{u, u} A (Ideal.span {f}) (fg_span_singleton f) :=
  ⟨(koszulConeData A f).obj, isSupported_koszulConeData_obj A f⟩

/-- `K(f)` is perfect. -/
lemma perf_supportedGenerator_obj (A : Type u) [CommRing A] (f : A) :
    Perf A (supportedGenerator A f).obj :=
  (koszulConeData A f).perfect

/-- `K(f)` lies in `D^{≤0}` of `D_{V(f)}(A)`. -/
lemma supportedGenerator_mem_le_zero (A : Type u) [CommRing A] (f : A) :
    (powerTorsionStandardTStructure A (Ideal.span {f})
      (fg_span_singleton f)).le 0 (supportedGenerator A f) :=
  koszulConeData_obj_mem_le_zero A f

end

end RelativeWeakApprox.Affine
