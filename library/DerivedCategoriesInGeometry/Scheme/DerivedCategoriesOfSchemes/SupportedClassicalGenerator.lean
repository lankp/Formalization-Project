/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/SupportedClassicalGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedPerfectGenerator
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RetractOfAPerfectObject
public import Preliminaries.DerivedCategories.CompactObjects.ClassicalGenerator
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# A perfect generator of `D_{QCoh,T}(𝒪_X)` classically generates `D_{perf,T}(𝒪_X)`

Let `X` be a quasi-compact and quasi-separated scheme and `T ⊆ X` a closed subset with `X ∖ T`
quasi-compact. Then `D_{QCoh,T}(𝒪_X)` has a perfect object `G` generating it, and any such `G` is a
classical generator of `D_{perf,T}(𝒪_X)` ([Stacks, Tag 0GEG]).

## Main definitions

* `perfectSupported`: `D_{perf,T}(𝒪_X)` as a property of the objects of `D_{QCoh,T}(𝒪_X)`.
* `supportedModelEquiv`: the comparison of `D_{QCoh,T}(𝒪_X)` at two models of the derived
  category, a triangulated equivalence.

## Main results

* `triangEnvelope_eq_perfectSupported_of_isWeakTriangulatedGenerator`: the classical generation.
* `exists_perfectSupported_isWeakTriangulatedGenerator`: the existence of a perfect generator.

## Implementation notes

The direct sums that compactness needs exist only at the locally small model of the derived
category. The statements do not depend on the model, and `supportedModelEquiv` carries them to an
arbitrary one.

## References

* [Stacks Project, Tag 0GEG](https://stacks.math.columbia.edu/tag/0GEG)
* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
* [Stacks Project, Tag 0A9B](https://stacks.math.columbia.edu/tag/0A9B)
* [Stacks Project, Tag 09SR](https://stacks.math.columbia.edu/tag/09SR)
* [Stacks Project, Tag 0GEF](https://stacks.math.columbia.edu/tag/0GEF)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty DCAG.DerivedModel
open scoped ZeroObject

universe w z u

namespace DCAG.Duality.SupportedClassicalGenerator

/-! ### `D_{QCoh,T}(𝒪_X)` does not depend on the model of the derived category -/

section Model

variable (X : Scheme.{u}) (T : Set X)
  (h₁ : HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf))
  (h₂ : HasDerivedCategory.{z} (SheafOfModules.{u} X.ringCatSheaf))

/-- Membership in `D_{QCoh,T}(𝒪_X)` is independent of the model: an object of the derived
category at one model has quasi-coherent cohomology supported on `T` exactly when its comparison
to the other model does, the comparison commuting with cohomology. -/
theorem quasiCoherentSupported_modelEquiv_functor_obj_iff
    (K : @DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) _ _ h₁) :
    @quasiCoherentSupported X T h₂ ((Perfect.derivedEquivalence h₁ h₂).functor.obj K) ↔
      @quasiCoherentSupported X T h₁ K :=
  and_congr (derivedCategoryB_modelEquiv_functor_obj_iff _ h₁ h₂ K)
    (derivedCategoryB_modelEquiv_functor_obj_iff _ h₁ h₂ K)

/-- The comparison of `D_{QCoh,T}(𝒪_X)` at two models of the derived category: the
comparison equivalence `DCAG.Perfect.derivedEquivalence` restricts to the subcategories of
complexes with quasi-coherent cohomology supported on `T`. -/
def supportedModelEquiv :
    @QuasiCoherentSupportedDerivedCategory X T h₁ ≌
      @QuasiCoherentSupportedDerivedCategory X T h₂ :=
  (Perfect.derivedEquivalence h₁ h₂).congrFullSubcategory
    (funext fun K ↦ propext (quasiCoherentSupported_modelEquiv_functor_obj_iff X T h₁ h₂ K))

/-- The functor of `supportedModelEquiv` commutes with the shift. -/
instance instCommShiftSupportedModelEquivFunctor :
    (supportedModelEquiv X T h₁ h₂).functor.CommShift ℤ :=
  inferInstanceAs (((@quasiCoherentSupported X T h₂).lift
    ((@quasiCoherentSupported X T h₁).ι ⋙ (Perfect.derivedEquivalence h₁ h₂).functor)
    fun K ↦ (quasiCoherentSupported_modelEquiv_functor_obj_iff X T h₁ h₂ K.obj).2 K.2).CommShift ℤ)

/-- The inverse of `supportedModelEquiv` commutes with the shift. -/
instance instCommShiftSupportedModelEquivInverse :
    (supportedModelEquiv X T h₁ h₂).inverse.CommShift ℤ :=
  inferInstanceAs (((@quasiCoherentSupported X T h₁).lift
    ((@quasiCoherentSupported X T h₂).ι ⋙ (Perfect.derivedEquivalence h₁ h₂).inverse)
    fun K ↦ (quasiCoherentSupported_modelEquiv_functor_obj_iff X T h₁ h₂ _).1
      ((@quasiCoherentSupported X T h₂).prop_of_iso
        ((Perfect.derivedEquivalence h₁ h₂).counitIso.app K.obj).symm K.2)).CommShift ℤ)

/-- The functor of `supportedModelEquiv` is triangulated. -/
theorem supportedModelEquiv_functor_isTriangulated :
    letI := shiftFunctor_additive h₁
    letI := shiftFunctor_additive h₂
    (supportedModelEquiv X T h₁ h₂).functor.IsTriangulated :=
  let := shiftFunctor_additive h₁
  let := shiftFunctor_additive h₂
  ObjectProperty.isTriangulated_lift _ _ _

/-- The inverse of `supportedModelEquiv` is triangulated. -/
theorem supportedModelEquiv_inverse_isTriangulated :
    letI := shiftFunctor_additive h₁
    letI := shiftFunctor_additive h₂
    (supportedModelEquiv X T h₁ h₂).inverse.IsTriangulated :=
  let := shiftFunctor_additive h₁
  let := shiftFunctor_additive h₂
  ObjectProperty.isTriangulated_lift _ _ _

/-- Perfectness is independent of the model: an object of `D_{QCoh,T}(𝒪_X)` is perfect at one
model exactly when its comparison to the other is, both being represented by the same complex. -/
theorem isPerfect_supportedModelEquiv_functor_obj_iff
    (K : @QuasiCoherentSupportedDerivedCategory X T h₁) :
    @DCAG.Cohomology.PerfectComplexes.IsPerfect X.toRingedSpace h₂
        ((supportedModelEquiv X T h₁ h₂).functor.obj K).obj ↔
      @DCAG.Cohomology.PerfectComplexes.IsPerfect X.toRingedSpace h₁ K.obj := by
  let Q₁ := @DerivedCategory.Q (SheafOfModules.{u} X.ringCatSheaf) _ _ h₁
  let e₁ : Q₁.obj (Q₁.objPreimage K.obj) ≅ K.obj := Q₁.objObjPreimageIso K.obj
  let e₂ := (modelCompQIso h₁ h₂).symm.app (Q₁.objPreimage K.obj) ≪≫
    (Perfect.derivedEquivalence h₁ h₂).functor.mapIso e₁
  exact (DCAG.Cohomology.PerfectComplexes.isPerfect_iff_of_model h₁ h₂ e₁ e₂).symm

end Model

/-! ### `D_{perf,T}(𝒪_X)` inside `D_{QCoh,T}(𝒪_X)` -/

section Perfect

variable (X : Scheme.{u}) (T : Set X)

/-- `D_{perf,T}(𝒪_X)` as a property of the objects of `D_{QCoh,T}(𝒪_X)`: the objects whose
underlying object of `D(𝒪_X)` is perfect ([Stacks, Tag 08CM]). A perfect object has
quasi-coherent cohomology, so these are exactly the perfect objects of `D(𝒪_X)` with cohomology
supported on `T`. The model of the derived category is the instance argument. -/
def perfectSupported [h : HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)] :
    ObjectProperty (QuasiCoherentSupportedDerivedCategory X T) :=
  fun K ↦ @DCAG.Cohomology.PerfectComplexes.IsPerfect X.toRingedSpace h K.obj

variable {X T}

/-- The inclusion of `D_{QCoh,T}(𝒪_X)` into `D(𝒪_X)`, at the locally small model. -/
private abbrev ιT := (quasiCoherentSupported.{u, u} X T).ι

/-- `D_{perf,T}(𝒪_X)` is stable under the shifts `K ↦ K⟦n⟧`. -/
theorem perfectSupported_shift {K : QuasiCoherentSupportedDerivedCategory.{u} X T}
    (hK : perfectSupported.{u} X T K) (n : ℤ) : perfectSupported.{u} X T (K⟦n⟧) :=
  DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso
    (((ιT (X := X) (T := T)).commShiftIso n).app K).symm
    (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_shift hK n)

/-- In a distinguished triangle of `D_{QCoh,T}(𝒪_X)` whose second and third objects are perfect,
the first object is perfect. -/
theorem perfectSupported_obj₁_of_distinguished
    (S : Triangle (QuasiCoherentSupportedDerivedCategory.{u} X T)) (hS : S ∈ distTriang _)
    (h₂ : perfectSupported.{u} X T S.obj₂) (h₃ : perfectSupported.{u} X T S.obj₃) :
    perfectSupported.{u} X T S.obj₁ :=
  DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₁_of_distinguished
    _ (ιT.map_distinguished S hS) h₂ h₃

/-- In a distinguished triangle of `D_{QCoh,T}(𝒪_X)` whose first and third objects are perfect,
the second object is perfect. -/
theorem perfectSupported_obj₂_of_distinguished
    (S : Triangle (QuasiCoherentSupportedDerivedCategory.{u} X T)) (hS : S ∈ distTriang _)
    (h₁ : perfectSupported.{u} X T S.obj₁) (h₃ : perfectSupported.{u} X T S.obj₃) :
    perfectSupported.{u} X T S.obj₂ :=
  DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₂_of_distinguished
    _ (ιT.map_distinguished S hS) h₁ h₃

/-- In a distinguished triangle of `D_{QCoh,T}(𝒪_X)` whose first and second objects are perfect,
the third object is perfect. -/
theorem perfectSupported_obj₃_of_distinguished
    (S : Triangle (QuasiCoherentSupportedDerivedCategory.{u} X T)) (hS : S ∈ distTriang _)
    (h₁ : perfectSupported.{u} X T S.obj₁) (h₂ : perfectSupported.{u} X T S.obj₂) :
    perfectSupported.{u} X T S.obj₃ :=
  DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₃_of_distinguished
    _ (ιT.map_distinguished S hS) h₁ h₂

/-- The direct sum `K ⊞ L` of two perfect objects of `D_{QCoh,T}(𝒪_X)` is perfect. -/
theorem perfectSupported_biprod (K L : QuasiCoherentSupportedDerivedCategory.{u} X T)
    (hK : perfectSupported.{u} X T K) (hL : perfectSupported.{u} X T L) :
    perfectSupported.{u} X T (K ⊞ L) :=
  perfectSupported_obj₂_of_distinguished (binaryBiproductTriangle K L)
    (binaryBiproductTriangle_distinguished K L) hK hL

/-- A retract of a perfect object of `D_{QCoh,T}(𝒪_X)` is perfect. -/
theorem perfectSupported_of_retract {A B : QuasiCoherentSupportedDerivedCategory.{u} X T}
    (r : Retract A B) (hB : perfectSupported.{u} X T B) : perfectSupported.{u} X T A := by
  have hir : (ιT (X := X) (T := T)).map r.i ≫ (ιT (X := X) (T := T)).map r.r = 𝟙 A.obj := by
    rw [← Functor.map_comp, r.retract]
    exact (ιT (X := X) (T := T)).map_id A
  exact DCAG.Cohomology.PerfectDirectSummands.isPerfect_of_retract _ _ hir hB

/-- If `K ⊞ L` is a perfect object of `D_{QCoh,T}(𝒪_X)`, then so are `K` and `L`. -/
theorem perfectSupported_of_biprod (K L : QuasiCoherentSupportedDerivedCategory.{u} X T)
    (h : perfectSupported.{u} X T (K ⊞ L)) :
    perfectSupported.{u} X T K ∧ perfectSupported.{u} X T L :=
  ⟨perfectSupported_of_retract
      { i := biprod.inl, r := biprod.fst, retract := biprod.inl_fst } h,
    perfectSupported_of_retract
      { i := biprod.inr, r := biprod.snd, retract := biprod.inr_snd } h⟩

end Perfect

/-! ### The classical generator at the locally small model -/

section LocallySmall

variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] (T : Set X)

/-- For `X` quasi-compact and quasi-separated and any subset `T`, a perfect object of
`D_{QCoh,T}(𝒪_X)` is compact there. -/
theorem isCompactObject_of_isPerfect_quasiCoherentSupported
    (K : QuasiCoherentSupportedDerivedCategory.{u} X T)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K.obj) :
    IsCompactObject.{u} K :=
  DCAG.Duality.SupportedGeneration.isCompactObject_quasiCoherentSupported_of_isCompactObject
    X T K (DCAG.Duality.QcqsPerfect.isCompactObject_of_isPerfect X _ hK)

/-- A perfect weak generator `G` of `D_{QCoh,T}(𝒪_X)` has triangulated envelope `D_{perf,T}(𝒪_X)`,
at the locally small model. -/
theorem triangEnvelope_eq_perfectSupported_of_isWeakTriangulatedGenerator_locallySmall
    (G : QuasiCoherentSupportedDerivedCategory.{u} X T) (hG : perfectSupported.{u} X T G)
    (hgen : (ObjectProperty.singleton G).IsWeakTriangulatedGenerator) :
    (ObjectProperty.singleton G).triangEnvelope = perfectSupported.{u} X T :=
  have := DCAG.Duality.Supported.hasCoproducts_quasiCoherentSupportedDerivedCategory X T
  have : IsCompactObject.{u} G := isCompactObject_of_isPerfect_quasiCoherentSupported X T G hG
  ObjectProperty.triangEnvelope_eq_of_le_isCompactObject_of_isWeakTriangulatedGenerator G
    (perfectSupported.{u} X T) perfectSupported_biprod
    (fun S hS ↦ perfectSupported_obj₁_of_distinguished S hS)
    (fun S hS ↦ perfectSupported_obj₂_of_distinguished S hS)
    (fun S hS ↦ perfectSupported_obj₃_of_distinguished S hS)
    perfectSupported_of_biprod (fun n ↦ perfectSupported_shift hG n)
    (isCompactObject_of_isPerfect_quasiCoherentSupported X T) hgen

end LocallySmall

/-! ### At an arbitrary model -/

section AnyModel

variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] (T : Set X)
  [h : HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]

/-- Let `G` be a perfect object of `D_{QCoh,T}(𝒪_X)` which generates it. Then `G` is a classical
generator of `D_{perf,T}(𝒪_X)`: the smallest strictly full, saturated, triangulated subcategory of
`D_{QCoh,T}(𝒪_X)` containing `G` is the subcategory of perfect objects ([Stacks, Tag 0GEG]). -/
@[stacks 0GEG "the classical generation"]
theorem triangEnvelope_eq_perfectSupported_of_isWeakTriangulatedGenerator
    (G : QuasiCoherentSupportedDerivedCategory X T) (hG : perfectSupported X T G)
    (hgen : (ObjectProperty.singleton G).IsWeakTriangulatedGenerator) :
    (ObjectProperty.singleton G).triangEnvelope = perfectSupported X T := by
  let s := SheafOfModules.hasDerivedCategory X.ringCatSheaf
  let e := supportedModelEquiv X T h s
  let := shiftFunctor_additive h
  have := supportedModelEquiv_functor_isTriangulated X T h s
  have := supportedModelEquiv_inverse_isTriangulated X T h s
  have hcore := triangEnvelope_eq_perfectSupported_of_isWeakTriangulatedGenerator_locallySmall X T
    (e.functor.obj G) ((isPerfect_supportedModelEquiv_functor_obj_iff X T h s G).2 hG)
    (isWeakTriangulatedGenerator_obj_of_equivalence e G hgen)
  ext K
  rw [← DCAG.Perfect.triangEnvelope_map_iff e G K, hcore]
  exact isPerfect_supportedModelEquiv_functor_obj_iff X T h s K

/-- For `T` closed with quasi-compact complement, `D_{QCoh,T}(𝒪_X)` has a perfect object which
generates it, at every model of the derived category. -/
theorem exists_perfectSupported_isWeakTriangulatedGenerator (hT : IsClosed T)
    (hTc : IsCompact (Tᶜ : Set X)) :
    ∃ G : QuasiCoherentSupportedDerivedCategory X T,
      perfectSupported X T G ∧ (ObjectProperty.singleton G).IsWeakTriangulatedGenerator := by
  obtain ⟨G₀, hG₀, -, hgen₀⟩ :=
    DCAG.Duality.SupportedGeneration.exists_isPerfect_isWeakTriangulatedGenerator
      X T hT hTc
  let s := SheafOfModules.hasDerivedCategory X.ringCatSheaf
  let := shiftFunctor_additive h
  have := supportedModelEquiv_functor_isTriangulated X T s h
  exact ⟨_, (isPerfect_supportedModelEquiv_functor_obj_iff X T s h G₀).2 hG₀,
    isWeakTriangulatedGenerator_obj_of_equivalence (supportedModelEquiv X T s h) G₀ hgen₀⟩

end AnyModel

end DCAG.Duality.SupportedClassicalGenerator
