/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.AffineDerivedPullbackQuotient
public import FourierMukai.Mates.Monoidal
public import FourierMukai.RelativelyPerfect.StructureSheaf
public import FourierMukai.RelativelyQuasiPerfect.Adjoint
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.AffinePerfectSections
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.RelativeOverField
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedProperSurjective
public import StacksFrontier.AlgebraicGeometry.Spaces.SteinConnectedFibreCore
public import StacksFrontier.Homology.Perfect.LargeUniverse
public import StacksFrontier.Homology.Perfect.MinimalComplexFreeCohomology

/-!
# Relative perfectness and relative quasi-perfectness differ

Example 5.8 of [GL26] (`ex:relative_perfect_and_quasi_do_not_coincide`): for a morphism
`f : Y ⟶ X` of algebraic spaces, `f`-perfect objects need not be `f`-quasi-perfect.

* Every morphism `f : Y ⟶ Spec k` to the spectrum of a field is flat, so `𝒪_Y` is `f`-perfect.
* For a morphism `g : Spec R' ⟶ Spec R` of affine objects of the site with `R` Noetherian and
  `R'` not finite over `R`, the complex `Rg_*𝒪 = R'^~` is not perfect, so `𝒪` is not
  `g`-quasi-perfect; such a `g` is not proper.
* The affine line `𝔸¹_k ⟶ Spec k` is such a morphism.

## Main definitions

* `FourierMukai.RelativelyQuasiPerfect.affineLine`,
  `FourierMukai.RelativelyQuasiPerfect.affineLineHom`: the affine line `𝔸¹_k` over a field, as an
  algebraic space, and its structure morphism to `Spec k`.

## Main results

* `FourierMukai.RelativelyQuasiPerfect.isRelativelyPerfect_structureObj_of_fieldSpace`: `𝒪_Y` is
  `f`-perfect for every `f : Y ⟶ Spec k`.
* `FourierMukai.RelativelyQuasiPerfect.not_isQuasiPerfect_structureObj_of_not_finite`: `𝒪` is not
  `g`-quasi-perfect for `g : Spec R' ⟶ Spec R` with `R` Noetherian and `R'` not finite over `R`.
* `FourierMukai.RelativelyQuasiPerfect.not_isProperHom_representedSpaceMap_of_not_finite`: such a
  `g` is not proper.
* `FourierMukai.RelativelyQuasiPerfect.isRelativelyPerfect_and_not_isQuasiPerfect_affineLineHom`:
  Example 5.8 of [GL26], for the affine line over a field.

## References

* [GL26] Example 5.8.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  MonoidalCategory Polynomial

namespace FourierMukai.RelativelyQuasiPerfect

open FourierMukai.RelativelyPerfect

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Morphisms to the spectrum of a field -/

section FieldTarget

variable {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)
  {Y : AlgebraicSpaces B S hS} (f : Y ⟶ AlgebraicSpace.fieldSpace hS hk σ)

/-- Every morphism of algebraic spaces to the spectrum of a field is flat (AxiomMath's
`AlgebraicGeometry.Space.isFlat_toFieldSpace`). -/
theorem isFlatHom_of_fieldSpace : IsFlatHom f :=
  Space.isFlat_toFieldSpace B S hS k hk σ f

/-- **Example 5.8** (`ex:relative_perfect_and_quasi_do_not_coincide`), first assertion: for every
morphism `f : Y ⟶ Spec k` of algebraic spaces to the spectrum of a field, the structure sheaf
`𝒪_Y` is `f`-perfect.  There is no hypothesis on `Y`.

Source statement: "For example, any morphism to a field has structure sheaves being
$f$-perfect." -/
@[paper GL26 "ex:relative_perfect_and_quasi_do_not_coincide" "(1)"]
theorem isRelativelyPerfect_structureObj_of_fieldSpace :
    RelativelyPerfect.IsRelativelyPerfect f (IntegralTransform.structureObj Y) :=
  RelativelyPerfect.isRelativelyPerfect_structureObj_of_isFlatHom f (isFlatHom_of_fieldSpace hk σ f)

end FieldTarget

/-! ### A morphism of affine objects that is not finite -/

section Affine

variable {U' U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] (g₀ : U' ⟶ U)

/-- A morphism `g : Spec R' ⟶ Spec R` of affine objects of the site whose ring map `R ⟶ R'` is
not finite is not proper. -/
theorem not_isProperHom_representedSpaceMap_of_not_finite
    (h : ¬ (representedAffineCommRingCatHom B S hS g₀).hom.Finite) :
    ¬ IsProperHom (representedSpaceMap B S hS g₀) := fun hp ↦
  have hp' : IsProper ((BigFppfOver.toScheme B S hS).map g₀) :=
    isProper_toScheme_of_isProper_yoneda B S hS g₀ hp
  have : IsFinite ((BigFppfOver.toScheme B S hS).map g₀) :=
    IsFinite.iff_isProper_and_isAffineHom.2 ⟨hp', inferInstance⟩
  h (((BigFppfOver.toScheme B S hS).map g₀).finite_appTop)

/-- **The structure sheaf is not quasi-perfect relative to a non-finite morphism of affines.**
Let `g : Spec R' ⟶ Spec R` be a morphism of affine objects of the site with `R` Noetherian and
`R'` not finite over `R`.  Then `𝒪_{Spec R'}` is not `g`-quasi-perfect.  This rests on AxiomMath's
`AlgebraicGeometry.Space.isIso_representedAffineTransportUnit` and
`StacksDraft.Perfect.module_finite_homology_of_isPerfect`. -/
theorem not_isQuasiPerfect_structureObj_of_not_finite
    [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤)]
    (h : ¬ (representedAffineCommRingCatHom B S hS g₀).hom.Finite) :
    ¬ IsQuasiPerfect (representedSpaceMap B S hS g₀)
      (IntegralTransform.structureObj (Space.yonedaSpace B S hS U')) := by
  intro hq
  let g := representedSpaceMap B S hS g₀
  let R' := (ModuleCat.restrictScalars (representedAffineCommRingCatHom B S hS g₀).hom).obj
    (ModuleCat.of Γ((BigFppfOver.toScheme B S hS).obj U', ⊤)
      Γ((BigFppfOver.toScheme B S hS).obj U', ⊤))
  let N := (DerivedCategory.singleFunctor (ModuleCat _) 0).obj R'
  have h₁ : Perf (Space.yonedaSpace B S hS U)
    ((push g).obj (IntegralTransform.structureObj _)) := by
    let := Mates.monoidalD (Space.yonedaSpace B S hS U')
    exact RingedSite.IsPerfect.of_iso _ (hq.perf_push_tensorObj (perf_structureObj _))
      ((push g).mapIso (λ_ (IntegralTransform.structureObj (Space.yonedaSpace B S hS U'))))
  have h₂ := isPerfect_representedAffineDerivedSections_obj B S hS U _
    (RingedSite.IsPerfect.of_iso _ h₁ (pushforwardStructureDerivedIso B S hS g₀))
  have h₃ : StacksDraft.Perfect.IsPerfect N :=
    StacksDraft.Perfect.isPerfect_of_iso
      (asIso ((representedAffineDerivedAdjunction B S hS U).unit.app N)) h₂
  have h₄ := StacksDraft.Perfect.module_finite_homology_of_isPerfect N h₃ 0
  let i : (DerivedCategory.homologyFunctor (ModuleCat _) 0).obj N ≅ R' :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat _) 0).app R'
  have h₅ : Module.Finite _ R' := Module.Finite.equiv i.toLinearEquiv
  exact h h₅

end Affine

/-! ### The affine line over a field -/

section AffineLine

variable {k : Type u} [Field k] (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)

/-- The structure morphism `𝔸¹_k = Spec k[X] ⟶ Spec k` of schemes.
An abbreviation: the criteria for morphisms `Spec.map` apply to it. -/
abbrev affineLineToField : Spec (.of k[X]) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (C : k →+* k[X]))

include hk in
/-- The affine line is an object of every site that contains `Spec k`, being of finite type over it
(AxiomMath's `AlgebraicGeometry.Space.contains_spec_of_locallyOfFiniteType`). -/
theorem contains_spec_polynomial : B.Contains (Spec (.of k[X])) :=
  have : LocallyOfFiniteType (affineLineToField (k := k)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 inferInstance)
  Space.contains_spec_of_locallyOfFiniteType hk affineLineToField

/-- The affine line `𝔸¹_k = Spec k[X]` over the base, as an object of the big fppf site.
An abbreviation: the instances on `Spec k[X]` apply to the underlying scheme. -/
abbrev affineLineObject : BigFppfOver B S hS :=
  BigFppfOver.mk B S hS (contains_spec_polynomial hk) (affineLineToField ≫ σ)

/-- The scheme underlying `affineLineObject` is affine. -/
instance : IsAffine ((BigFppfOver.toScheme B S hS).obj (affineLineObject (hS := hS) hk σ)) :=
  inferInstanceAs (IsAffine (Spec (.of k[X])))

/-- The scheme underlying `AlgebraicSpace.fieldObject` is affine. -/
instance : IsAffine ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ)) :=
  inferInstanceAs (IsAffine (Spec (.of k)))

/-- The structure morphism `𝔸¹_k ⟶ Spec k`, as a morphism of the big fppf site.
An abbreviation: its underlying morphism of schemes is `affineLineToField` by definition. -/
abbrev affineLineObjectHom : affineLineObject (hS := hS) hk σ ⟶ AlgebraicSpace.fieldObject hS hk
    σ :=
  BigFppfOver.homMk B S hS hk σ affineLineToField rfl

/-- The affine line `𝔸¹_k` over a field `k`, as an algebraic space.
An abbreviation: the statements on representable spaces apply to it. -/
abbrev affineLine : AlgebraicSpaces B S hS :=
  Space.yonedaSpace B S hS (affineLineObject (hS := hS) hk σ)

/-- The structure morphism `𝔸¹_k ⟶ Spec k`, as a morphism of algebraic spaces.
An abbreviation: the statements on morphisms of representable spaces apply to it. -/
abbrev affineLineHom : affineLine (hS := hS) hk σ ⟶ AlgebraicSpace.fieldSpace hS hk σ :=
  representedSpaceMap B S hS (affineLineObjectHom hk σ)

/-- The ring of global functions of `Spec k`, in the site, is Noetherian. -/
instance : IsNoetherianRing
    Γ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ), ⊤) :=
  isNoetherianRing_of_ringEquiv k (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv

/-- `k[X]` is not finite over `k`, read on the rings of global functions of the site. -/
theorem not_finite_representedAffineCommRingCatHom_affineLineObjectHom :
    ¬ (representedAffineCommRingCatHom B S hS (affineLineObjectHom hk σ)).hom.Finite := by
  intro h
  have h' : (C : k →+* k[X]).Finite := by
    have e := (RingHom.finite_respectsIso).arrow_mk_iso_iff
      (Arrow.isoMk (Scheme.ΓSpecIso (.of k)) (Scheme.ΓSpecIso (.of k[X]))
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (C : k →+* k[X]))).symm)
    exact e.1 h
  exact Polynomial.not_finite (RingHom.finite_algebraMap.1 h')

/-- The affine line over a field is not proper over it. -/
theorem not_isProperHom_affineLineHom : ¬ IsProperHom (affineLineHom (hS := hS) hk σ) :=
  not_isProperHom_representedSpaceMap_of_not_finite _
    (not_finite_representedAffineCommRingCatHom_affineLineObjectHom hk σ)

/-- **Example 5.8** (`ex:relative_perfect_and_quasi_do_not_coincide`), second assertion: the
morphism `f : 𝔸¹_k ⟶ Spec k` from the affine line over a field `k` is not proper, and the
structure sheaf of `𝔸¹_k` is not quasi-perfect relative to `f`.

Source statement: "However, if the morphism is not proper, structure sheaves need not be
$f$-quasi-perfect." -/
@[paper GL26 "ex:relative_perfect_and_quasi_do_not_coincide" "(2)"]
theorem not_isProperHom_and_not_isQuasiPerfect_affineLineHom :
    ¬ IsProperHom (affineLineHom (hS := hS) hk σ) ∧
      ¬ IsQuasiPerfect (affineLineHom hk σ) (IntegralTransform.structureObj
        (affineLine (hS := hS) hk σ)) :=
  ⟨not_isProperHom_affineLineHom hk σ, not_isQuasiPerfect_structureObj_of_not_finite _
    (not_finite_representedAffineCommRingCatHom_affineLineObjectHom hk σ)⟩

/-- **Example 5.8** (`ex:relative_perfect_and_quasi_do_not_coincide`).  The notions of
`f`-perfect and `f`-quasi-perfect objects differ: for the affine line `f : 𝔸¹_k ⟶ Spec k` over a
field, which is not proper, `𝒪_{𝔸¹_k}` is `f`-perfect and not `f`-quasi-perfect.

Source statement: "The two notions of $f$-perfect and $f$-quasi-perfectness do not coincide in
general. For example, any morphism to a field has structure sheaves being $f$-perfect. However,
if the morphism is not proper, structure sheaves need not be $f$-quasi-perfect."

The first assertion is `isRelativelyPerfect_structureObj_of_fieldSpace`, for every morphism to
the spectrum of a field; the second is stated for the affine line and holds for every non-finite
morphism of affine objects with Noetherian target
(`not_isQuasiPerfect_structureObj_of_not_finite`). -/
@[paper GL26 "ex:relative_perfect_and_quasi_do_not_coincide"]
theorem isRelativelyPerfect_and_not_isQuasiPerfect_affineLineHom :
    RelativelyPerfect.IsRelativelyPerfect (affineLineHom hk σ)
        (IntegralTransform.structureObj (affineLine (hS := hS) hk σ)) ∧
      ¬ IsProperHom (affineLineHom (hS := hS) hk σ) ∧
      ¬ IsQuasiPerfect (affineLineHom hk σ)
        (IntegralTransform.structureObj (affineLine (hS := hS) hk σ)) :=
  ⟨isRelativelyPerfect_structureObj_of_fieldSpace hk σ _,
    not_isProperHom_and_not_isQuasiPerfect_affineLineHom hk σ⟩

end AffineLine

end FourierMukai.RelativelyQuasiPerfect
