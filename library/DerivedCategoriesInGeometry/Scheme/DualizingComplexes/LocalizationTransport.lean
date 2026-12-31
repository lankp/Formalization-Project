/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/LocalizationTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationAwayDualizing

/-!
# Dualizing complexes and exact extension of scalars

For a flat homomorphism derived extension of scalars is extension of scalars in each degree. So the
localization of a dualizing complex, computed in each degree, is a dualizing complex.

## Main definitions

* `Dualizing.derivedExtensionScalarsIsoExtendScalars`: derived extension of scalars is extension of
  scalars if this is exact.
* `Dualizing.extendScalarsCompMapDerivedCategoryIso`: extension of scalars along a composite.

## Main results

* `Dualizing.isDualizingComplex_extendScalars_of_isLocalization`: a localization of a dualizing
  complex is dualizing.
* `Dualizing.isDualizingComplex_of_ringEquiv`: so is its image under a ring isomorphism.
* `Dualizing.isDualizingComplex_localizationAway_of_extendScalars`: whether the localization away
  from an element is dualizing does not depend on the localization.

## References

* [Stacks Project, Tag 0A7G](https://stacks.math.columbia.edu/tag/0A7G)
* [Stacks Project, Tag 0A7H](https://stacks.math.columbia.edu/tag/0A7H)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.PseudoCoherence (derivedExtensionScalars localizationAwayFunctorAux)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

attribute [local instance] HasDerivedCategory.standard

universe u v w w₁ w₂

namespace Dualizing

section Exact

/-- The total derived functor of an exact extension of scalars is extension of scalars in each
degree. -/
@[no_expose] noncomputable def totalDerivedExtensionScalarsIsoExtendScalars
    {B : Type u} {C : Type w} [CommRing B] [CommRing C] (φ : B →+* C)
    [PreservesFiniteLimits (CochainComplex.DerivedTensor.extensionScalars.{u, w, v} φ)]
    [HasDerivedCategory.{w₁} (ModuleCat.{max v u w} B)]
    [HasDerivedCategory.{w₂} (ModuleCat.{max v u w} C)] :
    (totalDerivedExtensionScalars.{u, w, v} φ).functor ≅
      (CochainComplex.DerivedTensor.extensionScalars.{u, w, v} φ).mapDerivedCategory := by
  let F := CochainComplex.DerivedTensor.extensionScalars.{u, w, v} φ
  let D := totalDerivedExtensionScalars.{u, w, v} φ
  have : IsIso D.comparison := Functor.isIso_of_isLeftDerivedFunctor_of_inverts
    D.functor D.comparison
    (W := HomologicalComplex.quasiIso (ModuleCat.{max v u w} B) (ComplexShape.up ℤ)) (by
      intro X Y g hg
      have : QuasiIso g := hg
      change IsIso (DerivedCategory.Q.map ((F.mapHomologicalComplex _).map g))
      infer_instance)
  exact Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
    (DerivedCategory.Q ⋙ D.functor) (DerivedCategory.Q ⋙ F.mapDerivedCategory) _ _
    (asIso D.comparison ≪≫ F.mapDerivedCategoryFactors.symm)

variable {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C)
  [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} φ)]

/-- An exact extension of scalars maps the ring in degree `n` to the ring in degree `n`. -/
@[no_expose] noncomputable def extendScalarsMapDerivedCategorySingleIso (n : ℤ) :
    (ModuleCat.extendScalars.{u, u, u} φ).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} B) n).obj (ModuleCat.of B B)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} C) n).obj (ModuleCat.of C C) :=
  ((ModuleCat.extendScalars.{u, u, u} φ).mapDerivedCategorySingleFunctor n).app _ ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} C) n).mapIso
      (Functor.Monoidal.εIso (ModuleCat.extendScalars.{u, u, u} φ)).symm

/-- Derived extension of scalars is extension of scalars in each degree if this is exact. -/
@[no_expose] noncomputable def derivedExtensionScalarsIsoExtendScalars :
    derivedExtensionScalars.{u, u, u} φ ≅ (ModuleCat.extendScalars φ).mapDerivedCategory :=
  Functor.isoWhiskerRight (uliftDerivedSelfIso B) _ ≪≫ Functor.leftUnitor _ ≪≫
    totalDerivedExtensionScalarsIsoExtendScalars.{u, u, u} φ

end Exact

/-- The extension of scalars of a dualizing complex to a localization is a dualizing complex. -/
theorem isDualizingComplex_extendScalars_of_isLocalization {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] [IsNoetherianRing A] (S : Submonoid A) [IsLocalization S B]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap A B))]
    (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsDualizingComplex K) :
    letI : IsNoetherianRing B := IsLocalization.isNoetherianRing S B inferInstance
    IsDualizingComplex
      ((ModuleCat.extendScalars (algebraMap A B)).mapDerivedCategory.obj K) :=
  let : IsNoetherianRing B := IsLocalization.isNoetherianRing S B inferInstance
  isDualizingComplex_of_iso
    ((derivedExtensionScalarsIsoExtendScalars (algebraMap A B)).app K)
    (isDualizingComplex_localization S K hK)

/-- The total derived extension of scalars of a dualizing complex to a localization is a dualizing
complex. -/
theorem isDualizingComplex_totalDerivedExtensionScalars_isLocalization {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A] (S : Submonoid A)
    [IsLocalization S B] (K : DerivedCategory (ModuleCat.{u} A)) (hK : IsDualizingComplex K) :
    letI : IsNoetherianRing B := IsLocalization.isNoetherianRing S B inferInstance
    IsDualizingComplex
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap A B)).functor.obj K) :=
  let : IsNoetherianRing B := IsLocalization.isNoetherianRing S B inferInstance
  let : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap A B)) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, u} _
      (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B S))
  isDualizingComplex_of_iso
    ((totalDerivedExtensionScalarsIsoExtendScalars.{u, u, u} (algebraMap A B)).app K).symm
    (isDualizingComplex_extendScalars_of_isLocalization S K hK)

/-- The extension of scalars of a dualizing complex along a bijective homomorphism is a dualizing
complex. -/
theorem isDualizingComplex_extendScalars_of_bijective {B C : Type u} [CommRing B] [CommRing C]
    [IsNoetherianRing B] [IsNoetherianRing C] (g : B →+* C) (hg : Function.Bijective g)
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} g)]
    (K : DerivedCategory (ModuleCat.{u} B)) (hK : IsDualizingComplex K) :
    IsDualizingComplex ((ModuleCat.extendScalars g).mapDerivedCategory.obj K) := by
  let : Algebra B C := g.toAlgebra
  have : IsLocalization (Submonoid.powers (1 : B)) C :=
    IsLocalization.away_of_isUnit_of_bijective C isUnit_one hg
  exact isDualizingComplex_extendScalars_of_isLocalization (Submonoid.powers (1 : B)) K hK

/-- The extension of scalars of a dualizing complex along a ring isomorphism is a dualizing complex.
-/
theorem isDualizingComplex_of_ringEquiv {B C : Type u} [CommRing B] [CommRing C]
    [IsNoetherianRing B] (e : B ≃+* C)
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (e : B →+* C))]
    (ω : DerivedCategory (ModuleCat.{u} B)) (hω : IsDualizingComplex ω) :
    letI : IsNoetherianRing C := isNoetherianRing_of_ringEquiv B e
    IsDualizingComplex ((ModuleCat.extendScalars (e : B →+* C)).mapDerivedCategory.obj ω) :=
  letI : IsNoetherianRing C := isNoetherianRing_of_ringEquiv B e
  isDualizingComplex_extendScalars_of_bijective _ e.bijective ω hω

/-- The derived localization away from `g` is extension of scalars in each degree. -/
@[no_expose] noncomputable def extendScalarsIsoLocalizationAwayFunctorAux {A : Type u}
    [CommRing A] (g : A)
    [PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away g)))] :
    (ModuleCat.extendScalars
        (algebraMap A (Localization.Away g))).mapDerivedCategory ≅
      localizationAwayFunctorAux.{u, u} g :=
  (derivedExtensionScalarsIsoExtendScalars (algebraMap A (Localization.Away g))).symm ≪≫
    derivedExtensionScalarsIsoLocalizationAway A g

/-- Extension of scalars along a composite is the composite of the extensions of scalars, on derived
categories. -/
@[no_expose] noncomputable def extendScalarsCompMapDerivedCategoryIso {A B C : Type u}
    [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) (χ : A →+* C)
    (h : ψ.comp φ = χ)
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} φ)]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} ψ)]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} χ)] :
    (ModuleCat.extendScalars φ).mapDerivedCategory ⋙
        (ModuleCat.extendScalars ψ).mapDerivedCategory ≅
      (ModuleCat.extendScalars χ).mapDerivedCategory := by
  subst h
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
    (((ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q) ⋙ (ModuleCat.extendScalars ψ).mapDerivedCategory)
    ((ModuleCat.extendScalars (ψ.comp φ)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) _ _
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (ModuleCat.extendScalars ψ).mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomologicalComplexCompIso (ModuleCat.extendScalarsComp φ ψ).symm _)
        DerivedCategory.Q)

/-- If the extension of `K` to a localization of `A` away from `g` is dualizing, then so is the
extension to `Localization.Away g`. -/
theorem isDualizingComplex_extendScalars_localizationAway {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] (g : A) [IsLocalization.Away g B] [IsNoetherianRing B]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap A B))]
    [PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away g)))]
    (K : DerivedCategory (ModuleCat.{u} A))
    (hK : IsDualizingComplex
      ((ModuleCat.extendScalars (algebraMap A B)).mapDerivedCategory.obj K)) :
    letI : IsNoetherianRing (Localization.Away g) := isNoetherianRing_of_ringEquiv B
      (IsLocalization.algEquiv (Submonoid.powers g) B (Localization.Away g)).toRingEquiv
    IsDualizingComplex
      ((ModuleCat.extendScalars
        (algebraMap A (Localization.Away g))).mapDerivedCategory.obj K) := by
  let a := IsLocalization.algEquiv (Submonoid.powers g) B (Localization.Away g)
  let : PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, u} (a.toRingEquiv : B →+* Localization.Away g)) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, u} _
      (RingHom.Flat.of_bijective a.toRingEquiv.bijective)
  let : IsNoetherianRing (Localization.Away g) := isNoetherianRing_of_ringEquiv B a.toRingEquiv
  exact isDualizingComplex_of_iso
    ((extendScalarsCompMapDerivedCategoryIso (algebraMap A B) _ _
      (RingHom.ext a.commutes)).app K)
    (isDualizingComplex_of_ringEquiv a.toRingEquiv _ hK)

/-- If the extension of `K` to a localization of `A` away from `g` is dualizing, then so is the
derived localization of `K` away from `g`. -/
theorem isDualizingComplex_localizationAway_of_extendScalars {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] (g : A) [IsLocalization.Away g B] [IsNoetherianRing B]
    [PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap A B))]
    [PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away g)))]
    (K : DerivedCategory (ModuleCat.{u} A))
    (hK : IsDualizingComplex
      ((ModuleCat.extendScalars (algebraMap A B)).mapDerivedCategory.obj K)) :
    letI : IsNoetherianRing (Localization.Away g) := isNoetherianRing_of_ringEquiv B
      (IsLocalization.algEquiv (Submonoid.powers g) B (Localization.Away g)).toRingEquiv
    IsDualizingComplex ((localizationAwayFunctorAux.{u, u} g).obj K) :=
  let : IsNoetherianRing (Localization.Away g) := isNoetherianRing_of_ringEquiv B
    (IsLocalization.algEquiv (Submonoid.powers g) B (Localization.Away g)).toRingEquiv
  isDualizingComplex_of_iso ((extendScalarsIsoLocalizationAwayFunctorAux g).app K)
    (isDualizingComplex_extendScalars_localizationAway g K hK)

end Dualizing

end
