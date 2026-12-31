/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/AffineBaseTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, names of modules;
docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildeTorAmplitude
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Pushforward
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.ChartRestrictScalars
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# Tor dimension of a derived direct image along a morphism of spectra

Let `φ : R ⟶ S` be a map of commutative rings and `M` a complex of `S`-modules.  Then
`R(Spec φ)_*(M̃)` is the sheafification of `M` as a complex of `R`-modules.  If `S` has finite Tor
dimension over `R` and `M̃` has finite Tor dimension on `Spec S`, then `R(Spec φ)_*(M̃)` has finite
Tor dimension on `Spec R`.  See also [Stacks, Tag 08EV].

## Main definitions

* `AlgebraicGeometry.schemeDerivedPushforwardObjQIso`: the isomorphism `Rf_*K ≅ f_*K` for `f` affine
  and `K` a complex of quasi-coherent modules.
* `AlgebraicGeometry.affinePushforwardTildeDerivedObjIso`: the isomorphism
  `R(Spec φ)_*(M̃) ≅ (M|_R)~`.
* `AlgebraicGeometry.affinePushforwardTildeDerivedObjIsoMapDerivedCategory`: the same with
  restriction of scalars as a functor `D(S) ⥤ D(R)`.

## Main results

* `AlgebraicGeometry.hasTorAmplitude_schemeDerivedPushforward_tilde`: the Tor amplitude of
  `R(Spec φ)_*(M̃)`.
* `AlgebraicGeometry.hasFiniteTorDimension_schemeDerivedPushforward_specMap`: its finiteness.

## References

* [Stacks Project, Tag 08EV](https://stacks.math.columbia.edu/tag/08EV)
* [Stacks Project, Tag 0A9F](https://stacks.math.columbia.edu/tag/0A9F)
* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
* [Stacks Project, Tag 08E9](https://stacks.math.columbia.edu/tag/08E9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.TorAmplitude DCAG.TorAmplitude

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

/-! ### The derived direct image along an affine morphism -/

/-- **`Rf_*K ≅ f_*K`** for an affine morphism `f : X ⟶ S` and a complex `K` of quasi-coherent
`𝒪_X`-modules.  See also [Stacks, Tag 0G9N]. -/
def schemeDerivedPushforwardObjQIso {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f]
    (K : CochainComplex X.Modules ℤ) (hqc : ∀ n : ℤ, (K.X n).IsQuasicoherent) :
    (schemeDerivedPushforward f).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (((Scheme.Modules.pushforward f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) :=
  haveI : IsIso ((schemeDerivedPushforwardUnit f).app
      ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K)) :=
    AnyModel.isIso_derivedPushforwardUnit_app_of_isAffineHom.{u + 1} f K hqc
  (schemeDerivedPushforward f).mapIso
      ((DerivedCategory.quotientCompQhIso X.Modules).app K).symm ≪≫
    (asIso ((schemeDerivedPushforwardUnit f).app
      ((HomotopyCategory.quotient X.Modules (ComplexShape.up ℤ)).obj K))).symm ≪≫
    (DCAG.SmallDerivedCategory.mapHomotopyCategoryCompQhFactors
      (Scheme.Modules.pushforward f)).app K

/-! ### The derived direct image of a sheafified complex -/

/-- **`R(Spec φ)_*(M̃) ≅ (M|_R)~`** for a ring map `φ : R ⟶ S` and a complex `M` of `S`-modules,
where `M|_R` is `M` as a complex of `R`-modules.  See also [Stacks, Tag 0A9F]. -/
def affinePushforwardTildeDerivedObjIso {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (M : CochainComplex (ModuleCat.{u} S) ℤ) :
    (schemeDerivedPushforward (Spec.map φ)).obj
        (DerivedCategory.Q.obj (((tilde.functor S).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)) ≅
      (tilde.functor R).mapDerivedCategory.obj
        (DerivedCategory.Q.obj (((ModuleCat.restrictScalars φ.hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)) :=
  schemeDerivedPushforwardObjQIso (Spec.map φ)
      (((tilde.functor S).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
      (fun n ↦ inferInstanceAs ((tilde.functor S).obj (M.X n)).IsQuasicoherent) ≪≫
    DerivedCategory.Q.mapIso
      ((Functor.mapHomologicalComplexCompIso
          (Iso.refl (tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ)))
          (ComplexShape.up ℤ)).app M ≪≫
        (NatIso.mapHomologicalComplex (pushforwardTildeIso R S φ) (ComplexShape.up ℤ)).app M ≪≫
        ((Functor.mapHomologicalComplexCompIso
          (Iso.refl (ModuleCat.restrictScalars φ.hom ⋙ tilde.functor R))
          (ComplexShape.up ℤ)).app M).symm) ≪≫
    ((tilde.functor R).mapDerivedCategoryFactors.app
      (((ModuleCat.restrictScalars φ.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).symm

/-- The isomorphism `R(Spec φ)_*(M̃) ≅ (M|_R)~` with restriction of scalars as a functor
`D(S) ⥤ D(R)`. -/
def affinePushforwardTildeDerivedObjIsoMapDerivedCategory {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (M : CochainComplex (ModuleCat.{u} S) ℤ) :
    (schemeDerivedPushforward (Spec.map φ)).obj
        (DerivedCategory.Q.obj (((tilde.functor S).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)) ≅
      (tilde.functor R).mapDerivedCategory.obj
        ((ModuleCat.restrictScalars φ.hom).mapDerivedCategory.obj
          (DerivedCategory.Q.obj M)) :=
  affinePushforwardTildeDerivedObjIso φ M ≪≫
    (tilde.functor R).mapDerivedCategory.mapIso
      (((ModuleCat.restrictScalars φ.hom).mapDerivedCategoryFactors.app M).symm)

/-! ### The Tor-amplitude estimate -/

/-- Let `φ : R ⟶ S` be a ring map and `M` a complex of `S`-modules.  If `S` has Tor amplitude in
`[c, d]` over `R` and `M` has Tor amplitude in `[a, b]` over `S`, then `R(Spec φ)_*(M̃)` has Tor
amplitude in `[a + c, b + d]` on `Spec R`. -/
theorem hasTorAmplitude_schemeDerivedPushforward_tilde {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (M : CochainComplex (ModuleCat.{u} S) ℤ) (a b c d : ℤ)
    (hφ : letI : Algebra (R : Type u) (S : Type u) := φ.hom.toAlgebra
      HasTorAmplitudeCanonical (R : Type u)
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
          ((ModuleCat.restrictScalars (algebraMap (R : Type u) (S : Type u))).obj
            (ModuleCat.of (S : Type u) (S : Type u)))) c d)
    (hM : HasTorAmplitudeCanonical (S : Type u) (DerivedCategory.Q.obj M) a b) :
    HasTorAmplitude (Spec R).toRingedSpace
      ((schemeDerivedPushforward (Spec.map φ)).obj
        (DerivedCategory.Q.obj (((tilde.functor S).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M)))
      (a + c) (b + d) := by
  let : Algebra (R : Type u) (S : Type u) := φ.hom.toAlgebra
  refine HasTorAmplitude.of_iso (X := (Spec R).toRingedSpace)
    ((hasTorAmplitude_tilde_iff _ (a + c) (b + d)).2 ?_)
    (affinePushforwardTildeDerivedObjIsoMapDerivedCategory φ M)
  exact hasTorAmplitudeCanonical_restrictScalars_of_hasTorAmplitudeCanonical
    (R : Type u) (S : Type u) M a b c d hφ hM

/-- A complex `M` of `S`-modules has Tor amplitude in `[a, b]` over `S` if `M̃` has Tor amplitude in
`[a, b]` on `Spec S`.  See also [Stacks, Tag 08E9]. -/
theorem hasTorAmplitudeCanonical_of_hasTorAmplitude_tildeComplex {S : CommRingCat.{u}}
    (M : CochainComplex (ModuleCat.{u} S) ℤ) (a b : ℤ)
    (h : HasTorAmplitude (Spec S).toRingedSpace
      (DerivedCategory.Q.obj (((tilde.functor S).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj M)) a b) :
    HasTorAmplitudeCanonical (S : Type u) (DerivedCategory.Q.obj M) a b :=
  (hasTorAmplitude_tilde_iff (DerivedCategory.Q.obj M) a b).1
    (HasTorAmplitude.of_iso (X := (Spec S).toRingedSpace) h
      ((tilde.functor S).mapDerivedCategoryFactors.app M))

/-- **Finite Tor dimension of `R(Spec φ)_*A`.**  Let `φ : R ⟶ S` be a ring map such that `S` has
finite Tor dimension over `R`, and `A` an object of `D(𝒪_{Spec S})` of finite Tor dimension that
is the sheafification of a complex of `S`-modules.  Then `R(Spec φ)_*A` has finite Tor dimension
on `Spec R`.  See also [Stacks, Tag 08EV]. -/
theorem hasFiniteTorDimension_schemeDerivedPushforward_specMap
    {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (hφ : letI : Algebra (R : Type u) (S : Type u) := φ.hom.toAlgebra
      ∃ c d : ℤ, HasTorAmplitudeCanonical (R : Type u)
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
          ((ModuleCat.restrictScalars (algebraMap (R : Type u) (S : Type u))).obj
            (ModuleCat.of (S : Type u) (S : Type u)))) c d)
    (A : DerivedCategory (Spec S).Modules)
    (hA : ∃ M : CochainComplex (ModuleCat.{u} S) ℤ, Nonempty (A ≅
      DerivedCategory.Q.obj (((tilde.functor S).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj M)))
    (hTor : HasFiniteTorDimension (Spec S).toRingedSpace A) :
    HasFiniteTorDimension (Spec R).toRingedSpace
      ((schemeDerivedPushforward (Spec.map φ)).obj A) := by
  let : Algebra (R : Type u) (S : Type u) := φ.hom.toAlgebra
  obtain ⟨c, d, hcd⟩ := hφ
  obtain ⟨M, ⟨e⟩⟩ := hA
  obtain ⟨a, b, hab⟩ := hTor
  refine ⟨a + c, b + d, HasTorAmplitude.of_iso (X := (Spec R).toRingedSpace)
    (hasTorAmplitude_schemeDerivedPushforward_tilde φ M a b c d hcd ?_)
    ((schemeDerivedPushforward (Spec.map φ)).mapIso e)⟩
  exact hasTorAmplitudeCanonical_of_hasTorAmplitude_tildeComplex M a b
    (HasTorAmplitude.of_iso (X := (Spec S).toRingedSpace) hab e.symm)

end AlgebraicGeometry

end
