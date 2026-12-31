/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.PerfectMorphism.AffineSchemeTorDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Perfect.RelativeTorAmplitudeQuasicoherentTests
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Affine
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.PunctualCohomology
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive
public import SchemeTheory.Schemes.QuasiCoherent.AffineTildeComplexes

/-!
# Perfect complexes over a discrete valuation ring with cohomology of finite length

Let `R` be a discrete valuation ring with maximal ideal `(ϖ)` and let `F ∈ D(𝒪_{Spec R})` be
perfect with torsion cohomology. The pullbacks of `F` to `Spec R/(ϖ)` and `Spec R/(ϖ²)` decide
whether `F` is the residue field placed in degree one.

## Main definitions

* `AlgebraicGeometry.quotientPullback`: the derived pullback to `Spec R/I`.

## Main results

* `AlgebraicGeometry.exists_two_term_complex_iso_tilde`: `F` is given by a complex `P⁰ ⟶ P¹` of
  finite free modules.
* `AlgebraicGeometry.isZero_homology_and_nonempty_iso_residueField`: `F` has cohomology only in
  degree one, where it is the residue field.

## References

* [Mum70] D. Mumford, *Abelian varieties*, Section 13
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace AlgebraicGeometry

/-! ### Perfect objects on the spectrum of a ring -/

section Affine

attribute [local instance] HasDerivedCategory.standard

/-- A perfect object of `D(𝒪_{Spec R})`, for `R` local with residue field `κ`, is given by a bounded
above complex `P` of free `R`-modules, the `i`-th of rank `dim Hⁱ(P ⊗ κ)`. -/
theorem exists_free_complex_iso_tilde_of_isPerfect (R : CommRingCat.{u}) [IsLocalRing R]
    (F : DerivedCategory (Spec R).Modules)
    (hF : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := (Spec R).toRingedSpace) F) :
    ∃ (P : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ), P.IsStrictlyLE b ∧
      (∀ i, Nonempty (P.X i ≃ₗ[R] (Fin (Module.finrank (IsLocalRing.ResidueField R)
        ((((ModuleCat.extendScalars.{u, u, u} (IsLocalRing.residue R)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P).homology i)) → R))) ∧
      Nonempty (F ≅ (tilde.functor R).mapDerivedCategory.obj (DerivedCategory.Q.obj P)) := by
  obtain ⟨M, ⟨e⟩⟩ := exists_tildeComplex_iso R F
    (fun i => PerfectApproximation.isQuasicoherent_homology_of_isPerfect (Spec R) F hF i)
  let e' : F ≅ (tilde.functor R).mapDerivedCategory.obj (DerivedCategory.Q.obj M) :=
    e ≪≫ ((tilde.functor R).mapDerivedCategoryFactors.app M).symm
  have h := (isPerfect_tilde_iff (DerivedCategory.Q.obj M)).1
    (DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_iso (X := (Spec R).toRingedSpace) e' hF)
  obtain ⟨P, b, hb, hP, ⟨eP⟩⟩ := DCAG.Perfect.exists_free_complex_of_isPerfect _ h
  exact ⟨P, b, hb, hP, ⟨e' ≪≫ (tilde.functor R).mapDerivedCategory.mapIso eP.symm⟩⟩

/-- The zero module on `Spec R` has no global sections. -/
theorem isZero_sections_of_isZero {R : CommRingCat.{u}} {M : (Spec R).Modules} (h : IsZero M) :
    IsZero (moduleSpecΓFunctor.obj M) :=
  moduleSpecΓFunctor.map_isZero h

/-- The global sections of `Hⁱ` of the object of `D(𝒪_{Spec R})` given by `K` are `Hⁱ(K)`. -/
def sectionsHomologyTildeIso (R : CommRingCat.{u}) (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (i : ℤ) :
    moduleSpecΓFunctor.obj ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj
      ((tilde.functor R).mapDerivedCategory.obj (DerivedCategory.Q.obj K))) ≅ K.homology i :=
  moduleSpecΓFunctor.mapIso
      ((DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso (tilde.functor R) i).app
          (DerivedCategory.Q.obj K) ≪≫
        (tilde.functor R).mapIso ((DerivedCategory.homologyFunctorFactors _ i).app K)) ≪≫
    (tilde.toTildeΓNatIso.app (K.homology i)).symm

end Affine

/-! ### A perfect object over a discrete valuation ring -/

section Local

attribute [local instance] HasDerivedCategory.standard

/-- The derived pullback of `F ∈ D(𝒪_{Spec R})` to `Spec R/I`. -/
def quotientPullback {R : CommRingCat.{u}} (I : Ideal R) (F : DerivedCategory (Spec R).Modules) :
    DerivedCategory (Spec (CommRingCat.of (R ⧸ I))).Modules :=
  (derivedPullback (Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk I))).toLRSHom.toShHom).obj F

/-- The pullback of `F` to `Spec R/I`, for `F` given by the complex `K`. -/
def quotientPullbackIso {R : CommRingCat.{u}} (I : Ideal R)
    (F : DerivedCategory (Spec R).Modules) (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : K.KFlat) (e : F ≅ (tilde.functor R).mapDerivedCategory.obj (DerivedCategory.Q.obj K)) :
    quotientPullback I F ≅
      (tilde.functor (CommRingCat.of (R ⧸ I))).mapDerivedCategory.obj
        (DerivedCategory.Q.obj
          (((ModuleCat.extendScalars.{u, u, u} (Ideal.Quotient.mk I)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)) :=
  Functor.mapIso (C := DerivedCategory (Spec R).Modules) (derivedPullback (Spec.map
      (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom) e ≪≫
    AlgebraicGeometry.derivedPullbackTildeOfKFlatIso (R := R) (A := CommRingCat.of (R ⧸ I))
      (CommRingCat.ofHom (Ideal.Quotient.mk I)) K hK

/-- The global sections of `Hⁱ` of the pullback of `F` to `Spec R/I`, for `F` given by the complex
`K`, are `Hⁱ(K ⊗_R R/I)`; the latter is read over `R`. -/
def sectionsHomologyReductionIso {R : CommRingCat.{u}} (I : Ideal R)
    (G : DerivedCategory (Spec (CommRingCat.of (R ⧸ I))).Modules)
    (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (e : G ≅ (tilde.functor (CommRingCat.of (R ⧸ I))).mapDerivedCategory.obj
        (DerivedCategory.Q.obj
          (((ModuleCat.extendScalars.{u, u, u} (Ideal.Quotient.mk I)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj K)))
    (i : ℤ) :
    (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (moduleSpecΓFunctor.obj
        ((DerivedCategory.homologyFunctor (Spec (CommRingCat.of (R ⧸ I))).Modules i).obj G)) ≅
      (CochainComplex.reductionComplex I K).homology i :=
  (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).mapIso
      (moduleSpecΓFunctor.mapIso ((DerivedCategory.homologyFunctor _ i).mapIso e) ≪≫
        sectionsHomologyTildeIso (CommRingCat.of (R ⧸ I)) _ i) ≪≫
    (((((ModuleCat.extendScalars.{u, u, u} (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).sc i).mapHomologyIso
        (ModuleCat.restrictScalars (Ideal.Quotient.mk I))).symm

variable (R : CommRingCat.{u}) [IsLocalRing R] [IsDomain R]

omit [IsDomain R] in
/-- For `I` the maximal ideal of a local ring, `Hⁱ(P ⊗ κ) = 0` if `Hⁱ(P ⊗_R R/I) = 0`. -/
theorem finrank_homology_residue_eq_zero {I : Ideal R} (hI : I = IsLocalRing.maximalIdeal R)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ)
    (h : IsZero ((((ModuleCat.extendScalars.{u, u, u} (Ideal.Quotient.mk I)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P).homology i)) :
    Module.finrank (IsLocalRing.ResidueField R) ((((ModuleCat.extendScalars.{u, u, u}
      (IsLocalRing.residue R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).homology i) =
        0 := by
  subst hI
  have : Subsingleton ((((ModuleCat.extendScalars.{u, u, u} (IsLocalRing.residue
      R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).homology i) :=
    ModuleCat.subsingleton_of_isZero h
  exact Module.finrank_zero_of_subsingleton (R := IsLocalRing.ResidueField R)

omit [IsDomain R] in
/-- For `I` the maximal ideal of a local ring, `Hⁱ(P ⊗ κ)` is one-dimensional if `Hⁱ(P ⊗_R R/I)` is
simple. -/
theorem finrank_homology_residue_eq_one {I : Ideal R} (hI : I = IsLocalRing.maximalIdeal R)
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ)
    (h : IsSimpleModule (R ⧸ I) ((((ModuleCat.extendScalars.{u, u, u}
      (Ideal.Quotient.mk I)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).homology i)) :
    Module.finrank (IsLocalRing.ResidueField R) ((((ModuleCat.extendScalars.{u, u, u}
      (IsLocalRing.residue R)).mapHomologicalComplex (ComplexShape.up ℤ)).obj P).homology i) =
        1 := by
  subst hI
  exact (isSimpleModule_iff_finrank_eq_one (R := IsLocalRing.ResidueField R)).1 h

/-- The global sections of `Hⁱ(F)`, for `F` given by the complex `K`, are `Hⁱ(K)`. -/
def sectionsHomologyIso {R : CommRingCat.{u}} (F : DerivedCategory (Spec R).Modules)
    (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (e : F ≅ (tilde.functor R).mapDerivedCategory.obj (DerivedCategory.Q.obj K)) (i : ℤ) :
    moduleSpecΓFunctor.obj ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj F) ≅
      K.homology i :=
  moduleSpecΓFunctor.mapIso ((DerivedCategory.homologyFunctor _ i).mapIso e) ≪≫
    sectionsHomologyTildeIso R K i

/-- `Hⁱ(F) = 0`, for `F` given by the complex `K`, if `Hⁱ(K) = 0`. -/
theorem isZero_homology_of_iso_tilde {R : CommRingCat.{u}} (F : DerivedCategory (Spec R).Modules)
    (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (e : F ≅ (tilde.functor R).mapDerivedCategory.obj (DerivedCategory.Q.obj K)) (i : ℤ)
    (h : IsZero (K.homology i)) :
    IsZero ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj F) :=
  ((tilde.functor R).map_isZero h).of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
      (DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso (tilde.functor R) i).app
        (DerivedCategory.Q.obj K) ≪≫
      (tilde.functor R).mapIso ((DerivedCategory.homologyFunctorFactors _ i).app K))

omit [IsDomain R] in
/-- Let `R` be local with maximal ideal `(ϖ)` and let `F ∈ D(𝒪_{Spec R})` be perfect. If the
cohomology of the pullback of `F` to `Spec R/(ϖ)` vanishes outside the degrees `0` and `1`, and the
global sections of its `H⁰` are simple, then `F` is given by a complex `P⁰ ⟶ P¹` of finite free
modules with `P⁰ ≅ R`. -/
theorem exists_two_term_complex_iso_tilde (ϖ : R)
    (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) (F : DerivedCategory (Spec R).Modules)
    (hF : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := (Spec R).toRingedSpace) F)
    (hvan : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero
      ((DerivedCategory.homologyFunctor _ i).obj (quotientPullback (Ideal.span {ϖ ^ 1}) F)))
    (hsimple : IsSimpleModule (R ⧸ Ideal.span {ϖ ^ 1})
      (moduleSpecΓFunctor.obj ((DerivedCategory.homologyFunctor _ 0).obj
        (quotientPullback (Ideal.span {ϖ ^ 1}) F)))) :
    ∃ P : CochainComplex (ModuleCat.{u} R) ℤ, P.KFlat ∧ (∀ i, i ≠ 0 → i ≠ 1 → IsZero (P.X i)) ∧
      Nonempty (Module.Basis Unit R (P.X 0)) ∧ Module.Free R (P.X 1) ∧ Module.Finite R (P.X 1) ∧
      Nonempty (F ≅ (tilde.functor R).mapDerivedCategory.obj (DerivedCategory.Q.obj P)) := by
  obtain ⟨P, b, hb, hP, ⟨e⟩⟩ := exists_free_complex_iso_tilde_of_isPerfect R F hF
  have (i : ℤ) : Module.Free R (P.X i) := .of_equiv (hP i).some.symm
  have hK : P.KFlat := DCAG.TorAmplitude.kFlat_of_isStrictlyLE_projective P b
    (fun i ↦ (IsProjective.iff_projective (R := R) (P.X i)).1 inferInstance)
  have h1 : Ideal.span {ϖ ^ 1} = IsLocalRing.maximalIdeal R := by rw [pow_one, hϖ]
  let E := sectionsHomologyIso _ _ (quotientPullbackIso (Ideal.span {ϖ ^ 1}) F P hK e)
  have hr := finrank_homology_residue_eq_one R h1 P 0
    (IsSimpleModule.congr (E 0).toLinearEquiv.symm)
  refine ⟨P, hK, fun i hi0 hi1 ↦ ?_, ⟨(Module.Basis.ofEquivFun (hP 0).some).reindex
    ((finCongr hr).trans finOneEquiv)⟩, inferInstance, .equiv (hP 1).some.symm, ⟨e⟩⟩
  have h := finrank_homology_residue_eq_zero R h1 P i
    ((isZero_sections_of_isZero (hvan i hi0 hi1)).of_iso (E i).symm)
  have e := (hP i).some
  rw [h] at e
  have := e.toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- **The direct image over a discrete valuation ring.** Let `F ∈ D(𝒪_{Spec R})` be perfect with
`ϖ`-power torsion cohomology, where `(ϖ) ≠ 0` is the maximal ideal. Suppose that the cohomology of
the pullback of `F` to `Spec R/(ϖ)` vanishes outside the degrees `0` and `1`, that the global
sections of its `H⁰` are simple, and that `ϖ` annihilates those over `Spec R/(ϖ²)`. Then `F`
has cohomology only in degree `1`, and the global sections of `H¹(F)` are the residue field. -/
theorem isZero_homology_and_nonempty_iso_residueField (ϖ : R)
    (hϖ : IsLocalRing.maximalIdeal R = Ideal.span {ϖ}) (h0 : ϖ ≠ 0)
    (F : DerivedCategory (Spec R).Modules)
    (hF : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := (Spec R).toRingedSpace) F)
    (htor : ∀ (i : ℤ) (x : moduleSpecΓFunctor.obj
      ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj F)), ∃ n : ℕ, ϖ ^ n • x = 0)
    (hvan : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero
      ((DerivedCategory.homologyFunctor _ i).obj (quotientPullback (Ideal.span {ϖ ^ 1}) F)))
    (hsimple : IsSimpleModule (R ⧸ Ideal.span {ϖ ^ 1})
      (moduleSpecΓFunctor.obj ((DerivedCategory.homologyFunctor _ 0).obj
        (quotientPullback (Ideal.span {ϖ ^ 1}) F))))
    (hkill : ∀ x : moduleSpecΓFunctor.obj ((DerivedCategory.homologyFunctor _ 0).obj
      (quotientPullback (Ideal.span {ϖ ^ 2}) F)),
      Ideal.Quotient.mk (Ideal.span {ϖ ^ 2}) ϖ • x = 0) :
    (∀ i : ℤ, i ≠ 1 → IsZero ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj F)) ∧
      Nonempty (moduleSpecΓFunctor.obj ((DerivedCategory.homologyFunctor (Spec R).Modules 1).obj F)
        ≅ ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)) := by
  obtain ⟨P, hK, hX, ⟨v⟩, _, _, ⟨e⟩⟩ := exists_two_term_complex_iso_tilde R ϖ hϖ F hF hvan hsimple
  have htorP (i : ℤ) (x : P.homology i) : ∃ n : ℕ, ϖ ^ n • x = 0 := by
    let E := sectionsHomologyIso F P e i
    obtain ⟨n, hn⟩ := htor i (E.inv x)
    refine ⟨n, ?_⟩
    have := congrArg E.hom hn
    rwa [map_smul, map_zero, Iso.inv_hom_id_apply] at this
  have : Module.Free R (P.X 0) := .of_basis v
  have hz0 := P.isZero_homology_zero_of_torsion (hX (-1) (by lia) (by lia)) h0 (htorP 0)
  refine ⟨fun i hi ↦ isZero_homology_of_iso_tilde F P e i ?_, ?_⟩
  · by_cases hi0 : i = 0
    · exact hi0 ▸ hz0
    · exact ShortComplex.isZero_homology_of_isZero_X₂ _ (hX i hi0 hi)
  · let E (n : ℕ) := sectionsHomologyReductionIso (Ideal.span {ϖ ^ n}) _ P
      (quotientPullbackIso (Ideal.span {ϖ ^ n}) F P hK e) 0
    obtain ⟨x, y, hxy⟩ := (IsSimpleModule.nontrivial (R ⧸ Ideal.span {ϖ ^ 1})
      (moduleSpecΓFunctor.obj ((DerivedCategory.homologyFunctor _ 0).obj
        (quotientPullback (Ideal.span {ϖ ^ 1}) F)))).exists_pair_ne
    have hn := nontrivial_of_ne _ _ ((E 1).toLinearEquiv.injective.ne hxy)
    rw [pow_one] at hn
    refine (P.nonempty_homology_one_iso_residueField hϖ h0 (hX (-1) (by lia) (by lia))
      (hX 2 (by lia) (by lia)) v (htorP 1) hn fun y ↦ ?_).map fun f ↦
        sectionsHomologyIso F P e 1 ≪≫ f
    have h : ϖ • (E 2).inv y = 0 := hkill _
    have := congrArg (E 2).hom h
    rwa [map_smul, map_zero, Iso.inv_hom_id_apply] at this

end Local

end AlgebraicGeometry
