/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.FinitelyBuilt
public import Preliminaries.DerivedCategories.LocallySmallCompactEnvelope
public import Preliminaries.DerivedCategories.Triangulated.Generators
public import Preliminaries.HomologicalAlgebra.SerreClassOfFiniteModules
public import Preliminaries.MoreOnAlgebra.Perfect.Regular
public import Preliminaries.MoreOnAlgebra.Perfect.RegularOfResidueField
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.SingularLocus
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.Perfectness.ClosedPoints
public import TriangulatedCategories.VerdierLocalization.VerdierQuotientGeneration

/-!
# The regular locus of a ring and generators of the singularity category

Let `R` be a Noetherian ring, `Dᵇ(mod R)` the derived category of bounded complexes with finite
cohomology and `D_sg(R)` its Verdier quotient by the perfect complexes.  If `G` generates `D_sg(R)`,
then the regular locus of `R` is the set of primes at which `G` is perfect.  This set is open.

## Main definitions

* `DCAG.Perfectness.boundedFinite`: `Dᵇ(mod R)`, as a property of objects of `D(R)`.
* `DCAG.Perfectness.spectrumPerfectLocus`: the primes `p` with `K_p` perfect over `R_p`.

## Main results

* `DCAG.Perfectness.isOpen_spectrumPerfectLocus`: `spectrumPerfectLocus K` is open for `K`
  in `Dᵇ(mod R)`.
* `DCAG.Perfectness.triangEnvelope_singleton_boundedLocalization_eq_top`: if `G` generates
  `D_sg(R)`, then `G_p` generates `D_sg(R_p)`.
* `DCAG.Perfectness.isRegularLocalRing_iff_mem_perfectLocus`: if `G` generates `D_sg(R)`,
  then `R_p` is regular if and only if `G_p` is perfect.
* `DCAG.Perfectness.isJ1_of_generates_singularityCategory`: if `D_sg(R)` has a generator,
  the regular locus of `R` is open.

## References

* [IT19] S. B. Iyengar, R. Takahashi, *Openness of the regular locus and generators for module
  categories*, Lemma 2.9
* [Stacks Project, Tag 0BYP](https://stacks.math.columbia.edu/tag/0BYP)
* [Stacks Project, Tag 066Z](https://stacks.math.columbia.edu/tag/066Z)
-/

@[expose] public noncomputable section

open CategoryTheory Limits CochainComplex.DerivedExtensionScalars DCAG.Perfect
open CategoryTheory.ObjectProperty
open DCAG.AlgebraicSpace.DerivedNakayama (derivedLocalization homologyLocalizationIso)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.Perfectness

variable (R : Type u) [CommRing R]

/-- `Dᵇ(mod R)`: the objects of `D(R)` with bounded and finite cohomology.  An abbreviation, so that
the closure under shifts of the bounded complexes with cohomology in a Serre class applies. -/
abbrev boundedFinite : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) :=
  DerivedCategoryB.derivedCategoryBBounded (ModuleCat.isFG R)

/-- `Perf(R)`: the perfect complexes, as a property of objects of `D(R)`.  An abbreviation, so that
the closure of the perfect complexes under shifts and isomorphisms applies. -/
abbrev perfectComplexes : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) :=
  IsPerfect

/-- The perfect complexes form a triangulated subcategory of `D(R)`, the thick envelope of `R`. -/
instance instIsTriangulatedPerfectComplexes : (perfectComplexes R).IsTriangulated := by
  rw [perfectComplexes, isPerfect_eq_triangEnvelope_singleton_regularModule]
  infer_instance

/-- A direct summand of a perfect complex is perfect. -/
instance instIsStableUnderRetractsPerfectComplexes :
    (perfectComplexes R).IsStableUnderRetracts := by
  rw [perfectComplexes, isPerfect_eq_triangEnvelope_singleton_regularModule]
  infer_instance

variable {R}

/-- The set of primes `p` at which `K` is perfect: those with `K_p` perfect over `R_p`. -/
def spectrumPerfectLocus (K : DerivedCategory (ModuleCat.{u} R)) : Set (PrimeSpectrum R) :=
  {p | IsPerfect ((derivedLocalization p.asIdeal).obj K)}

/-- A prime `p` of `R` lies in the perfect locus of `K ∈ D(R)` if and only if the localization `K_p`
is a perfect complex over `R_p`. -/
theorem mem_perfectLocus_iff (K : DerivedCategory (ModuleCat.{u} R)) (p : PrimeSpectrum R) :
    p ∈ spectrumPerfectLocus K ↔ IsPerfect ((derivedLocalization p.asIdeal).obj K) :=
  Iff.rfl

variable [IsNoetherianRing R]

/-- `Dᵇ(mod R)` is a triangulated subcategory of `D(R)`. -/
instance instIsTriangulatedBoundedFinite : (boundedFinite R).IsTriangulated :=
  DerivedCategoryB.derivedCategoryBBounded_isTriangulated _
    (WeakSerre.isWeakSerre_of_isWeakSerreClass _)

/-- `Dᵇ(mod R)` is closed under isomorphisms in `D(R)`. -/
instance instIsClosedUnderIsomorphismsBoundedFinite : (boundedFinite R).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms _
    (WeakSerre.isWeakSerre_of_isWeakSerreClass _)

/-- **The perfect locus is open**: for `K` in `Dᵇ(mod R)`, the set of primes `p` with `K_p` perfect
is open.  If `K_p` is perfect, the derived fibre of `K` at `p` is bounded and `K_f` is perfect for
some `f ∉ p` ([Stacks, Tag 0BYP], AxiomMath's
`DCAG.Perfect.exists_away_bounded_free_complex_representing_of_fibre_vanishing_below`). -/
theorem isOpen_spectrumPerfectLocus {K : DerivedCategory (ModuleCat.{u} R)}
    (hK : boundedFinite R K) :
    IsOpen (spectrumPerfectLocus K) := by
  have hpc : DCAG.PseudoCoherence.IsPseudoCoherent K :=
    (DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology K 0 R).2.1.2
      ⟨hK.1.2, hK.2⟩
  obtain ⟨c, hc⟩ := hK.1.1
  have hge : ∃ c : ℤ, K.IsGE c := ⟨c, (DerivedCategory.isGE_iff K c).2 hc⟩
  refine isOpen_iff_forall_mem_open.2 fun p hp ↦ ?_
  obtain ⟨a, ha⟩ := (isBounded_fibre_of_isPerfect_localization K p.asIdeal p.asIdeal le_rfl hp).1
  obtain ⟨f, hf, hperf, -⟩ :=
    exists_away_bounded_free_complex_representing_of_fibre_vanishing_below.{u, u}
      p.asIdeal K hpc hge a ha
  refine ⟨PrimeSpectrum.basicOpen f, fun p' hp' ↦ ?_, PrimeSpectrum.isOpen_basicOpen, hf⟩
  have hu : IsUnit (algebraMap R (Localization.AtPrime p'.asIdeal) f) :=
    IsLocalization.map_units _ (⟨f, hp'⟩ : p'.asIdeal.primeCompl)
  let l : Localization.Away f →+* Localization.AtPrime p'.asIdeal := IsLocalization.Away.lift f hu
  have hl : l.comp (algebraMap R (Localization.Away f)) = algebraMap R _ :=
    IsLocalization.Away.lift_comp f hu
  exact (perfectComplexes _).prop_of_iso ((totalDerivedExtensionScalarsComp.{u, u} _ l).app K ≪≫
    (eqToIso (congrArg (fun φ ↦ (totalDerivedExtensionScalars.{u, u, u} φ).functor) hl)).app K)
    (isPerfect_derivedExtensionScalars.{u, u, u} l _ hperf)

/-- Localization at a prime carries `Dᵇ(mod R)` into `Dᵇ(mod R_p)`. -/
theorem boundedFinite_derivedLocalization_obj (p : Ideal R) [p.IsPrime]
    {K : DerivedCategory (ModuleCat.{u} R)} (hK : boundedFinite R K) :
    boundedFinite (Localization.AtPrime p) ((derivedLocalization p).obj K) := by
  have hf : (algebraMap R (Localization.AtPrime p)).Flat :=
    RingHom.flat_algebraMap_iff.2 (IsLocalization.flat _ p.primeCompl)
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hfin⟩ := hK
  refine ⟨⟨⟨a, fun n hn ↦ isZero_homology_of_flat _ hf K n (ha n hn)⟩,
    ⟨b, fun n hn ↦ isZero_homology_of_flat _ hf K n (hb n hn)⟩⟩, fun n ↦ ?_⟩
  have : Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj K) := hfin n
  exact (ModuleCat.isFG _).prop_of_iso (homologyLocalizationIso p K n).symm
    (inferInstanceAs (Module.Finite (Localization.AtPrime p) (TensorProduct R _ _)))

omit [IsNoetherianRing R] in
/-- The localization of a module `M`, placed in degree zero, is `M_p` in degree zero. -/
theorem nonempty_derivedLocalization_obj_single_iso (p : Ideal R) [p.IsPrime]
    (M : ModuleCat.{u} R) :
    Nonempty ((derivedLocalization p).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (Localization.AtPrime p)) 0).obj
        (ModuleCat.of _ (TensorProduct R (Localization.AtPrime p) M))) := by
  let Rp := Localization.AtPrime p
  let E := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M
  have hf : (algebraMap R Rp).Flat :=
    RingHom.flat_algebraMap_iff.2 (IsLocalization.flat _ p.primeCompl)
  have hge : ((derivedLocalization p).obj E).IsGE 0 := (DerivedCategory.isGE_iff _ 0).2
    fun n hn ↦ isZero_homology_of_flat _ hf E n (DerivedCategory.isZero_of_isGE _ 0 n hn)
  have hle : ((derivedLocalization p).obj E).IsLE 0 := (DerivedCategory.isLE_iff _ 0).2
    fun n hn ↦ isZero_homology_of_flat _ hf E n (DerivedCategory.isZero_of_isLE _ 0 n hn)
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE
    ((derivedLocalization p).obj E) 0
  let i : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj E ≃ₗ[R] M :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app M).toLinearEquiv
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
    (((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app Y).symm ≪≫
      (DerivedCategory.homologyFunctor _ 0).mapIso e.symm ≪≫
        homologyLocalizationIso p E 0 ≪≫
          (TensorProduct.AlgebraTensorModule.congr (.refl Rp Rp) i).toModuleIso)⟩

/-- If `(R/p)_p` is a perfect `R_p`-module, then `R_p` is regular: `(R/p)_p` is the residue field of
`R_p`. -/
theorem isRegularLocalRing_of_isPerfect_derivedLocalization_quotient (p : Ideal R) [p.IsPrime]
    (h : IsPerfect ((derivedLocalization p).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R (R ⧸ p))))) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  obtain ⟨e⟩ := nonempty_derivedLocalization_obj_single_iso p (ModuleCat.of R (R ⧸ p))
  let i : TensorProduct R (Localization.AtPrime p) (R ⧸ p) ≃ₗ[Localization.AtPrime p]
      IsLocalRing.ResidueField (Localization.AtPrime p) :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot _ p).symm.toLinearEquiv ≪≫ₗ
      Submodule.quotEquivOfEq _ _ Localization.AtPrime.map_eq_maximalIdeal
  exact .of_isPerfectModule_residueField ((perfectComplexes _).prop_of_iso
    (e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso i.toModuleIso) h)

/-- The localization `Dᵇ(mod R) ⥤ Dᵇ(mod R_p)` at a prime `p`. -/
def boundedLocalization (p : Ideal R) [p.IsPrime] :
    (boundedFinite R).FullSubcategory ⥤
      (boundedFinite (Localization.AtPrime p)).FullSubcategory :=
  (boundedFinite (Localization.AtPrime p)).lift ((boundedFinite R).ι ⋙ derivedLocalization p)
    fun X ↦ boundedFinite_derivedLocalization_obj p X.property

/-- Localization at a prime commutes with the shifts. -/
instance instCommShiftBoundedLocalization (p : Ideal R) [p.IsPrime] :
    (boundedLocalization (R := R) p).CommShift ℤ :=
  ObjectProperty.commShiftLift _ _ _

/-- Localization at a prime is a triangulated functor. -/
instance instIsTriangulatedBoundedLocalization (p : Ideal R) [p.IsPrime] :
    (boundedLocalization (R := R) p).IsTriangulated :=
  ObjectProperty.isTriangulated_lift _ _ _

/-- A finite `R`-module, placed in degree zero, as an object of `Dᵇ(mod R)`. -/
def boundedFiniteSingle (M : ModuleCat.{u} R) (hM : Module.Finite R M) :
    (boundedFinite R).FullSubcategory :=
  ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M,
    DerivedCategoryB.isBounded_singleFunctor_obj 0 _,
    DerivedCategoryB.derivedCategoryB_singleFunctor_obj _
      (WeakSerre.isWeakSerre_of_isWeakSerreClass _) 0 hM⟩

/-- For a finite module `N` over `R_p` there is a finite `R`-module `M` with `M_p ≅ N`, as complexes
in degree zero ([Stacks, Tag 05GJ], AxiomMath's
`Module.exists_finite_isLocalizedModule_comp_atPrime`). -/
theorem exists_boundedLocalization_obj_single_iso (p : Ideal R) [p.IsPrime]
    (N : ModuleCat.{u} (Localization.AtPrime p)) (hN : Module.Finite (Localization.AtPrime p) N) :
    ∃ (M : ModuleCat.{u} R) (hM : Module.Finite R M),
      Nonempty ((boundedLocalization p).obj (boundedFiniteSingle M hM) ≅
        boundedFiniteSingle N hN) := by
  let _ : Module R N := Module.compHom N (algebraMap R (Localization.AtPrime p))
  have : IsScalarTower R (Localization.AtPrime p) N := .of_algebraMap_smul fun _ _ ↦ rfl
  have := isLocalizedModule_id p.primeCompl N (Localization.AtPrime p)
  obtain ⟨M, _, _, g, hM, hg, -⟩ := Module.exists_finite_isLocalizedModule_comp_atPrime p
    (Localization.AtPrime p) (LinearMap.id : N →ₗ[R] N)
  obtain ⟨e⟩ := nonempty_derivedLocalization_obj_single_iso p (ModuleCat.of R M)
  let i : TensorProduct R (Localization.AtPrime p) M ≃ₗ[Localization.AtPrime p] N :=
    ((isLocalizedModule_iff_isBaseChange p.primeCompl (Localization.AtPrime p) _).1 hg).equiv
  exact ⟨ModuleCat.of R M, hM, ⟨ObjectProperty.isoMk _
    (e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso i.toModuleIso)⟩⟩

section SingularityCategory

variable {D : Type*} [Category* D]

/-- An object of `Dᵇ(mod R)` is zero in the singularity category if and only if it is perfect
([Stacks, Tag 05RK], AxiomMath's
`CategoryTheory.ObjectProperty.kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel`). -/
theorem isZero_obj_iff_isPerfect (q : (boundedFinite R).FullSubcategory ⥤ D)
    [q.IsLocalization ((perfectComplexes R).inverseImage (boundedFinite R).ι).trW]
    (X : (boundedFinite R).FullSubcategory) :
    IsZero (q.obj X) ↔ IsPerfect X.obj := by
  let P := (perfectComplexes R).inverseImage (boundedFinite R).ι
  have : P.IsStableUnderRetracts := isStableUnderRetracts_inverseImage _ _
  obtain ⟨h₁, h₂⟩ := kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel P q
  refine ⟨fun h ↦ ?_, fun h ↦ h₂.1.2.2.2 X h⟩
  obtain ⟨X', hX'⟩ := (h₁ X).1 h
  rw [isoClosure_eq_self] at hX'
  exact P.prop_of_retract (BinaryBiproduct.bicone X X').retract_left hX'

/-- The singularity category of `R_p` is zero if and only if `R_p` is regular. -/
theorem forall_isZero_iff_isRegularLocalRing (p : Ideal R) [p.IsPrime]
    (q' : (boundedFinite (Localization.AtPrime p)).FullSubcategory ⥤ D)
    [q'.IsLocalization ((perfectComplexes (Localization.AtPrime p)).inverseImage
      (boundedFinite (Localization.AtPrime p)).ι).trW] :
    (∀ X, IsZero (q'.obj X)) ↔ IsRegularLocalRing (Localization.AtPrime p) := by
  refine ⟨fun h ↦ ?_, fun _ X ↦ (isZero_obj_iff_isPerfect q' X).2 ?_⟩
  · exact isRegularLocalRing_of_isPerfect_derivedLocalization_quotient p
      ((isZero_obj_iff_isPerfect q' ((boundedLocalization p).obj (boundedFiniteSingle
        (ModuleCat.of R (R ⧸ p)) (inferInstanceAs (Module.Finite R (R ⧸ p)))))).1 (h _))
  · obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hfin⟩ := X.property
    have : IsRegularRing (Localization.AtPrime p) :=
      (IsLocalRing.isRegularRing_tfae.out 1 3).1 ‹_›
    exact (isPerfectModule_iff_finite_and_isPerfect_iff_bounded_finiteCohomology.{u, u}.2 _).2
      ⟨⟨a, (DerivedCategory.isGE_iff _ a).2 ha⟩, ⟨b, (DerivedCategory.isLE_iff _ b).2 hb⟩, hfin⟩

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (q : (boundedFinite R).FullSubcategory ⥤ D) [q.CommShift ℤ] [q.IsTriangulated]
  [q.IsLocalization ((perfectComplexes R).inverseImage (boundedFinite R).ι).trW]

/-- If `G` generates `D_sg(R)`, then a thick subcategory of `Dᵇ(mod R)` which contains `G` and the
perfect complexes is everything. -/
theorem prop_of_generates_singularityCategory (G : (boundedFinite R).FullSubcategory)
    (hG : (singleton (q.obj G)).triangEnvelope = ⊤)
    (N : ObjectProperty (boundedFinite R).FullSubcategory) [N.IsTriangulated]
    [N.IsStableUnderRetracts] (hN : ∀ X, IsPerfect X.obj → N X) (h : N G)
    (X : (boundedFinite R).FullSubcategory) : N X := by
  have : ((perfectComplexes R).inverseImage (boundedFinite R).ι).IsStableUnderRetracts :=
    isStableUnderRetracts_inverseImage _ _
  exact prop_of_triangEnvelope_singleton_obj_eq_top
    (K := (perfectComplexes R).inverseImage (boundedFinite R).ι) q hG N hN h X

variable {D' : Type*} [Category* D'] [HasZeroObject D'] [HasShift D' ℤ] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  (p : Ideal R) [p.IsPrime]
  (q' : (boundedFinite (Localization.AtPrime p)).FullSubcategory ⥤ D') [q'.CommShift ℤ]
  [q'.IsTriangulated] [q'.IsLocalization ((perfectComplexes (Localization.AtPrime p)).inverseImage
    (boundedFinite (Localization.AtPrime p)).ι).trW]

/-- **If `G` generates `D_sg(R)`, then `G_p` generates `D_sg(R_p)`.**  Every object of `D_sg(R)` is
finitely built from `G`, so `X_p` is finitely built from `G_p` in `D_sg(R_p)` for every `X` in
`Dᵇ(mod R)`, and `Dᵇ(mod R_p)` is finitely built from the modules `M_p` for `M` finite over `R`. -/
theorem triangEnvelope_singleton_boundedLocalization_eq_top (G : (boundedFinite R).FullSubcategory)
    (hG : (singleton (q.obj G)).triangEnvelope = ⊤) :
    (singleton (q'.obj ((boundedLocalization p).obj G))).triangEnvelope = ⊤ := by
  let P' := (perfectComplexes (Localization.AtPrime p)).inverseImage
    (boundedFinite (Localization.AtPrime p)).ι
  have : IsTriangulated D' := Triangulated.Localization.isTriangulated q' P'.trW
  let E := (singleton (q'.obj ((boundedLocalization p).obj G))).triangEnvelope
  let N := E.inverseImage q'
  let N₀ := N.inverseImage (boundedLocalization p)
  have : N.IsStableUnderRetracts := isStableUnderRetracts_inverseImage _ _
  have : N₀.IsStableUnderRetracts := isStableUnderRetracts_inverseImage _ _
  have hN₀ := prop_of_generates_singularityCategory q G hG N₀
    (fun X hX ↦ E.prop_of_isZero ((isZero_obj_iff_isPerfect q' _).2
      (isPerfect_derivedExtensionScalars.{u, u, u} _ _ hX))) (le_triangEnvelope _ _ (by simp))
  have hN (X : (boundedFinite (Localization.AtPrime p)).FullSubcategory) : N X := by
    let M (i : ℤ) : (boundedFinite (Localization.AtPrime p)).FullSubcategory :=
      boundedFiniteSingle ((DerivedCategory.homologyFunctor _ i).obj X.obj) (X.property.2 i)
    refine (triangEnvelope_le_iff _).2 ?_ X (triangEnvelope_of_triangEnvelope_map_ι _ (ofObj M)
      ((triangEnvelope_le_iff _).2 ?_ _
        (DerivedCategory.triangEnvelope_singleFunctor_homology X.property.1)))
    · rintro _ ⟨i⟩
      obtain ⟨M₀, hM₀, ⟨e⟩⟩ := exists_boundedLocalization_obj_single_iso p _ (X.property.2 i)
      exact N.prop_of_iso e (hN₀ _)
    · rintro _ ⟨i⟩
      exact le_triangEnvelope _ _ (prop_map_obj _ (boundedFinite (Localization.AtPrime p)).ι
        (ofObj_apply M i))
  have := Localization.essSurj q' P'.trW
  exact top_le_iff.1 fun Y _ ↦ E.prop_of_iso (q'.objObjPreimageIso Y) (hN _)

/-- **Lemma 2.9** ([IT19]), the equality `Reg R = perf G`.  Let `q : Dᵇ(mod R) ⥤ D_sg(R)` be the
Verdier quotient by the perfect complexes.  If `G` generates `D_sg(R)`, then for every prime `p` the
ring `R_p` is regular if and only if `G_p` is perfect: `G_p` generates `D_sg(R_p)`, so this category
is zero if and only if `G_p` is zero in it.

Source statement: If an $R$-complex $G$ generates $\mathsf{D_{sg}}(R)$, then
$\operatorname{Reg} R=\operatorname{perf} G$ and $R$ is J-1. -/
@[paper IT19 "2.9" "Reg R = perf G"]
theorem isRegularLocalRing_iff_mem_perfectLocus (G : (boundedFinite R).FullSubcategory)
    (hG : (singleton (q.obj G)).triangEnvelope = ⊤) (p : PrimeSpectrum R) :
    IsRegularLocalRing (Localization.AtPrime p.asIdeal) ↔ p ∈ spectrumPerfectLocus G.obj := by
  let P' := (perfectComplexes (Localization.AtPrime p.asIdeal)).inverseImage
    (boundedFinite (Localization.AtPrime p.asIdeal)).ι
  let q' := P'.trW.Q
  have h := triangEnvelope_singleton_boundedLocalization_eq_top q p.asIdeal q' G hG
  rw [← forall_isZero_iff_isRegularLocalRing p.asIdeal q', mem_perfectLocus_iff]
  refine ⟨fun h₀ ↦ (isZero_obj_iff_isPerfect q' _).1 (h₀ ((boundedLocalization p.asIdeal).obj G)),
    fun hp X ↦ ?_⟩
  have : P'.IsStableUnderRetracts := isStableUnderRetracts_inverseImage _ _
  exact (isZero_obj_iff_isPerfect q' X).2
    (prop_of_generates_singularityCategory q' _ h P' (fun _ ↦ id) hp X)

/-- **Lemma 2.9** ([IT19]), the openness: if the singularity category of a Noetherian ring `R` has a
generator, then the regular locus of `R` is open, that is, `R` is J-1. -/
@[paper IT19 "2.9" "R is J-1"]
theorem isJ1_of_generates_singularityCategory (G : (boundedFinite R).FullSubcategory)
    (hG : (singleton (q.obj G)).triangEnvelope = ⊤) : IsJ1 R := by
  have h : {x : PrimeSpectrum R | IsRegularLocalRing (Localization.AtPrime x.asIdeal)} =
      spectrumPerfectLocus G.obj := Set.ext (isRegularLocalRing_iff_mem_perfectLocus q G hG)
  rw [IsJ1, h]
  exact isOpen_spectrumPerfectLocus G.property

end SingularityCategory

end DCAG.Perfectness
