/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupStrictTransformSeparation
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupCompositeCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformEtaleChartSubspace
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.OpenSubspaceFactorization
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ClosedSubspaceExtension
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.OpenImmersionAfterBlowup
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RangeOfMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleChartsAtPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseOpenChartSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOpenOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ApproximationQcqsRestrict
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StrictTransformIsoNearClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringAffineCharts
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.FlatIsomorphism
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqsAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedModulePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.RelativeDualizingComplexUniqueness
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDualGlobalFunctoriality
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.PseudoCoherent.TriangulatedSubcategory
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locus.Affine

/-!
# The perfect locus of a pseudo-coherent object of an algebraic space

[Nee23, Lemma 5.14], for algebraic spaces, in the form used for [Nee23, Lemma 5.20 (i)]
([GL26, Lemma 2.23], `lem:neeman188`, second part, case (1)).

For `C ∈ D(𝒪_Z)` on an algebraic space `Z`, the **perfect locus** `perfectLocus C ⊂ |Z|` is
the set of points lying in the image of an étale morphism `e : h_T ⟶ Z` from an object of the
site with `Le^*C` perfect.

## Main definitions

* `perfectLocus`: the perfect locus of `C`, rendered by étale neighbourhoods.
* `perfectLocusSpace`, `perfectLocusι`: the open subspace `V ⊂ Z` with `|V| = perfectLocus C`
  and its open immersion into `Z`.

## Main results

* `isOpen_perfectLocus`: it is open (the image of an étale morphism is open, Stacks 03IR);
* `isPerfect_pull_perfectLocusι`: `C` is perfect on the open subspace `V ⊂ Z` with
  `|V| = perfectLocus C`;
* `range_pointsMap_subset_perfectLocus` (**Lemma 5.14**): if `Z` is locally Noetherian and `C` is
  quasi-coherent, pseudo-coherent and bounded below, then every morphism `v : Y ⟶ Z` of algebraic
  spaces with `Lv^*C` perfect maps `|Y|` into the perfect locus;
* `exists_lift_perfectLocusι`: such a `v` factors through `V ⟶ Z`;
* `exists_isQuasiCompactSpace_lift_isPerfect_of_range_subset`: a morphism from a quasi-compact space
  into the perfect locus factors through a quasi-compact open subspace on which `C` is perfect;
* `exists_isQuasiCompactSpace_lift_isPerfect`: for `Y` quasi-compact, `v` factors through a
  quasi-compact open subspace `j : V ⟶ Z` with `Lj^*C` perfect.

## Implementation notes

`C` is perfect on its locus (`isPerfect_pull_perfectLocusι`): Stacks 03BZ for the subspace;
perfectness descends along the jointly surjective étale family of the witnesses, AxiomMath's
`isPerfect_of_forall_isPerfect_etaleRestrict`.

The proof of Lemma 5.14 uses Stacks 03FX, 03H4, 066E, 08H6 and 0BYP.

**The statement and [Nee23, Lemma 5.14].**  The locus is defined by étale neighbourhoods on which
`C` is perfect, the form used for [Nee23, Lemma 5.20 (i)]; in [Nee23] it is the union of the sets
`V_n` of points admitting a flat neighbourhood on which `C` has Tor amplitude in `[-n, ∞)`, and the
two agree by `isOpen_and_iUnion_torAmplitudeLocus` (`TorAmplitudeSpace.lean`).  Here `C` is bounded
below (`C ∈ D^{≥ c}`, used by Stacks 0BYP), `Z` is locally Noetherian, which gives Stacks 066E on
the affine charts, and `v` is arbitrary: the ring-level argument,
`exists_away_isPerfect_of_isPerfect_baseChange`, uses only that a field extension is faithfully
flat.

Boundedness: `C ∈ D^{≥ c}` is a hypothesis; the pullback along the étale chart `s` stays in
`D^{≥ c}` (étale pullback is exact on homology); no boundedness is claimed for the pullback along
`v`, which is assumed perfect.

## References

* [Nee23, Lemma 5.14].
* [GL26, Lemma 2.23] (`lem:neeman188`); [Nee23, Lemma 5.20].
* Stacks Project, tags 03BZ, 03FX, 03H4, 03IR, 066E, 08H6, 0BYP.

## Tags

perfect locus, perfect complex, pseudo-coherent, algebraic space, étale neighbourhood
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.Perfectness

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For a morphism `f : X ⟶ Y` from an affine scheme, a point `x ∈ X` and `t ∈ Γ(Y)` outside
the contraction of the prime of `x`, the image `f(x)` lies in the basic open `D(t)`. -/
theorem mem_basicOpen_of_notMem_comap_primeIdealOf {X Y : Scheme.{u}} [IsAffine X] (f : X ⟶ Y)
    (x : X) (t : Γ(Y, ⊤))
    (ht : t ∉ ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal.comap f.appTop.hom) :
    f x ∈ Y.basicOpen t := by
  have hx : (isAffineOpen_top X).fromSpec ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩) ∈
      X.basicOpen (f.appTop t) := by
    change _ ∈ (isAffineOpen_top X).fromSpec ⁻¹ᵁ X.basicOpen (f.appTop t)
    rw [(isAffineOpen_top X).fromSpec_preimage_basicOpen]
    exact (PrimeSpectrum.mem_basicOpen _ _).2 (by simpa [Ideal.mem_comap] using ht)
  rw [(isAffineOpen_top X).fromSpec_primeIdealOf ⟨x, trivial⟩] at hx
  rw [← Scheme.preimage_basicOpen_top] at hx
  exact hx

variable {B S hS}

section Locus

variable {Z : AlgebraicSpaces B S hS}
  (C : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.1 Z.2))

/-- **The perfect locus** of `C ∈ D(𝒪_Z)` ([Nee23, Lemma 5.14], rendered by étale neighbourhoods):
the points of `Z` in the image of an étale morphism `e : h_T ⟶ Z` from an object of the site along
which `C` pulls back to a perfect object. -/
def perfectLocus :
    Set (points B S hS Z.1) :=
  {z | ∃ (T : BigFppfOver B S hS) (e : yoneda.obj T ⟶ Z.1),
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf e ∧
    z ∈ Set.range (pointsMap B S hS _ e) ∧
    (smallEtaleRingedSite B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS
        (ObjectProperty.homMk e : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ :
          AlgebraicSpaces B S hS) ⟶ Z)).obj C)}

variable {C} in
/-- **Perfectness on an open of an étale chart**: if `s : h_U ⟶ Z` is étale and `Ls^*C` is perfect
on the open subscheme `D ⊆ U`, then `s` maps the points of `D` into the perfect locus of `C`.  The
étale neighbourhood is AxiomMath's `openChart`, with points `range_pointsMap_openChart`. -/
theorem pointsMap_mem_perfectLocus_of_isPerfect_openSubHom {U : BigFppfOver B S hS}
    {s : yoneda.obj U ⟶ Z.1} (hs : IsEtale B S hS s)
    (D : ((BigFppfOver.toScheme B S hS).obj U).Opens)
    (hD : (smallEtaleRingedSite B S hS (yoneda.obj (openSub U D))
      (isAlgebraicSpace_yoneda B S hS _)).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS (openSubHom U D))).obj
        ((smallEtaleDerivedModulePullback B S hS
          (ObjectProperty.homMk s : (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ :
            AlgebraicSpaces B S hS) ⟶ Z)).obj C)))
    (w : points B S hS (yoneda.obj U)) (hw : pointsToScheme B S hS U w ∈ D) :
    pointsMap B S hS _ s w ∈ perfectLocus C := by
  let V : SmallEtale B S hS Z.1 :=
    ⟨CostructuredArrow.mk s, (isEtale_iff_presheaf_of_yoneda B S hS s).1 hs⟩
  refine ⟨openSub U D, yoneda.map (openSubHom U D) ≫ s, (openChart B S hS Z.1 V D).property,
    (range_pointsMap_openChart V D).symm.subset ⟨w, hw, rfl⟩,
    RingedSite.IsPerfect.of_iso _ hD ?_⟩
  exact (smallEtaleDerivedModulePullbackCompIso B S hS _ _).app C ≪≫
    (smallEtaleDerivedModulePullbackCongr B S hS (ObjectProperty.hom_ext _ rfl)).app C

/-- **The perfect locus is open** ([Nee23, Lemma 5.14]): it is a union of images of étale morphisms,
which are open (Stacks 03IR). -/
theorem isOpen_perfectLocus :
    IsOpen (perfectLocus C) := by
  refine isOpen_iff_forall_mem_open.2 fun z hz ↦ ?_
  obtain ⟨T, e, he, hzr, hC⟩ := hz
  exact ⟨_, fun z' hz' ↦ ⟨T, e, he, hz', hC⟩,
    isOpen_range_pointsMap_of_isEtale B S hS e (isAlgebraicSpace_yoneda B S hS T) Z.2
      (isEtale_of_presheaf_etale B S hS he), hzr⟩

/-- The open subspace of `Z` whose points are the perfect locus of `C`. -/
def perfectLocusSubfunctor :
    Subfunctor Z.1 :=
  openSubspaceOfPoints B S hS Z.1 (perfectLocus C)

/-- The perfect locus of an object `C ∈ D(𝒪_Z)` is an open subspace of `Z`. -/
theorem isOpenSubspace_perfectLocus :
    IsOpenSubspace B S hS (perfectLocusSubfunctor C) :=
  isOpenSubspace_openSubspaceOfPoints B S hS Z.2 _ (isOpen_perfectLocus C)

/-- The perfect locus of `C` as an algebraic space.  An abbreviation, so that the inclusion of its
underlying sheaf into that of `Z` is found to be a monomorphism. -/
abbrev perfectLocusSpace :
    AlgebraicSpaces B S hS :=
  ⟨(perfectLocusSubfunctor C).toFunctor, (isOpenSubspace_perfectLocus C).1⟩

/-- The open immersion of the perfect locus of `C` into `Z`. -/
def perfectLocusι :
    perfectLocusSpace C ⟶ Z :=
  ObjectProperty.homMk (perfectLocusSubfunctor C).ι

/-- The inclusion of the perfect locus of `C` into `Z` is an open immersion. -/
theorem isOpenImmersion_perfectLocusι :
    IsOpenImmersion B S hS (perfectLocusι C).hom :=
  (isOpenSubspace_perfectLocus C).2

/-- **Étale charts of the perfect locus**: every point of the open subspace `V` of the perfect locus
of `C` is in the image of an étale morphism `f : h_T ⟶ V` along which the restriction of `C` to `V`
is perfect: the étale witness at the point factors through `V`. -/
theorem exists_isEtale_isPerfect_pull_perfectLocusι (x : points B S hS (perfectLocusSpace C).1) :
    ∃ (T : BigFppfOver B S hS) (f : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ :
        AlgebraicSpaces B S hS) ⟶ perfectLocusSpace C) (y : points B S hS (yoneda.obj T)),
      IsEtale B S hS f.hom ∧ pointsMap B S hS _ f.hom y = x ∧
      (smallEtaleRingedSite B S hS (yoneda.obj T) (isAlgebraicSpace_yoneda B S hS T)).IsPerfect
        ((smallEtaleDerivedModulePullback B S hS f).obj
          ((smallEtaleDerivedModulePullback B S hS (perfectLocusι C)).obj C)) := by
  have hx : pointsMap B S hS _ (perfectLocusSubfunctor C).ι x ∈ perfectLocus C := by
    rw [← range_pointsMap_ι_openSubspaceOfPoints B S hS (perfectLocus C)]
    exact ⟨x, rfl⟩
  obtain ⟨T, e, he, ⟨y, hy⟩, hC⟩ := hx
  have hle : Subfunctor.range e ≤ perfectLocusSubfunctor C :=
    range_le_openSubspaceOfPoints_of_range_subset B S hS _ _ fun z hz ↦ ⟨T, e, he, hz, hC⟩
  let f : (⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ : AlgebraicSpaces B S hS) ⟶
      perfectLocusSpace C := ObjectProperty.homMk (Subfunctor.lift e hle)
  have hfι : f ≫ perfectLocusι C = ObjectProperty.homMk e :=
    ObjectProperty.hom_ext _ (Subfunctor.lift_ι e hle)
  refine ⟨T, f, y, isEtale_of_presheaf_etale B S hS
    (MorphismProperty.presheaf_of_comp_mono _ (m := (perfectLocusSubfunctor C).ι)
      ((Subfunctor.lift_ι e hle).symm ▸ he)),
    pointsMap_injective_of_mono B S hS (perfectLocusSubfunctor C).ι ?_,
    RingedSite.IsPerfect.of_iso _ hC ?_⟩
  · rw [← pointsMap_comp_apply]
    exact (congrArg (fun φ ↦ pointsMap B S hS _ φ y) (Subfunctor.lift_ι e hle)).trans hy
  · exact ((smallEtaleDerivedModulePullbackCongr B S hS hfι).app C).symm ≪≫
      ((smallEtaleDerivedModulePullbackCompIso B S hS f (perfectLocusι C)).app C).symm

/-- **`C` is perfect on its perfect locus**: the witnesses `e : h_T ⟶ Z` of the definition factor
through the open subspace `V` and form a jointly surjective étale family over it, along which
the restriction of `C` is perfect; perfectness descends (AxiomMath's
`isPerfect_of_forall_isPerfect_etaleRestrict`). -/
theorem isPerfect_pull_perfectLocusι :
    (smallEtaleRingedSite B S hS (perfectLocusSpace C).1 (perfectLocusSpace C).2).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS (perfectLocusι C)).obj C) := by
  choose T f y hf hy hC using exists_isEtale_isPerfect_pull_perfectLocusι C
  exact isPerfect_of_forall_isPerfect_etaleRestrict B S hS _ f hf (fun x ↦ ⟨x, y x, hy x⟩) _
    fun x ↦ RingedSite.IsPerfect.of_iso _ (hC x)
      ((smallEtaleDerivedModulePullbackIsoEtale B S hS (f x) (hf x)).app _)

/-- **[Nee23, Lemma 5.14]** (for algebraic spaces, in the form used for [Nee23, Lemma 5.20 (i)]):
let `Z` be a locally Noetherian algebraic space and `C ∈ D_qc(Z)` pseudo-coherent with `Hⁱ(C) = 0`
for `i < c`. If `v : Y ⟶ Z` is a morphism of algebraic spaces with `Lv^*C` perfect, then `v` maps
`|Y|` into the perfect locus of `C`.

The locus is defined by étale neighbourhoods, and `C` need only be bounded below and `v` need not be
flat (module docstring, "The statement and [Nee23, Lemma 5.14]"). -/
theorem range_pointsMap_subset_perfectLocus
    (hZN : HasEtaleLocalProperty B S hS Z.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (hCq : QcohDerived B S hS Z C)
    (hCpc : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent C) (c : ℤ) (hCc : C.IsGE c)
    {Y : AlgebraicSpaces B S hS} (v : Y ⟶ Z)
    (hv : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS v).obj C)) :
    Set.range (pointsMap B S hS Y.1 v.hom) ⊆ perfectLocus C := by
  rintro _ ⟨y, rfl⟩
  -- affine étale charts `s : h_U ⟶ Z`, `a : h_W ⟶ Y` and `g : W ⟶ U` over `v`
  obtain ⟨U, W, s, a, g, w, hUa, hWa, hs, -, hsq, rfl⟩ := exists_affine_etale_charts_over v y
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    (exists_atlas_iff_forall_etale B S hS Z.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)
      Z.2).mp hZN U s ((isEtale_iff_presheaf_of_yoneda B S hS s).1 hs)
  have : IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let sS : (⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ : AlgebraicSpaces B S hS) ⟶ Z :=
    ObjectProperty.homMk s
  let aY : (⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩ : AlgebraicSpaces B S hS) ⟶ Y :=
    ObjectProperty.homMk a
  have hcomm : aY ≫ v = representedSpaceMap B S hS g ≫ sS := ObjectProperty.hom_ext _ hsq
  -- `Lg^*(Ls^*C)` is a pullback of `Lv^*C`, hence perfect
  have hE := RingedSite.IsPerfect.of_iso _ (isPerfect_smallEtaleDerivedModulePullback aY _ hv)
    ((smallEtaleDerivedPullbackSquareIso B S hS sS v _ _ hcomm.symm).app C)
  -- the sections of `Ls^*C` are pseudo-coherent and bounded below (Stacks 066E)
  have hEq := derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ sS C hCq
  obtain ⟨hKpc, hKc⟩ := isPseudoCoherent_sections_and_isGE B S hS _ hEq
    (isPseudoCoherent_smallEtaleDerivedModulePullback sS C hCpc) c
    ((DerivedCategory.isGE_iff _ c).1
      (isGE_smallEtaleDerivedModulePullback_obj_of_isEtale sS hs C c hCc))
  -- a basic open of `U` through `g(w)` on which `Ls^*C` is perfect (Stacks 0BYP)
  obtain ⟨t, ht, hperf⟩ := exists_basicOpen_isPerfect B S hS g _ hEq hKpc ⟨c, hKc⟩ hE
    ((isAffineOpen_top _).primeIdealOf ⟨pointsToScheme B S hS W w, trivial⟩).asIdeal
  rw [← pointsMap_comp_apply, hsq, pointsMap_comp_apply]
  exact pointsMap_mem_perfectLocus_of_isPerfect_openSubHom hs _ hperf _ (by
    rw [pointsToScheme_pointsMap_yoneda]
    exact mem_basicOpen_of_notMem_comap_primeIdealOf _ _ t ht)

/-- **A morphism along which `C` becomes perfect factors through the perfect locus** ([Nee23, Lemma
5.14], with Stacks 03BZ): under the hypotheses of `range_pointsMap_subset_perfectLocus`, `v` factors
through the open immersion `perfectLocusι C`. -/
theorem exists_lift_perfectLocusι
    (hZN : HasEtaleLocalProperty B S hS Z.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (hCq : QcohDerived B S hS Z C)
    (hCpc : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent C) (c : ℤ) (hCc : C.IsGE c)
    {Y : AlgebraicSpaces B S hS} (v : Y ⟶ Z)
    (hv : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS v).obj C)) :
    ∃ v' : Y ⟶ perfectLocusSpace C, v' ≫ perfectLocusι C = v :=
  have h := range_le_openSubspaceOfPoints_of_range_subset B S hS v.hom _
    (range_pointsMap_subset_perfectLocus C hZN hCq hCpc c hCc v hv)
  ⟨ObjectProperty.homMk (Subfunctor.lift v.hom h),
    ObjectProperty.hom_ext _ (Subfunctor.lift_ι v.hom h)⟩

/-- **Compact open neighbourhoods inside the perfect locus**: if `v : Y ⟶ Z` maps the points of a
quasi-compact `Y` into the perfect locus of `C`, then the image of `|Y|` lies in a compact open
subset of the perfect locus: `|Z|` is prespectral (AxiomMath's `prespectralSpace_points`), and
Mathlib's `PrespectralSpace.exists_isCompact_and_isOpen_between` applies. -/
theorem exists_isCompact_isOpen_subset_perfectLocus {Y : AlgebraicSpaces B S hS} (v : Y ⟶ Z)
    (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hv : Set.range (pointsMap B S hS Y.1 v.hom) ⊆ perfectLocus C) :
    ∃ T : Set (points B S hS Z.1), IsOpen T ∧ IsCompact T ∧ T ⊆ perfectLocus C ∧
      Set.range (pointsMap B S hS Y.1 v.hom) ⊆ T := by
  have := prespectralSpace_points B S hS Z.1 Z.2
  have := (isQuasiCompactSpace_iff_compactSpace_points B S hS _ Y.2).1 hYqc
  obtain ⟨T, hTc, hTo, hvT, hT⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (isCompact_range (continuous_pointsMap B S hS v.hom)) (isOpen_perfectLocus C) hv
  exact ⟨T, hTo, hTc, hT, hvT⟩

/-- **A quasi-compact open subspace on which `C` is perfect**: if `v : Y ⟶ Z` maps the points of a
quasi-compact `Y` into the perfect locus of `C`, then `v` factors through a quasi-compact open
subspace `j : V ⟶ Z` with `Lj^*C` perfect. -/
theorem exists_isQuasiCompactSpace_lift_isPerfect_of_range_subset {Y : AlgebraicSpaces B S hS}
    (v : Y ⟶ Z) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hv : Set.range (pointsMap B S hS Y.1 v.hom) ⊆ perfectLocus C) :
    ∃ (V : AlgebraicSpaces B S hS) (j : V ⟶ Z) (v' : Y ⟶ V), IsOpenImmersion B S hS j.hom ∧
      IsQuasiCompactSpace B S hS V.1 ∧ v' ≫ j = v ∧
      (smallEtaleRingedSite B S hS V.1 V.2).IsPerfect
        ((smallEtaleDerivedModulePullback B S hS j).obj C) := by
  obtain ⟨T, hTo, hTc, hTsub, hvT⟩ :=
    exists_isCompact_isOpen_subset_perfectLocus C v hYqc hv
  have hT := isOpenSubspace_openSubspaceOfPoints B S hS Z.2 T hTo
  let V : AlgebraicSpaces B S hS := ⟨(openSubspaceOfPoints B S hS Z.1 T).toFunctor, hT.1⟩
  let j : V ⟶ Z := ObjectProperty.homMk (openSubspaceOfPoints B S hS Z.1 T).ι
  have hle : openSubspaceOfPoints B S hS Z.1 T ≤ perfectLocusSubfunctor C :=
    openSubspaceOfPoints_mono B S hS hTsub
  let k : V ⟶ perfectLocusSpace C := ObjectProperty.homMk (Subfunctor.homOfLe hle)
  have hk : k ≫ perfectLocusι C = j := ObjectProperty.hom_ext _ (Subfunctor.homOfLe_ι hle)
  have hvle := range_le_openSubspaceOfPoints_of_range_subset B S hS v.hom T hvT
  refine ⟨V, j, ObjectProperty.homMk (Subfunctor.lift v.hom hvle), hT.2,
    isQuasiCompactSpace_of_isOpenImmersion_of_isCompact hT.1 _ hT.2
      (by rw [range_pointsMap_ι_openSubspaceOfPoints]; exact hTc),
    ObjectProperty.hom_ext _ (Subfunctor.lift_ι v.hom hvle), ?_⟩
  exact RingedSite.IsPerfect.of_iso _
    (isPerfect_smallEtaleDerivedModulePullback k _ (isPerfect_pull_perfectLocusι C))
    ((smallEtaleDerivedModulePullbackCompIso B S hS k (perfectLocusι C)).app C ≪≫
      (smallEtaleDerivedModulePullbackCongr B S hS hk).app C)

/-- **A quasi-compact open subspace on which `C` is perfect, through which `v` factors** ([Nee23,
Lemma 5.14], in the form used for [Nee23, Lemma 5.20 (i)]): under the hypotheses of
`range_pointsMap_subset_perfectLocus`, with `Y` quasi-compact, `v` factors through a quasi-compact
open subspace `j : V ⟶ Z` with `Lj^*C` perfect. -/
theorem exists_isQuasiCompactSpace_lift_isPerfect
    (hZN : HasEtaleLocalProperty B S hS Z.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (hCq : QcohDerived B S hS Z C)
    (hCpc : (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent C) (c : ℤ) (hCc : C.IsGE c)
    {Y : AlgebraicSpaces B S hS} (v : Y ⟶ Z) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hv : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
      ((smallEtaleDerivedModulePullback B S hS v).obj C)) :
    ∃ (V : AlgebraicSpaces B S hS) (j : V ⟶ Z) (v' : Y ⟶ V), IsOpenImmersion B S hS j.hom ∧
      IsQuasiCompactSpace B S hS V.1 ∧ v' ≫ j = v ∧
      (smallEtaleRingedSite B S hS V.1 V.2).IsPerfect
        ((smallEtaleDerivedModulePullback B S hS j).obj C) :=
  exists_isQuasiCompactSpace_lift_isPerfect_of_range_subset C v hYqc
    (range_pointsMap_subset_perfectLocus C hZN hCq hCpc c hCc v hv)

end Locus

end DCAG.Perfectness
