/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjGlue/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Comparison
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjGlue.Algebra

/-!
# The relative homogeneous spectrum

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`. The spectra `Proj Γ(U, 𝒜)`, over the
affine opens `U` of `S`, glue to a scheme `Proj_S(𝒜) ⟶ S` ([Stacks, Tag 01NQ]).

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjGlue.chartFunctor`: The functor `U ↦ Proj Γ(U, 𝒜)` on the
  small affine Zariski site of `S`, with the transition morphisms ([Stacks, Tag 01NP]).
* `DCAG.AlgebraicGeometry.RelativeProjGlue.relativeGluingData`: The relative glueing datum of the
  charts `Proj Γ(U, 𝒜)` with their structure morphisms to the affine opens ([Stacks, Tag 01NQ]).
* `DCAG.AlgebraicGeometry.RelativeProjGlue.relativeProj` and
  `DCAG.AlgebraicGeometry.RelativeProjGlue.relativeProjToBase`: the glued scheme and its structure
  morphism to `S`.
* `DCAG.AlgebraicGeometry.RelativeProjGlue.chart`: The chart of the relative homogeneous spectrum
  over an affine open `U` of the base, i.e. the open immersion `Proj Γ(U, 𝒜) ⟶ Proj_S(𝒜)`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjGlue.isOpenImmersion_projMap`: For a graded ring map that
  exhibits `B` as the localization of `A` at an element of degree `0`, the morphism
  `AlgebraicGeometry.Proj.map` is an open immersion.
* `DCAG.AlgebraicGeometry.RelativeProjGlue.opensRange_resMap`: For a basic open `D(f) ⊆ U` of an
  affine open, the image of the transition morphism `Proj Γ(D(f), 𝒜) ⟶ Proj Γ(U, 𝒜)` is the inverse
  image of `D(f)` under the structure morphism.
* `DCAG.AlgebraicGeometry.RelativeProjGlue.isPullback_transition`: For a morphism `U ⟶ V` of
  `AlgebraicGeometry.Scheme.AffineZariskiSite`, the square of the transition morphism, the two
  structure morphisms and the inclusion `U ⊆ V` is cartesian ([Stacks, Tag 01NO]).
* `DCAG.AlgebraicGeometry.RelativeProjGlue.isPullback_chart`: The square of a chart, the inclusion
  of its affine open and the structure morphisms of the chart and of the relative homogeneous
  spectrum is cartesian ([Stacks, Tag 01NQ]).
* `DCAG.AlgebraicGeometry.RelativeProjGlue.chart_relativeProjToBase` and
  `DCAG.AlgebraicGeometry.RelativeProjGlue.transition_comp_chart`: the charts are compatible with
  the structure morphisms and with the transitions.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NP](https://stacks.math.columbia.edu/tag/01NP)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousIdeal
open HomogeneousLocalization TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.RelativeProjGlue

universe u

section General

variable {A B : Type u} {σ τ : Type u}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]
  (ψ : 𝒜 →+*ᵍ ℬ) {s : A} (hs : s ∈ 𝒜 0) [Algebra A B]
  (halg : (algebraMap A B : A →+* B) = ψ.toRingHom) [IsLocalization.Away s B]

include hs halg in
/-- `Spec` of the map of degree-zero localizations induced by a graded localization away from a
degree-zero element is an open immersion. -/
theorem isOpenImmersion_specMap_awayMap {d : ℕ} {h : A} (hh : h ∈ 𝒜 d) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Away.map ψ h))) := by
  let := (Away.map ψ h).toAlgebra
  have := isLocalization_away_map 𝒜 ℬ ψ hs halg hh
  exact IsOpenImmersion.of_isLocalization
    (S := Away ℬ (ψ h)) (fromZeroRingHom 𝒜 (Submonoid.powers h) ⟨s, hs⟩)

include hs halg in
/-- The image of the morphism of spectra given by `A⁰_f → B⁰_{ψ f}` is the basic open of `s / 1`. -/
theorem range_specMap_awayMap {d : ℕ} {h : A} (hh : h ∈ 𝒜 d) :
    Set.range (Spec.map (CommRingCat.ofHom (Away.map ψ h))).base =
      (PrimeSpectrum.basicOpen (fromZeroRingHom 𝒜 (Submonoid.powers h) ⟨s, hs⟩) :
        Set (PrimeSpectrum (Away 𝒜 h))) := by
  let := (Away.map ψ h).toAlgebra
  have := isLocalization_away_map 𝒜 ℬ ψ hs halg hh
  exact PrimeSpectrum.localization_away_comap_range (Away ℬ (ψ h)) _

omit [Algebra A B] in
/-- For `f` homogeneous of positive degree, the square of `AlgebraicGeometry.Proj.map ψ` and the
morphism of spectra given by `A⁰_f → B⁰_{ψ f}`, along the two chart immersions, is cartesian. -/
theorem isPullback_awayι_map (hψ : irrelevant ℬ ≤ (irrelevant 𝒜).map ψ)
    {d : ℕ} (hd : 0 < d) {h : A} (hh : h ∈ 𝒜 d) :
    IsPullback (Spec.map (CommRingCat.ofHom (Away.map ψ h)))
      (Proj.awayι ℬ (ψ h) (ψ.map_mem hh) hd) (Proj.awayι 𝒜 h hh hd) (Proj.map ψ hψ) := by
  refine IsOpenImmersion.isPullback _ _ _ _ (Proj.awayι_comp_map ψ hψ hd h hh) ?_
  rw [Proj.opensRange_awayι, Proj.opensRange_awayι, Proj.map_preimage_basicOpen]

include hs halg in
/-- For a graded ring map that exhibits `B` as the localization of `A` at an element of degree `0`,
the morphism `AlgebraicGeometry.Proj.map` is an open immersion. -/
theorem isOpenImmersion_projMap (hψ : irrelevant ℬ ≤ (irrelevant 𝒜).map ψ) :
    IsOpenImmersion (Proj.map ψ hψ) := by
  refine IsZariskiLocalAtTarget.of_openCover (Proj.affineOpenCover 𝒜).openCover fun i ↦ ?_
  have hpb := (isPullback_awayι_map 𝒜 ℬ ψ hψ i.1.2 i.2.2).flip
  have hu := IsPullback.of_hasPullback (Proj.map ψ hψ) (Proj.awayι 𝒜 (i.2 : A) i.2.2 i.1.2)
  have h2 : IsOpenImmersion ((IsPullback.isoIsPullback _ _ hu hpb).hom ≫
      Spec.map (CommRingCat.ofHom (Away.map ψ (i.2 : A)))) :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @IsOpenImmersion) _ _).mpr
      (isOpenImmersion_specMap_awayMap 𝒜 ℬ ψ hs halg i.2.2)
  have h4 : IsOpenImmersion (pullback.snd (Proj.map ψ hψ)
      (Proj.awayι 𝒜 (i.2 : A) i.2.2 i.1.2)) :=
    (IsPullback.isoIsPullback_hom_snd (Proj ℬ) _ hu hpb) ▸ h2
  exact h4

end General

section Relative

variable {S : Scheme.{u}} (𝒜 : GradedAlgebra S)

/-- The transition morphism of a quasi-coherent graded algebra along a basic open inclusion of
affine opens is an open immersion. See also [EGA, II 3.1.1]. -/
instance isOpenImmersion_resMap (U : S.AffineZariskiSite) (f : Γ(S, U.toOpens)) :
    IsOpenImmersion (𝒜.resMap U f) := by
  rw [𝒜.resMap_eq_map U f]
  let := 𝒜.algebra (U := U.basicOpen f) (V := U) (S.basicOpen_le f)
  have := 𝒜.isLocalization U f
  exact isOpenImmersion_projMap _ _ _ (𝒜.str_mem U f)
    (𝒜.algebraMap_eq (U := U.basicOpen f) (V := U) (S.basicOpen_le f)) _

/-- The structure morphism with values in the part of degree zero, as an element with its membership
proof. -/
theorem strZero_eq (U : S.AffineZariskiSite) (f : Γ(S, U.toOpens)) :
    𝒜.strZero U f = ⟨𝒜.str U f, 𝒜.str_mem U f⟩ :=
  Subtype.ext (𝒜.coe_strZero_apply U f)

/-- On the standard chart `D₊(h)` of `Proj Γ(U, 𝒜)`, the inverse image of a basic open `D(f) ⊆ U`
under the structure morphism is the basic open of `f / 1`. -/
theorem awayι_preimage_toBase_preimage_basicOpen (U : S.AffineZariskiSite)
    (f : Γ(S, U.toOpens)) {d : ℕ} (hd : 0 < d) {h : 𝒜.ring U} (hh : h ∈ 𝒜.grading U d) :
    Proj.awayι (𝒜.grading U) h hh hd ⁻¹ᵁ (𝒜.toBase U ⁻¹ᵁ S.basicOpen f) =
      PrimeSpectrum.basicOpen
        (fromZeroRingHom (𝒜.grading U) (Submonoid.powers h) (𝒜.strZero U f)) := by
  have key : Proj.awayι (𝒜.grading U) h hh hd ≫ 𝒜.toBase U =
      Spec.map (CommRingCat.ofHom (fromZeroRingHom (𝒜.grading U) (Submonoid.powers h))) ≫
        Spec.map (𝒜.strZero U) ≫ U.2.fromSpec := by
    rw [GradedAlgebra.toBase, Proj.awayι_toSpecZero_assoc]
  rw [← Scheme.Hom.comp_preimage, key]
  simp only [Scheme.Hom.comp_preimage, U.2.fromSpec_preimage_basicOpen,
    SpecMap_preimage_basicOpen]
  exact SpecMap_preimage_basicOpen _ _

/-- The transition morphism of a basic open inclusion on the standard chart of a homogeneous element
of positive degree. -/
theorem awayι_comp_resMap (U : S.AffineZariskiSite) (f : Γ(S, U.toOpens))
    {d : ℕ} (hd : 0 < d) {h : 𝒜.ring U} (hh : h ∈ 𝒜.grading U d) :
    Proj.awayι (𝒜.grading (U.basicOpen f))
        (𝒜.res (U := U.basicOpen f) (V := U) (S.basicOpen_le f) h)
        ((𝒜.res (U := U.basicOpen f) (V := U) (S.basicOpen_le f)).map_mem hh) hd ≫
          𝒜.resMap U f =
      Spec.map (CommRingCat.ofHom (Away.map
          (𝒜.res (U := U.basicOpen f) (V := U) (S.basicOpen_le f)) h)) ≫
        Proj.awayι (𝒜.grading U) h hh hd := by
  rw [𝒜.resMap_eq_map U f]
  exact Proj.awayι_comp_map (𝒜.res (S.basicOpen_le f)) (𝒜.irrelevant_le_map_res U f) hd h hh

/-- For the restriction map of a quasi-coherent graded algebra from an affine open to a basic open
of a section, the chart of the smaller open is the locus where the section is invertible. -/
theorem range_specMap_awayMap_res (U : S.AffineZariskiSite) (f : Γ(S, U.toOpens))
    {d : ℕ} {h : 𝒜.ring U} (hh : h ∈ 𝒜.grading U d) :
    Set.range (Spec.map (CommRingCat.ofHom (Away.map
        (𝒜.res (U := U.basicOpen f) (V := U) (S.basicOpen_le f)) h))).base =
      (PrimeSpectrum.basicOpen (fromZeroRingHom (𝒜.grading U) (Submonoid.powers h)
        (𝒜.strZero U f)) : Set (PrimeSpectrum (Away (𝒜.grading U) h))) := by
  let := 𝒜.algebra (U := U.basicOpen f) (V := U) (S.basicOpen_le f)
  have := 𝒜.isLocalization U f
  rw [strZero_eq 𝒜 U f]
  exact range_specMap_awayMap _ _ _ (𝒜.str_mem U f)
    (𝒜.algebraMap_eq (U := U.basicOpen f) (V := U) (S.basicOpen_le f)) hh

/-- A point of a standard chart of `Proj Γ(U, 𝒜)` over the basic open `D(f)` is in the image of the
transition morphism. -/
theorem mem_range_resMap_of_awayι (U : S.AffineZariskiSite) (f : Γ(S, U.toOpens))
    {d : ℕ} (hd : 0 < d) {h : 𝒜.ring U} (hh : h ∈ 𝒜.grading U d)
    (y : Spec (CommRingCat.of (Away (𝒜.grading U) h)))
    (hy : Proj.awayι (𝒜.grading U) h hh hd y ∈ 𝒜.toBase U ⁻¹ᵁ S.basicOpen f) :
    Proj.awayι (𝒜.grading U) h hh hd y ∈ Set.range (𝒜.resMap U f) := by
  have hmem : y ∈ Proj.awayι (𝒜.grading U) h hh hd ⁻¹ᵁ (𝒜.toBase U ⁻¹ᵁ S.basicOpen f) := hy
  rw [awayι_preimage_toBase_preimage_basicOpen 𝒜 U f hd hh] at hmem
  obtain ⟨z, hz⟩ : y ∈ Set.range (Spec.map (CommRingCat.ofHom (Away.map
      (𝒜.res (U := U.basicOpen f) (V := U) (S.basicOpen_le f)) h))).base := by
    rw [range_specMap_awayMap_res 𝒜 U f hh]
    exact hmem
  refine ⟨Proj.awayι (𝒜.grading (U.basicOpen f))
    (𝒜.res (U := U.basicOpen f) (V := U) (S.basicOpen_le f) h)
    ((𝒜.res (U := U.basicOpen f) (V := U) (S.basicOpen_le f)).map_mem hh) hd z, ?_⟩
  rw [← Scheme.Hom.comp_apply, awayι_comp_resMap 𝒜 U f hd hh, Scheme.Hom.comp_apply, hz]

/-- For a basic open `D(f) ⊆ U` of an affine open, the image of the transition morphism `Proj
Γ(D(f), 𝒜) ⟶ Proj Γ(U, 𝒜)` is the inverse image of `D(f)` under the structure morphism. -/
theorem opensRange_resMap (U : S.AffineZariskiSite) (f : Γ(S, U.toOpens)) :
    (𝒜.resMap U f).opensRange = 𝒜.toBase U ⁻¹ᵁ S.basicOpen f := by
  refine TopologicalSpace.Opens.ext (Set.Subset.antisymm ?_ ?_)
  · rintro x ⟨y, rfl⟩
    change 𝒜.toBase U (𝒜.resMap U f y) ∈ S.basicOpen f
    rw [← Scheme.Hom.comp_apply, 𝒜.resMap_toBase U f, ← 𝒜.toOpen_ι, Scheme.Hom.comp_apply]
    exact (𝒜.toOpen (U.basicOpen f) y).2
  · intro x hx
    obtain ⟨i, y, rfl⟩ : ∃ (i : _) (y : _),
        (Proj.affineOpenCover (𝒜.grading U)).openCover.f i y = x :=
      ⟨_, _, ((Proj.affineOpenCover (𝒜.grading U)).openCover.covers x).choose_spec⟩
    exact mem_range_resMap_of_awayι 𝒜 U f i.1.2 i.2.2 y hx

/-- A morphism of the small affine Zariski site is a basic open inclusion. -/
private theorem exists_basicOpen_eq {U V : S.AffineZariskiSite} (hUV : U ≤ V) :
    ∃ f : Γ(S, V.toOpens), V.basicOpen f = U :=
  hUV.imp fun _ hf ↦ Subtype.ext hf

/-- For a morphism `U ⟶ V` of `AlgebraicGeometry.Scheme.AffineZariskiSite`, the square of the
transition morphism, the two structure morphisms and the inclusion `U ⊆ V` is cartesian ([Stacks,
Tag 01NO]). -/
theorem isPullback_transition {U V : S.AffineZariskiSite} (hUV : U ≤ V)
    (h : U.toOpens ≤ V.toOpens)
    (hdom : mapDomain (𝒜.grading V) (𝒜.grading U) (𝒜.res h) = ⊤) :
    IsPullback (𝒜.transition h hdom) (𝒜.toOpen U) (𝒜.toOpen V) (S.homOfLE h) := by
  obtain ⟨f, rfl⟩ := exists_basicOpen_eq hUV
  have hi : IsOpenImmersion (S.homOfLE h) := inferInstance
  have hoi : IsOpenImmersion (𝒜.transition h hdom) := isOpenImmersion_resMap 𝒜 V f
  refine (@IsOpenImmersion.isPullback _ _ _ _ (𝒜.toOpen (V.basicOpen f))
    (𝒜.transition h hdom) (S.homOfLE h) (𝒜.toOpen V) hoi hi
    (𝒜.transition_toOpen h hdom) ?_).flip
  rw [Scheme.opensRange_homOfLE, ← Scheme.Hom.comp_preimage, 𝒜.toOpen_ι]
  exact (opensRange_resMap 𝒜 V f).symm

/-- The morphism of projective spectra given by a restriction map is defined everywhere, for every
morphism of the small affine Zariski site. -/
theorem mapDomain_res_eq_top_of_le {U V : S.AffineZariskiSite} (hUV : U ≤ V)
    (h : U.toOpens ≤ V.toOpens) :
    mapDomain (𝒜.grading V) (𝒜.grading U) (𝒜.res h) = ⊤ := by
  obtain ⟨f, rfl⟩ := exists_basicOpen_eq hUV
  exact 𝒜.mapDomain_res_eq_top V f

/-- For every morphism of the small affine Zariski site, the irrelevant ideal of the target of the
restriction map lies in the image of that of the source. -/
theorem irrelevant_le_map_res_of_le {U V : S.AffineZariskiSite} (hUV : U ≤ V)
    (h : U.toOpens ≤ V.toOpens) :
    irrelevant (𝒜.grading U) ≤ (irrelevant (𝒜.grading V)).map (𝒜.res h) := by
  obtain ⟨f, rfl⟩ := exists_basicOpen_eq hUV
  exact 𝒜.irrelevant_le_map_res V f

/-- The functor `U ↦ Proj Γ(U, 𝒜)` on the small affine Zariski site of `S`, with the transition
morphisms ([Stacks, Tag 01NP]). -/
def chartFunctor : S.AffineZariskiSite ⥤ Scheme.{u} where
  obj U := 𝒜.projOver U
  map {_U _V} φ := 𝒜.transition (Scheme.AffineZariskiSite.toOpens_mono φ.le)
    (mapDomain_res_eq_top_of_le 𝒜 φ.le _)
  map_id U := 𝒜.transition_id U _
  map_comp {_U _V _W} φ χ :=
    (𝒜.transition_comp (Scheme.AffineZariskiSite.toOpens_mono φ.le)
      (Scheme.AffineZariskiSite.toOpens_mono χ.le)
      (irrelevant_le_map_res_of_le 𝒜 φ.le _) (irrelevant_le_map_res_of_le 𝒜 χ.le _)
      _ _ _).symm

/-- The relative glueing datum of the charts `Proj Γ(U, 𝒜)` with their structure morphisms to the
affine opens ([Stacks, Tag 01NQ]). -/
def relativeGluingData :
    (Scheme.AffineZariskiSite.directedCover S).RelativeGluingData where
  functor := chartFunctor 𝒜
  natTrans :=
    { app := fun U ↦ 𝒜.toOpen U
      naturality := fun {_U _V} φ ↦ 𝒜.transition_toOpen
        (Scheme.AffineZariskiSite.toOpens_mono φ.le)
        (mapDomain_res_eq_top_of_le 𝒜 φ.le _) }
  equifibered := fun {_U _V} φ ↦ isPullback_transition 𝒜 φ.le
    (Scheme.AffineZariskiSite.toOpens_mono φ.le) (mapDomain_res_eq_top_of_le 𝒜 φ.le _)

/-- The relative homogeneous spectrum `Proj_S(𝒜)`, obtained by glueing the charts. -/
abbrev relativeProj : Scheme.{u} := (relativeGluingData 𝒜).glued

/-- The structure morphism `Proj_S(𝒜) ⟶ S`. -/
abbrev relativeProjToBase : relativeProj 𝒜 ⟶ S := (relativeGluingData 𝒜).toBase

/-- The diagram of the charts is locally directed. -/
instance isLocallyDirected_chartFunctor :
    ((relativeGluingData 𝒜).functor ⋙ Scheme.forget).IsLocallyDirected :=
  Scheme.Cover.RelativeGluingData.instIsLocallyDirectedI₀CompFunctorForgetOfIsThin ..

/-- The chart of the relative homogeneous spectrum over an affine open `U` of the base, i.e. the
open immersion `Proj Γ(U, 𝒜) ⟶ Proj_S(𝒜)`. -/
abbrev chart (U : S.AffineZariskiSite) : 𝒜.projOver U ⟶ relativeProj 𝒜 :=
  colimit.ι (relativeGluingData 𝒜).functor U

/-- The chart over an affine open is compatible with the structure morphisms to the base. -/
theorem chart_relativeProjToBase (U : S.AffineZariskiSite) :
    chart 𝒜 U ≫ relativeProjToBase 𝒜 = 𝒜.toBase U :=
  ((relativeGluingData 𝒜).ι_toBase U).trans (𝒜.toOpen_ι U)

/-- The square of a chart, the inclusion of its affine open and the structure morphisms of the chart
and of the relative homogeneous spectrum is cartesian ([Stacks, Tag 01NQ]). -/
theorem isPullback_chart (U : S.AffineZariskiSite) :
    IsPullback (𝒜.toOpen U) (chart 𝒜 U) U.toOpens.ι (relativeProjToBase 𝒜) :=
  (relativeGluingData 𝒜).isPullback_natTrans_ι_toBase U

/-- The charts are compatible with the transition morphisms. -/
theorem transition_comp_chart {U V : S.AffineZariskiSite} (φ : U ⟶ V) :
    𝒜.transition (Scheme.AffineZariskiSite.toOpens_mono φ.le)
        (mapDomain_res_eq_top_of_le 𝒜 φ.le _) ≫ chart 𝒜 V = chart 𝒜 U :=
  colimit.w (relativeGluingData 𝒜).functor φ

end Relative

end DCAG.AlgebraicGeometry.RelativeProjGlue
