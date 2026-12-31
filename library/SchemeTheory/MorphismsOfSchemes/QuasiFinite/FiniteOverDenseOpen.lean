/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/QuasiFinite/FiniteOverDenseOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.Dominant.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Defs
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Fibre
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.GenericallyFinite
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.NowhereDenseImage
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.SuitableAffineOpens

/-!
# Morphisms that are finite over a dense open

## Main results

* `AlgebraicGeometry.exists_dense_open_isFinite_of_quasiFinite`: a quasi-finite morphism is finite
  over a dense open of its target.
* `AlgebraicGeometry.exists_dense_open_isFinite`: so is a morphism locally of finite type under
  which exactly the finitely many generic points of the source map to those of the target, if it is
  quasi-compact or separated.

## References

* [Stacks Project, Tag 03I1](https://stacks.math.columbia.edu/tag/03I1)
* [Stacks Project, Tag 03HZ](https://stacks.math.columbia.edu/tag/03HZ)
* [Stacks Project, Tag 0BAI](https://stacks.math.columbia.edu/tag/0BAI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Being finite is Zariski local on the target. -/
private instance isZariskiLocalAtTarget_isFinite :
    IsZariskiLocalAtTarget (@IsFinite : MorphismProperty Scheme.{u}) :=
  DCAG.Morphisms.isFinite_isZariskiLocalAtTarget

/-- Being finite is invariant under isomorphisms. -/
private instance : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{u}) :=
  isZariskiLocalAtTarget_isFinite.toRespects

/-- A morphism finite over the members of a family of opens is finite over their union. -/
private lemma isFinite_restrict_iSup {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type*} (W : ι → Y.Opens) (h : ∀ i, IsFinite (f ∣_ W i)) :
    IsFinite (f ∣_ ⨆ i, W i) := by
  classical
  let V : Y.Opens := ⨆ i, W i
  apply IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsFinite) (fun i => V.ι ⁻¹ᵁ W i)
  · calc
      ⨆ i, V.ι ⁻¹ᵁ W i = V.ι ⁻¹ᵁ V := (Scheme.Hom.preimage_iSup V.ι W).symm
      _ = ⊤ := V.ι_preimage_self
  · intro i
    have hEq : V.ι ''ᵁ (V.ι ⁻¹ᵁ W i) = W i := by
      simpa only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right] using (le_iSup W i)
    let e : Arrow.mk ((f ∣_ V) ∣_ (V.ι ⁻¹ᵁ W i)) ≅ Arrow.mk (f ∣_ W i) :=
      morphismRestrictRestrict f V (V.ι ⁻¹ᵁ W i) ≪≫ morphismRestrictEq f hEq
    exact (MorphismProperty.arrow_mk_iso_iff (P := @IsFinite) e).mpr (h i)

/-- A union of opens that contains all generic points is dense. -/
private lemma dense_iSup_of_mem_genericPoints {Y : Scheme.{u}} (W : genericPoints Y → Y.Opens)
    (h : ∀ η, η.1 ∈ W η) : Dense ((⨆ η, W η : Y.Opens) : Set Y) := by
  apply (dense_iff_closure_eq.mpr (genericPoints.closure (α := Y))).mono
  intro η hη
  exact (le_iSup W ⟨η, hη⟩) (h ⟨η, hη⟩)

/-- A morphism finite over a neighbourhood of every generic point of the target is finite over a
dense open. -/
private lemma exists_dense_open_isFinite_of_near_genericPoints {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hnear : ∀ η : genericPoints Y, ∃ W : Y.Opens, η.1 ∈ W ∧ IsFinite (f ∣_ W)) :
    ∃ V : Y.Opens, Dense (V : Set Y) ∧ IsFinite (f ∣_ V) := by
  classical
  let W (η : genericPoints Y) : Y.Opens := (hnear η).choose
  exact ⟨⨆ η : genericPoints Y, W η,
    dense_iSup_of_mem_genericPoints W fun η => (hnear η).choose_spec.1,
    isFinite_restrict_iSup f W fun η => (hnear η).choose_spec.2⟩

/-- A morphism whose restriction over a dense open is finite over a dense open of it is finite over
a dense open of the target. -/
private lemma exists_dense_open_isFinite_of_restrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    (W : Y.Opens) (hW : Dense (W : Set Y)) (T : W.toScheme.Opens)
    (hT : Dense (T : Set W.toScheme)) (h : IsFinite ((f ∣_ W) ∣_ T)) :
    ∃ V : Y.Opens, Dense (V : Set Y) ∧ IsFinite (f ∣_ V) := by
  refine ⟨W.ι ''ᵁ T, ?_, (MorphismProperty.arrow_mk_iso_iff (P := @IsFinite)
    (morphismRestrictRestrict f W T)).mp h⟩
  have hWrange : DenseRange W.ι := by rwa [DenseRange, Scheme.Opens.range_ι]
  simpa only [Scheme.Hom.coe_image] using hWrange.dense_image W.ι.continuous hT

/-- An open subscheme of a separated scheme is separated. -/
private lemma isSeparated_of_le {Y : Scheme.{u}} {U V : Y.Opens} (h : U ≤ V)
    [V.toScheme.IsSeparated] : U.toScheme.IsSeparated :=
  ⟨by
    rw [← terminal.comp_from (Y.homOfLE h)]
    infer_instance⟩

/-- If the source of a quasi-finite morphism has a separated dense open, the morphism has separated
source over a dense open of the target. -/
private lemma exists_dense_open_isSeparated_preimage {Y X : Scheme.{u}} (f : Y ⟶ X)
    [LocallyOfFiniteType f] [LocallyQuasiFinite f] [QuasiCompact f] [CompactSpace Y] :
    ∃ W : X.Opens, Dense (W : Set X) ∧ (f ⁻¹ᵁ W).toScheme.IsSeparated := by
  obtain ⟨V, hVdense, hVsep⟩ := exists_dense_open_isSeparated Y
  have hDnd : IsNowhereDense ((V : Set Y)ᶜ) :=
    (isClosed_isNowhereDense_iff_compl.mpr ⟨by simpa using V.2, by simpa using hVdense⟩).2
  refine ⟨⟨(closure (f.base '' (V : Set Y)ᶜ))ᶜ, isClosed_closure.isOpen_compl⟩,
    (isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure,
      (isNowhereDense_image_of_quasiFinite f _ V.2.isClosed_compl hDnd).closure⟩).2,
    isSeparated_of_le (V := V) fun y hy => ?_⟩
  by_contra hyV
  exact hy (subset_closure ⟨y, hyV, rfl⟩)

/-- The statement of `exists_dense_open_isFinite_of_quasiFinite` for an affine target. -/
private lemma exists_dense_open_isFinite_of_isAffine_target {Y X : Scheme.{u}} (f : Y ⟶ X)
    [IsAffine X] [LocallyOfFiniteType f] [LocallyQuasiFinite f] [QuasiCompact f] :
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsFinite (f ∣_ U) := by
  have : CompactSpace Y := isCompact_univ_iff.mp <| by
    simpa only [Scheme.Hom.preimage_top, TopologicalSpace.Opens.coe_top] using
      Scheme.Hom.isCompact_preimage f (show IsCompact ((⊤ : X.Opens) : Set X) from isCompact_univ)
  obtain ⟨W, hWdense, _⟩ := exists_dense_open_isSeparated_preimage f
  have hnear : ∀ η : genericPoints W.toScheme,
      ∃ T : W.toScheme.Opens, η.1 ∈ T ∧ IsFinite ((f ∣_ W) ∣_ T) := by
    intro η
    obtain ⟨T, hηT, hfinite⟩ :=
      (finite_preimage_singleton_iff_exists_affine_open_isFinite_restrict (f ∣_ W) η.1 η.2).mp
        ((locallyQuasiFinite_iff_finite_preimage_singleton (f := f ∣_ W)).mp inferInstance η.1)
    exact ⟨T.1, hηT, hfinite⟩
  obtain ⟨T, hTdense, hTfinite⟩ := exists_dense_open_isFinite_of_near_genericPoints (f ∣_ W) hnear
  exact exists_dense_open_isFinite_of_restrict f W hWdense T hTdense hTfinite

/-- A dense open of an open subscheme `A` of `X` is dense in `A` as a subset of `X`. -/
private lemma dense_open_image_subset_closure {X : Scheme.{u}} (A : X.Opens)
    (V : A.toScheme.Opens) (hV : Dense (V : Set A.toScheme)) :
    (A : Set X) ⊆ closure (A.ι ''ᵁ V : X.Opens) := by
  simpa only [hV.closure_eq, Set.image_univ, Scheme.Opens.range_ι, Scheme.Hom.coe_image] using
    image_closure_subset_closure_image A.ι.continuous (s := (V : Set A.toScheme))

/-- **Stacks 03I1.** A quasi-finite morphism of schemes is finite over a dense open of its target.
-/
@[stacks 03I1, stacks 03HZ]
theorem exists_dense_open_isFinite_of_quasiFinite {Y X : Scheme.{u}} (f : Y ⟶ X)
    [LocallyOfFiniteType f] [LocallyQuasiFinite f] [QuasiCompact f] :
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsFinite (f ∣_ U) := by
  classical
  have hUlocal (A : X.affineOpens) :
      ∃ V : A.1.toScheme.Opens, Dense (V : Set A.1.toScheme) ∧
        IsFinite ((f ∣_ (A : X.Opens)) ∣_ V) := by
    let : IsAffine A.1.toScheme := A.2
    exact exists_dense_open_isFinite_of_isAffine_target (f ∣_ (A : X.Opens))
  let Ulocal (A : X.affineOpens) : X.Opens := A.1.ι ''ᵁ (hUlocal A).choose
  refine ⟨⨆ A : X.affineOpens, Ulocal A, ?_, isFinite_restrict_iSup f Ulocal fun A => ?_⟩
  · refine dense_iff_closure_eq.mpr (Set.eq_univ_iff_forall.mpr fun x => ?_)
    obtain ⟨A, hxA⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show x ∈ (⨆ A : X.affineOpens, (A : X.Opens)) from by rw [iSup_affineOpens_eq_top]; simp)
    exact closure_mono (le_iSup Ulocal A)
      (dense_open_image_subset_closure A.1 _ (hUlocal A).choose_spec.1 hxA)
  · exact (MorphismProperty.arrow_mk_iso_iff (P := @IsFinite)
      (morphismRestrictRestrict f A.1 (hUlocal A).choose)).mp (hUlocal A).choose_spec.2

/-- If a scheme has finitely many generic points, each of them has an open neighbourhood without
other generic points whose closure is the irreducible component. -/
@[sga "1 IV 6.3" "special case"]
private lemma exists_open_component_neighborhood {Y : Scheme.{u}}
    (hY : (genericPoints Y).Finite) (η : genericPoints Y) :
    ∃ V : Y.Opens, (η : Y) ∈ V ∧ closure (V : Set Y) = closure ({η.1} : Set Y) ∧
      ∀ ξ : genericPoints Y, ξ.1 ∈ V → ξ = η := by
  have : Finite (genericPoints Y) := hY.to_subtype
  have : Finite (irreducibleComponents Y) := Finite.of_equiv _ (genericPoints.equiv)
  have hc : (irreducibleComponents Y).Finite := Set.toFinite _
  let s : Set Y := ⋃₀ (irreducibleComponents Y \ {closure {η.1}})
  have hs : IsClosed s := by
    dsimp [s]
    rw [Set.sUnion_eq_biUnion]
    exact hc.sdiff.isClosed_biUnion fun Z hZ =>
      isClosed_of_mem_irreducibleComponents Z hZ.1
  let V : Y.Opens := ⟨sᶜ, hs.isOpen_compl⟩
  refine ⟨V, fun ⟨Z, hZ, hηZ⟩ => ?_, ?_, ?_⟩
  · have hsub : closure ({η.1} : Set Y) ⊆ Z :=
      closure_minimal (Set.singleton_subset_iff.mpr hηZ)
        (isClosed_of_mem_irreducibleComponents Z hZ.1)
    exact hZ.2 (Set.Subset.antisymm (η.2.2 hZ.1.1 hsub) hsub)
  · exact closure_sUnion_irreducibleComponents_sdiff_singleton hc _ η.2
  · intro ξ hξ
    have hsub : closure ({ξ.1} : Set Y) ⊆ closure (V : Set Y) :=
      closure_mono (Set.singleton_subset_iff.mpr hξ)
    change closure ({ξ.1} : Set Y) ⊆ closure sᶜ at hsub
    dsimp [s] at hsub
    rw [closure_sUnion_irreducibleComponents_sdiff_singleton hc _ η.2] at hsub
    have heq : closure ({ξ.1} : Set Y) = closure ({η.1} : Set Y) :=
      Set.Subset.antisymm hsub (ξ.2.2 η.2.1 hsub)
    apply genericPoints.component_injective
    exact Subtype.ext heq

/-- Let `f` be separated, and `U` and `V` opens with `f(U) ⊆ V`. If `U ⟶ V` is finite, the inclusion
of `U` in `f⁻¹(V)` is proper. -/
private lemma proper_open_inclusion_of_finite_res {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsSeparated f] (V : Y.Opens) (U : X.Opens) (e : U ≤ f ⁻¹ᵁ V)
    [IsFinite (f.resLE V U e)] : IsProper (X.homOfLE e) := by
  have : IsSeparated (f ∣_ V) := inferInstance
  have : IsProper ((X.homOfLE e) ≫ (f ∣_ V)) := by
    change IsProper (f.resLE V U e)
    infer_instance
  exact IsProper.of_comp (X.homOfLE e) (f ∣_ V)

/-- Let the inclusion of an open `U` in an open `T₀` be proper. An open `T` of `T₀` whose generic
points lie in `U` is contained in `U`. -/
private lemma open_le_of_proper_inclusion_generic {X : Scheme.{u}} (U T₀ T : X.Opens)
    (e : U ≤ T₀) (eT : T ≤ T₀) [IsProper (X.homOfLE e)]
    (hgeneric : ∀ η : X, η ∈ genericPoints X → η ∈ T → η ∈ U) : T ≤ U := by
  have hclosed : IsClosed (Set.range (X.homOfLE e)) :=
    (X.homOfLE e).isClosedMap.isClosed_range
  have hd : Dense (T.ι ⁻¹' genericPoints X) :=
    (dense_iff_closure_eq.mpr (genericPoints.closure (α := X))).preimage
      T.ι.isOpenEmbedding.isOpenMap
  have hsub : T.ι ⁻¹' genericPoints X ⊆
      (X.homOfLE eT) ⁻¹' Set.range (X.homOfLE e) := by
    intro x hx
    refine ⟨⟨x.1, hgeneric x.1 hx x.2⟩, ?_⟩
    exact Subtype.ext ((Scheme.homOfLE_apply e _).trans (Scheme.homOfLE_apply eT x).symm)
  intro x hx
  have hrange : (X.homOfLE eT) ⟨x, hx⟩ ∈ Set.range (X.homOfLE e) := by
    have hcl : closure (T.ι ⁻¹' genericPoints X) ⊆
        (X.homOfLE eT) ⁻¹' Set.range (X.homOfLE e) := by
      simpa only [(hclosed.preimage (X.homOfLE eT).continuous).closure_eq]
        using closure_mono hsub
    exact hcl (hd ⟨x, hx⟩)
  obtain ⟨u, hu⟩ := hrange
  have heq : x = u.1 := by
    have heq := congrArg Subtype.val hu.symm
    exact (Scheme.homOfLE_apply eT ⟨x, hx⟩).symm.trans
      (heq.trans (Scheme.homOfLE_apply e u))
  exact heq ▸ u.2

/-- Let `U ⟶ V` be a finite restriction of `f` to opens of source and target. Then `f` is finite
over every open of `V` whose preimage is contained in `U`. -/
private lemma finite_restrict_of_finite_on_source_open {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) (U : X.Opens) (e : U ≤ f ⁻¹ᵁ V)
    [IsFinite (f.resLE V U e)] (W : Y.Opens) (hWV : W ≤ V)
    (hTU : f ⁻¹ᵁ W ≤ U) : IsFinite (f ∣_ W) := by
  have H : IsPullback (X.homOfLE hTU) (f ∣_ W)
      (f.resLE V U e) (Y.homOfLE hWV) := by
    apply (IsOpenImmersion.isPullback (f ∣_ W) (X.homOfLE hTU)
      (Y.homOfLE hWV) (f.resLE V U e) ?_ ?_).flip
    · apply (cancel_mono V.ι).mp
      simp only [Category.assoc, Scheme.Hom.resLE_comp_ι,
        Scheme.homOfLE_ι, morphismRestrict_ι]
      rw [← Category.assoc, Scheme.homOfLE_ι]
    · ext x
      simp only [Scheme.opensRange_homOfLE, Opens.map_coe, Set.mem_preimage,
        SetLike.mem_coe]
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        Scheme.Hom.resLE_comp_ι]
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsFinite)
    H inferInstance

/-- Let `f` be separated and locally of finite type, such that exactly the finitely many generic
points of the source map to those of the target. Then `f` is finite over a neighbourhood of every
generic point of the target. -/
private lemma finite_near_generic_of_isSeparated {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [IsSeparated f]
    (hX : (genericPoints X).Finite) (hY : (genericPoints Y).Finite)
    (hgeneric : f ⁻¹' genericPoints Y = genericPoints X)
    (η : genericPoints Y) :
    ∃ W : Y.Opens, η.1 ∈ W ∧ IsFinite (f ∣_ W) := by
  have hfib : (f ⁻¹' {η.1}).Finite := hX.subset (by
    intro x hx
    rw [← hgeneric]
    simp [show f x = η.1 by simpa using hx])
  obtain ⟨V, U, hUV, hηV, hfibU, hfin⟩ :=
    (finite_preimage_singleton_iff_exists_affine_opens_isFinite f η.1 η.2).mp hfib
  obtain ⟨V₀, hηV₀, hcl, huniq⟩ := exists_open_component_neighborhood hY η
  let W : Y.Opens := V.1 ⊓ V₀
  have hWV : W ≤ V.1 := inf_le_left
  have hTW : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ V.1 := f.preimage_mono hWV
  have : IsFinite (f.resLE V.1 U.1 hUV) := hfin
  have : IsProper (X.homOfLE hUV) :=
    proper_open_inclusion_of_finite_res f V.1 U.1 hUV
  have hTU : f ⁻¹ᵁ W ≤ U.1 :=
    open_le_of_proper_inclusion_generic U.1 (f ⁻¹ᵁ V.1) (f ⁻¹ᵁ W)
      hUV hTW (by
        intro ξ hξ hξW
        have hξtarget : f ξ ∈ genericPoints Y := by rw [← hgeneric] at hξ; exact hξ
        have hξV₀ : f ξ ∈ V₀ := hξW.2
        have hfη : f ξ = η.1 := congrArg Subtype.val
          (huniq ⟨f ξ, hξtarget⟩ hξV₀)
        exact hfibU (by simp [Set.mem_preimage, hfη]))
  exact ⟨W, ⟨hηV, hηV₀⟩,
    finite_restrict_of_finite_on_source_open f V.1 U.1 hUV W hWV hTU⟩

/-- Let `f` be locally of finite type, such that exactly the generic points of the source map to
those of the target. Then `f` is quasi-finite at all points over generic points. -/
private lemma quasiFiniteAt_of_maps_to_genericPoint {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f]
    (hgeneric : f ⁻¹' genericPoints Y = genericPoints X)
    (η : genericPoints Y) (x : X) (hx : f x = η.1) : f.QuasiFiniteAt x := by
  have hfiber : f ⁻¹' {η.1} ⊆ genericPoints X := by
    rw [← hgeneric]
    intro z hz
    change f z = η.1 at hz
    simp [Set.mem_preimage, hz]
  have hqf : ∀ x : X, f x = η.1 → quasiFiniteAt f x :=
    ((quasiFiniteAt_over_genericPoint_tfae f η.1 η.2).out 1 2).mp hfiber
  exact (hqf x hx).2

/-- A morphism locally of finite type is locally quasi-finite over every open whose preimage lies in
the quasi-finite locus. -/
private lemma locallyQuasiFinite_restrict_of_preimage_le_quasiFiniteLocus
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    (V : Y.Opens) (hV : f ⁻¹ᵁ V ≤ f.quasiFiniteLocus) :
    LocallyQuasiFinite (f ∣_ V) := by
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  apply top_le_iff.mp
  intro x hx
  change (f ∣_ V).QuasiFiniteAt x
  have hqx : f.QuasiFiniteAt ((f ⁻¹ᵁ V).ι x) := hV x.2
  have hh : ((f ⁻¹ᵁ V).ι ≫ f).QuasiFiniteAt x :=
    (Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion).2 hqx
  rw [← morphismRestrict_ι] at hh
  exact (Scheme.Hom.quasiFiniteAt_comp_iff (g := V.ι)).mp hh

/-- Let `f` be quasi-compact and locally of finite type, such that exactly the generic points of the
source map to those of the target. Then `f` is locally quasi-finite over a dense open. -/
private lemma exists_dense_open_locallyQuasiFinite_of_quasiCompact
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f]
    (hgeneric : f ⁻¹' genericPoints Y = genericPoints X) :
    ∃ V : Y.Opens, Dense (V : Set Y) ∧ LocallyQuasiFinite (f ∣_ V) := by
  have hnear (η : genericPoints Y) : ∃ W : Y.Opens, η.1 ∈ W ∧ f ⁻¹ᵁ W ≤ f.quasiFiniteLocus :=
    exists_open_preimage_le_of_fiber_subset f η.2 fun _ hx =>
      quasiFiniteAt_of_maps_to_genericPoint f hgeneric η _ hx
  choose W hηW hW using hnear
  exact ⟨⨆ η, W η, dense_iSup_of_mem_genericPoints W hηW,
    locallyQuasiFinite_restrict_of_preimage_le_quasiFiniteLocus f _
      (by simpa only [Scheme.Hom.preimage_iSup] using iSup_le hW)⟩

/-- **Stacks 0BAI.** Let `f : X ⟶ Y` be locally of finite type, with finitely many generic points of
`X` and `Y`, such that exactly the generic points of `X` map to generic points of `Y`. If `f` is
quasi-compact or separated, it is finite over a dense open of `Y`. -/
@[stacks 0BAI]
theorem exists_dense_open_isFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (hX : (genericPoints X).Finite) (hY : (genericPoints Y).Finite)
    (hgeneric : f ⁻¹' genericPoints Y = genericPoints X)
    (hqc_or_sep : QuasiCompact f ∨ IsSeparated f) :
    ∃ V : Y.Opens, Dense (V : Set Y) ∧ IsFinite (f ∣_ V) := by
  rcases hqc_or_sep with hqc | hsep
  · have : QuasiCompact f := hqc
    obtain ⟨V, hVdense, hVqf⟩ :=
      exists_dense_open_locallyQuasiFinite_of_quasiCompact f hgeneric
    have : LocallyQuasiFinite (f ∣_ V) := hVqf
    have : QuasiCompact (f ∣_ V) := inferInstance
    obtain ⟨W, hWdense, hWfinite⟩ := exists_dense_open_isFinite_of_quasiFinite (f ∣_ V)
    exact exists_dense_open_isFinite_of_restrict f V hVdense W hWdense hWfinite
  · have : IsSeparated f := hsep
    exact exists_dense_open_isFinite_of_near_genericPoints f
      (finite_near_generic_of_isSeparated f hX hY hgeneric)

end AlgebraicGeometry

end
