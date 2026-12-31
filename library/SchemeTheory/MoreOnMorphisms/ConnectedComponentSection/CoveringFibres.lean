/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/CoveringFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.Topology
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.GenericFlatness
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Affine.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Reduction
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# Covering the fibres near the generic point

Let `f : X ⟶ Y` be a finite type morphism of schemes with `Y` irreducible with generic point `η`. If
a family of subsets covers the generic fibre `X_η`, then over some nonempty open subset of `Y` the
closures in `X` of their images cover every fibre. Specializing to the empty family gives: an empty
generic fibre forces every fibre over a nonempty open subset to be empty.

## Main results

* `AlgebraicGeometry.exists_open_fiber_covered_by_closures`: the open subset over which the closures
  cover the fibres.
* `AlgebraicGeometry.exists_opens_subset_range`: an image which contains the generic point contains
  an open neighbourhood of it.

## References

* [Stacks Project, Lemma 37.24.5 (Tag 054Y)](https://stacks.math.columbia.edu/tag/054Y)
* [Stacks Project, Lemma 37.24.1 (Tag 054W)](https://stacks.math.columbia.edu/tag/054W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

namespace AlgebraicGeometry

/-- If `g` is flat over an open `U`, then a specialization `y ⤳ g x` inside `U` lifts to a
specialization `x' ⤳ x` with `g x' = y`. -/
theorem exists_specializes_of_flat_resLE {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.Opens)
    [Flat (g.resLE U (g ⁻¹ᵁ U) le_rfl)] {x : X} {y : Y} (hy : y ∈ U) (hx : g x ∈ U)
    (h : y ⤳ g x) : ∃ x' : X, g x' = y ∧ x' ⤳ x := by
  let gU := g.resLE U (g ⁻¹ᵁ U) le_rfl
  have : Flat gU := ‹_›
  let xU : (g ⁻¹ᵁ U).toScheme := ⟨x, hx⟩
  let ηU : U.toScheme := ⟨y, hy⟩
  have hres (a : (g ⁻¹ᵁ U).toScheme) : (gU a).1 = g a.1 := by
    simpa [gU] using Scheme.Hom.coe_resLE_apply (f := g) (e := le_rfl) a
  have hspecU : ηU ⤳ gU xU := (subtype_specializes_iff _ _).2 (by rwa [hres])
  obtain ⟨xgenU, hgenSpec, hgenMap⟩ := Flat.generalizingMap gU hspecU
  exact ⟨xgenU.1, (hres xgenU).symm.trans (congrArg Subtype.val hgenMap),
    (subtype_specializes_iff xgenU xU).1 hgenSpec⟩

/-- Generic flatness over the reduction `r : Y₀ ⟶ Y`: the base change of `f` to `Y₀` is flat and of
finite presentation over an open subset of `Y₀` which contains the point over `η`. -/
private theorem exists_opens_flat_pullback_nilradical {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] {η : Y} (hη : IsGenericPoint η Set.univ) :
    ∃ (U : Y.nilradical.subscheme.Opens) (η₀ : Y.nilradical.subscheme),
      η₀ ∈ U ∧ Y.nilradical.subschemeι η₀ = η ∧ IsGenericPoint η₀ Set.univ ∧
      letI g := pullback.snd f Y.nilradical.subschemeι
      Flat (g.resLE U (g ⁻¹ᵁ U) le_rfl) ∧
        LocallyOfFinitePresentation (g.resLE U (g ⁻¹ᵁ U) le_rfl) := by
  let r := Y.nilradical.subschemeι
  let g := pullback.snd f r
  have : IsReduced Y.nilradical.subscheme := by
    simpa only [← Scheme.IdealSheafData.vanishingIdeal_top] using
      Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal (X := Y) ⊤
  let F : (pullback f r).Modules := SheafOfModules.unit _
  have : F.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _
  have : F.IsFiniteType := structureSheaf_isFiniteType _
  obtain ⟨U, hU, hflat, hfp, -, -⟩ := exists_dense_open_flat_finitePresentation g F
  let e := (universalHomeomorphism_isHomeomorph r).homeomorph
  have hη₀ : IsGenericPoint (e.symm η) Set.univ := by simpa using hη.image e.symm.continuous
  exact ⟨U, e.symm η, hη₀.mem_of_isOpen_of_nonempty U.2 (hU.nonempty_iff.2 ⟨e.symm η⟩),
    e.apply_symm_apply η, hη₀, hflat, hfp.1⟩

/-- Let `f : X ⟶ Y` be a finite type morphism with `Y` irreducible with generic point `η`. Over some
nonempty open subset of `Y`, every point of `X` specializes from a point over `η`. -/
theorem exists_open_forall_exists_specializes_generic_fiber
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f]
    (η : Y) (hη : IsGenericPoint η Set.univ) :
    ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧ ∀ x : X, f x ∈ V → ∃ x' : X, f x' = η ∧ x' ⤳ x := by
  let r := Y.nilradical.subschemeι
  obtain ⟨U, η₀, hηU, rfl, hη₀, _, -⟩ := exists_opens_flat_pullback_nilradical f hη
  have hr := universalHomeomorphism_isHomeomorph r
  have hw (a) : f (pullback.fst f r a) = r (pullback.snd f r a) := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  have : Surjective r := ⟨hr.surjective⟩
  refine ⟨r '' U, hr.isOpenMap _ U.2, ⟨_, η₀, hηU, rfl⟩, ?_⟩
  rintro x ⟨y₀, hy₀, hxy⟩
  obtain ⟨x₀, rfl⟩ := (pullback.fst f r).surjective x
  obtain rfl : pullback.snd f r x₀ = y₀ := hr.injective ((hw x₀).symm.trans hxy.symm)
  obtain ⟨x', hx', hspec⟩ := exists_specializes_of_flat_resLE (pullback.snd f r) U hηU hy₀
    (hη₀.specializes (Set.mem_univ _))
  exact ⟨_, (hw x').trans (congrArg r hx'), hspec.map (pullback.fst f r).continuous⟩

/-- The generic point of a space is the generic point of each open subset that contains it. -/
private theorem isGenericPoint_subtype {α : Type*} [TopologicalSpace α] {η : α}
    (hη : IsGenericPoint η Set.univ) {V : Set α} (h : η ∈ V) :
    IsGenericPoint (⟨η, h⟩ : V) Set.univ :=
  isGenericPoint_iff_specializes.2 fun y ↦
    ⟨fun _ ↦ trivial, fun _ ↦ (subtype_specializes_iff _ _).2 (hη.specializes (Set.mem_univ y.1))⟩

/-- If a morphism locally of finite type to an irreducible scheme has the generic point `η` in its
image, its image contains an open neighbourhood of `η`. -/
theorem exists_opens_subset_range {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    {η : Y} (hη : IsGenericPoint η Set.univ) (h : η ∈ Set.range f) :
    ∃ V : Y.Opens, η ∈ V ∧ (V : Set Y) ⊆ Set.range f := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨V, hV, hηV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : Y.Opens)) (x := η) trivial
  obtain ⟨W, hW, hxW, (hWV : W ≤ f ⁻¹ᵁ V)⟩ :=
    exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V) (x := x) (show f x ∈ V from hx ▸ hηV)
  have : IsAffine V := hV
  have : IsAffine W := hW
  have hηV' : IsGenericPoint (⟨η, hηV⟩ : V) Set.univ := isGenericPoint_subtype hη hηV
  let q := f.resLE V W hWV
  let r := V.toScheme.nilradical.subschemeι
  let g := pullback.snd q r
  obtain ⟨U, η₀, hηU, hrη, -, _, _⟩ := exists_opens_flat_pullback_nilradical q hηV'
  have hw (a) : q (pullback.fst q r a) = r (g a) := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback (f := q) (g := r)
    (⟨x, hxW⟩ : W) η₀ (Subtype.ext ((Scheme.Hom.coe_resLE_apply f hWV _).trans
      (hx.trans (congrArg Subtype.val hrη).symm)))
  let gU := g.resLE U (g ⁻¹ᵁ U) le_rfl
  have hopen : IsOpen (V.ι '' (r '' (U.ι '' Set.range gU))) :=
    V.ι.isOpenMap _ ((universalHomeomorphism_isHomeomorph r).isOpenMap _
      (U.ι.isOpenMap _ gU.isOpenMap.isOpen_range))
  refine ⟨⟨_, hopen⟩, ⟨_, ⟨_, ⟨_, ⟨⟨z, by simpa [g, hz'] using hηU⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩, ?_⟩
  · exact (congrArg (fun a ↦ (r a).1) ((Scheme.Hom.coe_resLE_apply g le_rfl _).trans hz')).trans
      (congrArg Subtype.val hrη)
  · rintro _ ⟨_, ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(pullback.fst q r a.1).1,
      (Scheme.Hom.coe_resLE_apply f hWV (pullback.fst q r a.1)).symm.trans ?_⟩
    exact congrArg Subtype.val ((hw a.1).trans
      (congrArg r (Scheme.Hom.coe_resLE_apply g le_rfl a).symm))

/-- If a closed subset `T` and an open subset `O` of `X` have a common point over the generic point
`η` of `Y`, they have a common point over every point of some open neighbourhood of `η`. -/
theorem exists_opens_subset_image_inter {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    {η : Y} (hη : IsGenericPoint η Set.univ) (T : Closeds X) (O : X.Opens)
    (h : η ∈ f '' (T ∩ O)) : ∃ V : Y.Opens, η ∈ V ∧ (V : Set Y) ⊆ f '' (T ∩ O) := by
  let i := (Scheme.IdealSheafData.vanishingIdeal T).subschemeι
  have hi : Set.range ((i ⁻¹ᵁ O).ι ≫ i) = (T : Set X) ∩ O := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Hom.coe_preimage, Set.image_preimage_eq_range_inter,
      Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hrange : Set.range (((i ⁻¹ᵁ O).ι ≫ i) ≫ f) = f '' ((T : Set X) ∩ O) := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hi]
  exact hrange ▸ exists_opens_subset_range (((i ⁻¹ᵁ O).ι ≫ i) ≫ f) hη (hrange ▸ h)

/-- Let `f : X ⟶ Y` be a finite type morphism with `Y` irreducible with generic point `η`. If the
subsets `Z i` cover the generic fibre, then over some nonempty open subset of `Y` the closures in
`X` of their images cover every fibre. -/
@[stacks 054Y]
theorem exists_open_fiber_covered_by_closures
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f]
    (η : Y) (hη : IsGenericPoint η Set.univ)
    {ι : Type v}
    (Z : ι → Set (f.fiber η))
    (hcover : ∀ x : f.fiber η, ∃ i, x ∈ Z i) :
    ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧
      ∀ y ∈ V, ∀ x : f.fiber y,
        ∃ i, f.fiberι y x ∈ closure (f.fiberι η '' Z i) := by
  obtain ⟨V, hVopen, hVne, hV⟩ := exists_open_forall_exists_specializes_generic_fiber f η hη
  refine ⟨V, hVopen, hVne, fun y hy x ↦ ?_⟩
  have hfx : f (f.fiberι y x) = y := by
    simpa using congrArg (fun k : f.fiber y ⟶ Y ↦ k x) (Scheme.Hom.fiber_fac f y)
  obtain ⟨x', hx', hspec⟩ := hV (f.fiberι y x) (by rwa [hfx])
  obtain ⟨aη, haη⟩ : x' ∈ Set.range (f.fiberι η) := by
    rwa [Scheme.Hom.range_fiberι]
  obtain ⟨i, hi⟩ := hcover aη
  exact ⟨i, hspec.mem_closed isClosed_closure (subset_closure ⟨aη, hi, haη⟩)⟩

end AlgebraicGeometry
