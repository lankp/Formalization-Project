/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/More/CohenMacaulayRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.MoreOnMorphisms.Defs
import Mathlib.RingTheory.Flat.LocallyFree
import Preliminaries.ModulesOnSites.OverFunctorExact
import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
import SchemeTheory.MoreOnFlatness.Devissage.Complete.Transport
import SchemeTheory.MoreOnGroupoidSchemes.CohenMacaulayLocus
import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse
import SchemeTheory.MoreOnGroupoidSchemes.RestrictionProperties
import SchemeTheory.MoreOnGroupoidSchemes.SliceSituation
import SchemeTheory.MoreOnMorphisms.FibrewiseDenseRelativeDimension
import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre

/-!
# The restriction of a flat groupoid scheme to its Cohen–Macaulay locus

Let `(U, R, s, t, c)` be a groupoid scheme with `s` and `t` flat and locally of finite presentation.

## Main definitions

* `AlgebraicGeometry.cohenMacaulayOpen`: the open `W` of `U` such that `t⁻¹(W)` is the greatest open
  on which `s` is Cohen–Macaulay.

## Main results

* `AlgebraicGeometry.source_from_target_surjective`: `s` maps `t⁻¹(W)` onto `U`.
* `AlgebraicGeometry.restricted_source_cohenMacaulay`,
  `AlgebraicGeometry.restricted_target_cohenMacaulay`: the source and target maps of the restriction
  to `W` are Cohen–Macaulay.

## References

* [Stacks Project, Tag 0460](https://stacks.math.columbia.edu/tag/0460)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- A base change along a morphism locally of finite type of a Cohen–Macaulay morphism is
Cohen–Macaulay. -/
theorem isCohenMacaulay_of_isPullback {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {p : X' ⟶ X} {q : Y' ⟶ Y} [LocallyOfFiniteType q] (sq : IsPullback p f' f q)
    (h : ∃ hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y), Scheme.Hom.IsCohenMacaulay f hf) :
    ∃ hf : ∀ y : Y', IsLocallyNoetherian (f'.fiber y), Scheme.Hom.IsCohenMacaulay f' hf := by
  obtain ⟨hf, hcm⟩ := h
  have hf' (y : Y') : IsLocallyNoetherian (f'.fiber y) :=
    have := isLocallyNoetherian_fiber_pullback f q hf y
    isLocallyNoetherian_of_isOpenImmersion
      (fiberIsoOfSourceIso (f := pullback.snd f q) sq.isoPullback sq.isoPullback_hom_snd y).hom
  exact ⟨hf', fun x ↦ isCohenMacaulayAt_of_isPullback f q p f' sq hf hf' x (hcm (p x))⟩

/-- Cohen–Macaulay morphisms are invariant under isomorphisms of the source. -/
theorem cohenMacaulay_sourceIso_iff {X Y S : Scheme.{u}}
    (e : X ≅ Y) (f : Y ⟶ S) :
    (∃ hf : ∀ y : S, IsLocallyNoetherian ((e.hom ≫ f).fiber y),
      Scheme.Hom.IsCohenMacaulay (e.hom ≫ f) hf) ↔
    (∃ hf : ∀ y : S, IsLocallyNoetherian (f.fiber y),
      Scheme.Hom.IsCohenMacaulay f hf) :=
  ⟨isCohenMacaulay_of_isPullback (p := e.inv) (q := 𝟙 S) (.of_horiz_isIso ⟨by simp⟩),
    isCohenMacaulay_of_isPullback (p := e.hom) (q := 𝟙 S) (.of_horiz_isIso ⟨by simp⟩)⟩

/-- Cohen–Macaulay morphisms are invariant under isomorphisms of the target. -/
theorem cohenMacaulay_targetIso_iff {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (e : Y ≅ Z) :
    (∃ he : ∀ z : Z, IsLocallyNoetherian ((f ≫ e.hom).fiber z),
      Scheme.Hom.IsCohenMacaulay (f ≫ e.hom) he) ↔
    (∃ hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y),
      Scheme.Hom.IsCohenMacaulay f hf) :=
  ⟨isCohenMacaulay_of_isPullback (p := 𝟙 X) (q := e.hom) (.of_horiz_isIso ⟨by simp⟩),
    isCohenMacaulay_of_isPullback (p := 𝟙 X) (q := e.inv) (.of_horiz_isIso ⟨by simp⟩)⟩

/-- An isomorphism `e` of the source identifies the greatest opens on which `f` and `f ∘ e` are
Cohen–Macaulay. -/
private theorem isGreatest_isCohenMacaulay_of_iso {X Y S : Scheme.{u}} (e : X ≅ Y) (f : Y ⟶ S)
    {V : Y.Opens}
    (h : IsGreatest {W : X.Opens | ∃ hf : ∀ y : S, IsLocallyNoetherian ((W.ι ≫ e.hom ≫ f).fiber y),
      Scheme.Hom.IsCohenMacaulay (W.ι ≫ e.hom ≫ f) hf} (e.hom ⁻¹ᵁ V)) :
    IsGreatest {W : Y.Opens | ∃ hf : ∀ y : S, IsLocallyNoetherian ((W.ι ≫ f).fiber y),
      Scheme.Hom.IsCohenMacaulay (W.ι ≫ f) hf} V := by
  have hiff (W : Y.Opens) := cohenMacaulay_sourceIso_iff (asIso (e.hom ∣_ W)) (W.ι ≫ f)
  simp only [asIso_hom, morphismRestrict_ι_assoc] at hiff
  refine ⟨(hiff V).mp h.1, fun W hW y hy ↦ ?_⟩
  have hy' : e.inv y ∈ e.hom ⁻¹ᵁ V := h.2 ((hiff W).mpr hW) (by simpa using hy)
  simpa using hy'

/-- There is an open `W` of `U` such that `t⁻¹(W)` is the greatest open on which `s` is
Cohen–Macaulay. -/
@[stacks 0460 "part (1)"]
theorem exists_open_source_cohenMacaulay_locus {S : Scheme.{u}}
    (G : GroupoidScheme S)
    [Flat G.source.left] [Flat G.target.left]
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left] :
    ∃ W : G.objects.left.Opens,
      IsGreatest
        {V : G.arrows.left.Opens |
          ∃ hf : ∀ y : G.objects.left,
            IsLocallyNoetherian ((V.ι ≫ G.source.left).fiber y),
            Scheme.Hom.IsCohenMacaulay (V.ι ≫ G.source.left) hf}
        (G.target.left ⁻¹ᵁ W) := by
  obtain ⟨W, hW⟩ := exists_open_with_preimage_maximal_cohenMacaulayLocus
    { S := S, groupoid := G, U' := G.objects.left, g := 𝟙 _ }
  let e := asIso (pullback.snd (𝟙 G.objects.left) G.target.left)
  have he : e.hom ⁻¹ᵁ (G.target.left ⁻¹ᵁ W) = pullback.fst (𝟙 _) G.target.left ⁻¹ᵁ W := by
    rw [← Scheme.Hom.comp_preimage, asIso_hom, ← pullback.condition, Category.comp_id]
  exact ⟨W, isGreatest_isCohenMacaulay_of_iso e G.source.left (he ▸ hW)⟩

/-- The open `W` of `U` such that `t⁻¹(W)` is the greatest open on which `s` is Cohen–Macaulay. -/
noncomputable def cohenMacaulayOpen {S : Scheme.{u}} (G : GroupoidScheme S)
    [Flat G.source.left] [Flat G.target.left]
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left] : G.objects.left.Opens :=
  Classical.choose (exists_open_source_cohenMacaulay_locus G)

/-- Let `f` be flat and locally of finite presentation with a section. Then the restriction of `f`
to the greatest open on which it is Cohen–Macaulay is surjective. -/
private theorem surjective_restrict_of_cohenMacaulay_locus {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [LocallyOfFinitePresentation f] (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (W : X.Opens)
    (hmax : IsGreatest
      {V : X.Opens | ∃ hf : ∀ y : Y, IsLocallyNoetherian ((V.ι ≫ f).fiber y),
        Scheme.Hom.IsCohenMacaulay (V.ι ≫ f) hf} W) :
    Surjective (W.ι ≫ f) := by
  classical
  let hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y) :=
    fun y ↦ isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f y
  have hopen : IsOpen {x : X | Scheme.Hom.IsCohenMacaulayAt f hf x} :=
    isOpen_setOf_isCohenMacaulayAt f
  let L : X.Opens := ⟨_, hopen⟩
  let hfL : ∀ y : Y, IsLocallyNoetherian ((L.ι ≫ f).fiber y) :=
    fun y ↦ isLocallyNoetherian_fiber_of_locallyOfFinitePresentation (L.ι ≫ f) y
  have hcmL : Scheme.Hom.IsCohenMacaulay (L.ι ≫ f) hfL :=
    fun x ↦ cohenMacaulayAt_of_openImmersion_source L.ι f hf hfL x x.property
  have hle : L ≤ W := hmax.2 ⟨hfL, hcmL⟩
  have hDense := dense_cohenMacaulayAt_fiber f
  refine ⟨?_⟩
  intro y
  have hid : f (s y) = y := by simpa using congrArg (fun k ↦ k y) hs
  have : Nonempty (f.fiber y) := ⟨(fiberIsoOfEq f hid).hom (f.asFiber (s y))⟩
  obtain ⟨z, hz⟩ := (hDense y).nonempty
  let x := f.fiberι y z
  have hxCM : Scheme.Hom.IsCohenMacaulayAt f hf x := by simpa [x] using hz
  have hxy : f x = y := by
    have hxpre : x ∈ f ⁻¹' {y} := by
      rw [← f.range_fiberι y]
      exact ⟨z, rfl⟩
    simpa using hxpre
  exact ⟨⟨x, hle hxCM⟩, hxy⟩

/-- The restriction of `s` to `t⁻¹(W)` is surjective, for `W = cohenMacaulayOpen G`. -/
@[stacks 0460 "part (4)"]
theorem source_from_target_surjective {S : Scheme.{u}} (G : GroupoidScheme S)
    [Flat G.source.left] [Flat G.target.left]
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left] :
    Surjective ((G.target.left ⁻¹ᵁ cohenMacaulayOpen G).ι ≫ G.source.left) :=
  surjective_restrict_of_cohenMacaulay_locus G.source.left G.identity.left
    (congrArg Over.Hom.left G.source_identity) _ (by
      simpa [cohenMacaulayOpen] using
        Classical.choose_spec (exists_open_source_cohenMacaulay_locus G))

/-- If `s` is Cohen–Macaulay on `t⁻¹(W)`, then the source map of the restriction to `W` is
Cohen–Macaulay. -/
private theorem restrictionSource_cohenMacaulay_of_targetPreimage {S : Scheme.{u}}
    (G : GroupoidScheme S) (W : G.objects.left.Opens)
    (hV : ∃ hf : ∀ y : G.objects.left,
      IsLocallyNoetherian (((G.target.left ⁻¹ᵁ W).ι ≫ G.source.left).fiber y),
      Scheme.Hom.IsCohenMacaulay ((G.target.left ⁻¹ᵁ W).ι ≫ G.source.left) hf) :
    ∃ hf : ∀ y : W, IsLocallyNoetherian
      ((restrictionSource G
        (Over.homMk (U := Over.mk (W.ι ≫ G.objects.hom)) (V := G.objects)
          W.ι (by rfl))).left.fiber y),
      Scheme.Hom.IsCohenMacaulay
        (restrictionSource G
          (Over.homMk (U := Over.mk (W.ι ≫ G.objects.hom)) (V := G.objects)
            W.ι (by rfl))).left hf := by
  let g : Over.mk (W.ι ≫ G.objects.hom) ⟶ G.objects :=
    Over.homMk (U := Over.mk (W.ι ≫ G.objects.hom)) (V := G.objects) W.ι (by rfl)
  have h₁ : IsPullback (pullback.fst g G.target).left (pullback.snd g G.target).left W.ι
      G.target.left := (IsPullback.of_hasPullback g G.target).map (Over.forget S)
  have h₂ := isPullback_morphismRestrict G.target.left W
  have h := (cohenMacaulay_sourceIso_iff (h₁.isoIsPullback _ _ h₂) _).mpr hV
  rw [← Category.assoc, h₁.isoIsPullback_hom_snd _ _ h₂] at h
  have : LocallyOfFiniteType g.left := inferInstanceAs (LocallyOfFiniteType W.ι)
  exact isCohenMacaulay_of_isPullback (SliceSituation.isPullback_restrictionSource G g) h

/-- The source map of the restriction to `cohenMacaulayOpen G` is Cohen–Macaulay. -/
@[stacks 0460 "part (5): source Cohen–Macaulay"]
theorem restricted_source_cohenMacaulay {S : Scheme.{u}} (G : GroupoidScheme S)
    [Flat G.source.left] [Flat G.target.left]
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left] :
    let U' := cohenMacaulayOpen G
    let g : Over.mk (U'.ι ≫ G.objects.hom) ⟶ G.objects := Over.homMk U'.ι
    let f := (GroupoidScheme.restrict G g).groupoid.source.left
    ∃ hf : ∀ y, IsLocallyNoetherian (f.fiber y),
      Scheme.Hom.IsCohenMacaulay f hf := by
  intro W g
  let R := GroupoidScheme.restrict G g
  have h := restrictionSource_cohenMacaulay_of_targetPreimage G W
    (Classical.choose_spec (exists_open_source_cohenMacaulay_locus G)).1
  have : IsIso (eqToHom R.arrows_eq).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (eqToHom R.arrows_eq)))
  have : IsIso (eqToHom R.objects_eq).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (eqToHom R.objects_eq)))
  refine isCohenMacaulay_of_isPullback (p := (eqToHom R.arrows_eq).left)
    (q := (eqToHom R.objects_eq).left) (.of_horiz_isIso ⟨?_⟩) h
  rw [← Over.comp_left, ← Over.comp_left, R.source_eq]
  simp [g]

/-- The target map of the restriction to `cohenMacaulayOpen G` is Cohen–Macaulay. -/
@[stacks 0460 "part (5): target Cohen–Macaulay"]
theorem restricted_target_cohenMacaulay {S : Scheme.{u}} (G : GroupoidScheme S)
    [Flat G.source.left] [Flat G.target.left]
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left] :
    let U' := cohenMacaulayOpen G
    let g : Over.mk (U'.ι ≫ G.objects.hom) ⟶ G.objects := Over.homMk U'.ι
    let f := (GroupoidScheme.restrict G g).groupoid.target.left
    ∃ hf : ∀ y, IsLocallyNoetherian (f.fiber y),
      Scheme.Hom.IsCohenMacaulay f hf := by
  let W := cohenMacaulayOpen G
  let U := Over.mk (W.ι ≫ G.objects.hom)
  let g : U ⟶ G.objects := Over.homMk W.ι
  let R := GroupoidScheme.restrict G g
  rcases restricted_source_cohenMacaulay G with ⟨hfS, hcmS⟩
  have : IsIso R.groupoid.inverse.left := groupoidInverse_left_isIso R.groupoid
  let e : R.groupoid.arrows.left ≅ R.groupoid.arrows.left := asIso R.groupoid.inverse.left
  have hmap : e.hom ≫ R.groupoid.source.left = R.groupoid.target.left :=
    congrArg Over.Hom.left R.groupoid.source_inverse
  obtain ⟨hfT, hcmT⟩ :=
    (cohenMacaulay_sourceIso_iff e R.groupoid.source.left).mpr ⟨hfS, hcmS⟩
  exact ⟨fun y ↦ by simpa [hmap] using hfT y, fun x ↦ by simpa [hmap] using hcmT x⟩

/-- The source map of the restriction to `cohenMacaulayOpen G` is locally of finite presentation. -/
@[stacks 0460 "part (5): source locally of finite presentation"]
theorem restricted_source_locallyOfFinitePresentation {S : Scheme.{u}}
    (G : GroupoidScheme S) [Flat G.source.left] [Flat G.target.left]
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left] :
    let U' := cohenMacaulayOpen G
    let g : Over.mk (U'.ι ≫ G.objects.hom) ⟶ G.objects := Over.homMk U'.ι
    LocallyOfFinitePresentation (GroupoidScheme.restrict G g).groupoid.source.left := by
  exact restrictionSource_locallyOfFinitePresentation G (cohenMacaulayOpen G).ι

/-- The target map of the restriction to `cohenMacaulayOpen G` is locally of finite presentation. -/
@[stacks 0460 "part (5): target locally of finite presentation"]
theorem restricted_target_locallyOfFinitePresentation {S : Scheme.{u}}
    (G : GroupoidScheme S) [Flat G.source.left] [Flat G.target.left]
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left] :
    let U' := cohenMacaulayOpen G
    let g : Over.mk (U'.ι ≫ G.objects.hom) ⟶ G.objects := Over.homMk U'.ι
    LocallyOfFinitePresentation (GroupoidScheme.restrict G g).groupoid.target.left := by
  exact restrictionTarget_locallyOfFinitePresentation G (cohenMacaulayOpen G).ι

end AlgebraicGeometry
