/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/More/CohenMacaulayLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings,
proofs.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidSituation
public import SchemeTheory.MoreOnMorphisms.Defs
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import SchemeTheory.MoreOnGroupoidSchemes.MaximalLocus
import SchemeTheory.MoreOnMorphisms.BaseChange
import SchemeTheory.MoreOnMorphisms.Composition
import SchemeTheory.MoreOnMorphisms.Witnesses

/-!
# The Cohen–Macaulay locus of `U' ×_U R ⟶ U`

Let `(U, R, s, t, c)` be a groupoid scheme with `s` and `t` flat and locally of finite presentation,
and `g : U' ⟶ U` a morphism locally of finite presentation.

## Main results

* `AlgebraicGeometry.exists_open_with_preimage_maximal_cohenMacaulayLocus`: the greatest open on
  which `h : U' ×_{g, U, t} R ⟶ U` is Cohen–Macaulay is the inverse image of an open of `U'`.

## References

* [Stacks Project, Tag 047W](https://stacks.math.columbia.edu/tag/047W)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- The restriction of `f` to an open `U` is Cohen–Macaulay if and only if `f` is Cohen–Macaulay at
the points of `U`. -/
private theorem cohenMacaulay_on_open_iff {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFinitePresentation f] (U : X.Opens) :
    (∃ hfU : ∀ y : Y, IsLocallyNoetherian ((U.ι ≫ f).fiber y),
      Scheme.Hom.IsCohenMacaulay (U.ι ≫ f) hfU) ↔
    ∀ x : X, x ∈ U → Scheme.Hom.IsCohenMacaulayAt f
      (fun y ↦ isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f y) x := by
  have hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y) :=
    isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f
  constructor
  · rintro ⟨hU, hCM⟩ x hx
    exact isCohenMacaulayAt_right_of_comp_of_flatAt U.ι f hf hU ⟨x, hx⟩ (hCM ⟨x, hx⟩)
      ((Flat.iff_flat_stalkMap U.ι).mp inferInstance ⟨x, hx⟩)
  · exact fun h ↦ ⟨isLocallyNoetherian_fiber_of_locallyOfFinitePresentation (U.ι ≫ f),
      fun xU ↦ isCohenMacaulayAt_comp U.ι f
        (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation U.ι) hf _
        xU (Scheme.Hom.isCohenMacaulayAt_of_isOpenImmersion U.ι
          (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation U.ι) xU)
        (h xU.1 xU.2)⟩

/-- A morphism locally of finite presentation has a greatest open on which it is Cohen–Macaulay. -/
private theorem exists_greatest_cohenMacaulay_open {X Y : Scheme.{u}}
    (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    ∃ V : X.Opens,
      IsGreatest
        {U : X.Opens | ∃ hf : ∀ y : Y, IsLocallyNoetherian ((U.ι ≫ f).fiber y),
          Scheme.Hom.IsCohenMacaulay (U.ι ≫ f) hf} V := by
  classical
  let I := {U : X.Opens // ∃ hf : ∀ y : Y,
    IsLocallyNoetherian ((U.ι ≫ f).fiber y), Scheme.Hom.IsCohenMacaulay (U.ι ≫ f) hf}
  let V : X.Opens := ⨆ U : I, U.1
  have hfV : ∀ y : Y, IsLocallyNoetherian ((V.ι ≫ f).fiber y) :=
    isLocallyNoetherian_fiber_of_locallyOfFinitePresentation (V.ι ≫ f)
  have hV : Scheme.Hom.IsCohenMacaulay (V.ι ≫ f) hfV := by
    intro xV
    obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp xV.2
    obtain ⟨hfU, hCMU⟩ := U.2
    have hUV : U.1 ≤ V := le_iSup (fun T : I ↦ T.1) U
    let j : U.1.toScheme ⟶ V.toScheme := X.homOfLE hUV
    let xU : U.1.toScheme := ⟨xV.1, hxU⟩
    have hxj : j xU = xV := Subtype.ext (congrArg (fun k ↦ k xU) (X.homOfLE_ι hUV))
    have hcomp : j ≫ V.ι ≫ f = U.1.ι ≫ f := by simp [j]
    have hfComp : ∀ y : Y, IsLocallyNoetherian ((j ≫ V.ι ≫ f).fiber y) := by
      simpa only [hcomp] using hfU
    have hsource : Scheme.Hom.IsCohenMacaulayAt (j ≫ V.ι ≫ f) hfComp xU := by
      simpa only [hcomp] using hCMU xU
    simpa only [hxj] using isCohenMacaulayAt_right_of_comp_of_flatAt
      j (V.ι ≫ f) hfV hfComp xU hsource ((Flat.iff_flat_stalkMap j).mp inferInstance xU)
  exact ⟨V, ⟨hfV, hV⟩, fun U hU ↦ le_iSup (fun T : I ↦ T.1) ⟨U, hU⟩⟩

/-- In a cartesian square, the base change is Cohen–Macaulay at a point if and only if the
projection of `pullback f q` is at the corresponding point. -/
private theorem isCohenMacaulayAt_pullback_snd_iff {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (q : Y' ⟶ Y) (p : X' ⟶ X) (f' : X' ⟶ Y')
    (sq : IsPullback p f' f q) [LocallyOfFiniteType q]
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y))
    (hf' : ∀ y' : Y', IsLocallyNoetherian (f'.fiber y')) (x' : X') :
    Scheme.Hom.IsCohenMacaulayAt (pullback.snd f q)
      (isLocallyNoetherian_fiber_pullback f q hf) (sq.isoPullback.hom x') ↔
    Scheme.Hom.IsCohenMacaulayAt f' hf' x' := by
  have hmap := sq.isoPullback_hom_snd
  have hfComp : ∀ y' : Y',
      IsLocallyNoetherian ((sq.isoPullback.hom ≫ pullback.snd f q).fiber y') := by
    intro y'
    rw [hmap]
    exact hf' y'
  have hiff : Scheme.Hom.IsCohenMacaulayAt (sq.isoPullback.hom ≫ pullback.snd f q) hfComp x' ↔
      Scheme.Hom.IsCohenMacaulayAt f' hf' x' := by
    constructor
    · intro h
      convert h using 1
      exact hmap.symm
    · intro h
      convert h using 1
  constructor
  · intro h
    exact hiff.1 (isCohenMacaulayAt_comp sq.isoPullback.hom (pullback.snd f q)
      (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation _)
      (isLocallyNoetherian_fiber_pullback f q hf) hfComp x'
      (Scheme.Hom.isCohenMacaulayAt_of_isOpenImmersion sq.isoPullback.hom
        (isLocallyNoetherian_fiber_of_locallyOfFinitePresentation _) x') h)
  · exact fun h ↦ isCohenMacaulayAt_right_of_comp_of_flatAt sq.isoPullback.hom
      (pullback.snd f q) (isLocallyNoetherian_fiber_pullback f q hf) hfComp x' (hiff.2 h)
      ((Flat.iff_flat_stalkMap _).mp inferInstance x')

/-- A base change of a morphism that is Cohen–Macaulay at `p(x')` is Cohen–Macaulay at `x'`. -/
theorem isCohenMacaulayAt_of_isPullback {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (q : Y' ⟶ Y) (p : X' ⟶ X) (f' : X' ⟶ Y')
    (sq : IsPullback p f' f q) [LocallyOfFiniteType q]
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y))
    (hf' : ∀ y' : Y', IsLocallyNoetherian (f'.fiber y')) (x' : X')
    (h : Scheme.Hom.IsCohenMacaulayAt f hf (p x')) :
    Scheme.Hom.IsCohenMacaulayAt f' hf' x' := by
  have hfst : (pullback.fst f q) (sq.isoPullback.hom x') = p x' :=
    congrArg (fun k : X' ⟶ X ↦ k x') sq.isoPullback_hom_fst
  exact (isCohenMacaulayAt_pullback_snd_iff f q p f' sq hf hf' x').1
    (isCohenMacaulayAt_pullback f q hf _ (by simpa only [hfst] using h))

/-- If a base change along a flat morphism locally of finite type is Cohen–Macaulay at `x'`, then
the morphism is Cohen–Macaulay at `p(x')`. -/
private theorem cohenMacaulayAt_pullback_backward {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (q : Y' ⟶ Y) (p : X' ⟶ X) (f' : X' ⟶ Y')
    (sq : IsPullback p f' f q) [LocallyOfFiniteType q] [Flat q]
    (hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y))
    (hf' : ∀ y' : Y', IsLocallyNoetherian (f'.fiber y')) (x' : X')
    (h : Scheme.Hom.IsCohenMacaulayAt f' hf' x') :
    Scheme.Hom.IsCohenMacaulayAt f hf (p x') := by
  have hfst : (pullback.fst f q) (sq.isoPullback.hom x') = p x' :=
    congrArg (fun k : X' ⟶ X ↦ k x') sq.isoPullback_hom_fst
  simpa only [hfst] using isCohenMacaulayAt_of_pullback_of_flat_base f q hf _
    ((Flat.iff_flat_stalkMap q).mp inferInstance _)
    ((isCohenMacaulayAt_pullback_snd_iff f q p f' sq hf hf' x').2 h)

/-- The greatest open on which a morphism is Cohen–Macaulay is compatible with base change along
flat morphisms locally of finite presentation. -/
private theorem isGreatest_isCohenMacaulay_of_isPullback {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y}
    {f' : X' ⟶ Y'} {p : X' ⟶ X} {q : Y' ⟶ Y} [LocallyOfFinitePresentation f] [Flat q]
    [LocallyOfFinitePresentation q] (hp : IsPullback p f' f q) {V : X.Opens}
    (hV : IsGreatest {W : X.Opens | ∃ hf : ∀ y : Y, IsLocallyNoetherian ((W.ι ≫ f).fiber y),
      Scheme.Hom.IsCohenMacaulay (W.ι ≫ f) hf} V) :
    IsGreatest {W : X'.Opens | ∃ hf : ∀ y : Y', IsLocallyNoetherian ((W.ι ≫ f').fiber y),
      Scheme.Hom.IsCohenMacaulay (W.ι ≫ f') hf} (p ⁻¹ᵁ V) := by
  have : LocallyOfFinitePresentation f' :=
    MorphismProperty.of_isPullback hp (P := @LocallyOfFinitePresentation) inferInstance
  have : Flat p := MorphismProperty.of_isPullback hp.flip (P := @Flat) inferInstance
  have : LocallyOfFinitePresentation p :=
    MorphismProperty.of_isPullback hp.flip (P := @LocallyOfFinitePresentation) inferInstance
  have hf := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f
  have hf' := isLocallyNoetherian_fiber_of_locallyOfFinitePresentation f'
  refine ⟨(cohenMacaulay_on_open_iff f' _).2 fun x' hx' ↦
    isCohenMacaulayAt_of_isPullback f q p f' hp hf hf' x'
      ((cohenMacaulay_on_open_iff f V).mp hV.1 _ hx'), fun W' hW' x' hx' ↦ ?_⟩
  let A : X.Opens := ⟨p '' (W' : Set X'), p.isOpenMap (W' : Set X') W'.2⟩
  have hA : A ≤ V := hV.2 <| (cohenMacaulay_on_open_iff f A).2 <| by
    rintro _ ⟨x', hxW', rfl⟩
    exact cohenMacaulayAt_pullback_backward f q p f' hp hf hf' x'
      ((cohenMacaulay_on_open_iff f' W').mp hW' x' hxW')
  exact hA ⟨x', hx', rfl⟩

/-- The greatest open on which `h : U' ×_{g, U, t} R ⟶ U` is Cohen–Macaulay is the inverse image of
an open of `U'`. -/
@[stacks 047W "Cohen–Macaulay"]
theorem exists_open_with_preimage_maximal_cohenMacaulayLocus
    (D : FlatLocallyFinitelyPresentedGroupoidSituation) :
    ∃ W : D.U'.Opens,
      IsGreatest
        {V : D.fiberProduct.Opens |
          ∃ hf : ∀ y : D.groupoid.objects.left,
              IsLocallyNoetherian ((V.ι ≫ D.h).fiber y),
            Scheme.Hom.IsCohenMacaulay (V.ι ≫ D.h) hf}
        ((pullback.fst D.g D.groupoid.target.left) ⁻¹ᵁ W) := by
  let R : MorphismProperty Scheme := fun _ _ f ↦ Flat f ∧ LocallyOfFinitePresentation f
  refine exists_open_with_preimage_maximal_locus
    (fun _ Y f ↦ ∃ hf : ∀ y : Y, IsLocallyNoetherian (f.fiber y),
      Scheme.Hom.IsCohenMacaulay f hf)
    @LocallyOfFinitePresentation R (fun _ _ _ h ↦ h.2) (fun f hf ↦ ?_) (fun hf hq hp V hV ↦ ?_)
    D.groupoid D.g ⟨inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance⟩ inferInstance
  · have : LocallyOfFinitePresentation f := hf
    exact exists_greatest_cohenMacaulay_open f
  · have : LocallyOfFinitePresentation _ := hf
    have := hq.1
    have := hq.2
    exact isGreatest_isCohenMacaulay_of_isPullback hp hV

end AlgebraicGeometry
