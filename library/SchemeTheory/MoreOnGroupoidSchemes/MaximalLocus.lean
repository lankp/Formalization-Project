/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/More/MaximalLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings,
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Subobject.Basic
public import SchemeTheory.GroupoidSchemes.Basic
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidPullbackDiagram

/-!
# Greatest opens on which `U' ×_U R ⟶ U` has a property

## Main results

* `AlgebraicGeometry.exists_open_with_preimage_maximal_locus`: for a groupoid scheme `(U, R, s, t,
  c)` and `g : U' ⟶ U`, the greatest open on which `h : U' ×_{g, U, t} R ⟶ U` has a property is the
  inverse image of an open of `U'`, if such opens are compatible with base change.

## References

* [Stacks Project, Tag 04LH](https://stacks.math.columbia.edu/tag/04LH)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- Let `f : X ⟶ Y` have a section `s`. An open `V ⊆ X` with equal inverse images in `X ×_Y X` is
`f⁻¹(s⁻¹(V))`. -/
private theorem open_eq_pullback_of_section {X Y : Scheme.{u}} (f : X ⟶ Y)
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) (V : X.Opens)
    (hV : (pullback.fst f f) ⁻¹ᵁ V = (pullback.snd f f) ⁻¹ᵁ V) :
    V = f ⁻¹ᵁ (s ⁻¹ᵁ V) := by
  let j : X ⟶ pullback f f :=
    pullback.lift (𝟙 X) (f ≫ s) (by simp [Category.assoc, hs])
  have h := congrArg (fun W : (pullback f f).Opens ↦ j ⁻¹ᵁ W) hV
  change (j ≫ pullback.fst f f) ⁻¹ᵁ V =
    (j ≫ pullback.snd f f) ⁻¹ᵁ V at h
  simpa only [j, pullback.lift_fst, pullback.lift_snd,
    Scheme.Hom.id_preimage, Scheme.Hom.comp_preimage] using h

/-- The morphism `(α, β) ↦ α⁻¹ ∘ β` from the pairs of arrows with equal targets makes the squares of
`t` and `s` and of `s` and `s` cartesian. -/
private theorem isPullback_inverseCompSnd {S : Scheme.{u}} (G : GroupoidScheme S) :
    IsPullback (GroupoidScheme.inverseCompSnd G).left (pullback.fst G.target G.target).left
        G.target.left G.source.left ∧
      IsPullback (GroupoidScheme.inverseCompSnd G).left (pullback.snd G.target G.target).left
        G.source.left G.source.left := by
  let a := GroupoidScheme.targetPullbackToComposable G
  have : IsIso a := GroupoidScheme.targetPullbackToComposable_isIso G
  have h₁ : a ≫ pullback.fst G.source G.target = pullback.fst G.target G.target :=
    GroupoidScheme.targetPullbackToComposable_fst G
  have h₂ : a ≫ pullback.snd G.source G.target = GroupoidScheme.inverseCompSnd G :=
    pullback.lift_snd _ _ _
  have h₃ : a ≫ G.comp = pullback.snd G.target G.target :=
    GroupoidScheme.targetPullbackToComposable_comp G
  have hT := (IsPullback.of_hasPullback G.source G.target).flip.of_iso (asIso a).symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (fst' := GroupoidScheme.inverseCompSnd G)
    (snd' := pullback.fst G.target G.target) (f' := G.target) (g' := G.source)
    (by simp [← h₂]) (by simp [← h₁]) (by simp) (by simp)
  have hS := (GroupoidScheme.comp_source_isPullback G).flip.of_iso (asIso a).symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (fst' := GroupoidScheme.inverseCompSnd G)
    (snd' := pullback.snd G.target G.target) (f' := G.source) (g' := G.source)
    (by simp [← h₂]) (by simp [← h₃]) (by simp) (by simp)
  exact ⟨hT.map (Over.forget S), hS.map (Over.forget S)⟩

/-- Let `(U, R, s, t, c)` be a groupoid scheme, `g : U' ⟶ U`, `X = U' ×_{g, U, t} R` and `h : X ⟶ U`
the source. The two projections `X ×_{U'} X ⟶ X` are the base changes of `t` and of `s` along `h`,
for one morphism `X ×_{U'} X ⟶ R`. -/
private theorem exists_isPullback_projections {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' X : Scheme.{u}} {g : U' ⟶ G.objects.left} {p : X ⟶ U'} {r : X ⟶ G.arrows.left}
    (hX : IsPullback p r g G.target.left) :
    ∃ k : pullback p p ⟶ G.arrows.left,
      IsPullback (pullback.fst p p) k (r ≫ G.source.left) G.target.left ∧
        IsPullback (pullback.snd p p) k (r ≫ G.source.left) G.source.left := by
  obtain ⟨hT, hS⟩ := isPullback_inverseCompSnd G
  have hP : IsPullback (pullback.fst G.target G.target).left (pullback.snd G.target G.target).left
      G.target.left G.target.left :=
    (IsPullback.of_hasPullback G.target G.target).map (Over.forget S)
  have hp := IsPullback.of_hasPullback p p
  let m := hP.lift (pullback.fst p p ≫ r) (pullback.snd p p ≫ r) (by
    rw [Category.assoc, Category.assoc, ← hX.w, pullback.condition_assoc])
  have h₁ : m ≫ (pullback.fst G.target G.target).left = pullback.fst p p ≫ r := hP.lift_fst _ _ _
  have h₂ : m ≫ (pullback.snd G.target G.target).left = pullback.snd p p ≫ r := hP.lift_snd _ _ _
  have s₁ : IsPullback m (pullback.fst p p) (pullback.fst G.target G.target).left r := by
    refine IsPullback.of_right ?_ h₁ hP.flip
    rw [h₂, ← hX.w]
    exact hp.flip.paste_horiz hX.flip
  have s₂ : IsPullback m (pullback.snd p p) (pullback.snd G.target G.target).left r := by
    refine IsPullback.of_right ?_ h₂ hP
    rw [h₁, ← hX.w]
    exact hp.paste_horiz hX.flip
  exact ⟨m ≫ (GroupoidScheme.inverseCompSnd G).left, (s₁.paste_horiz hT).flip,
    (s₂.paste_horiz hS).flip⟩

/-- Let `P`, `Q` and `R` be properties of morphisms of schemes such that `R` implies `Q`, `Q` is
stable under composition and base change, and every morphism with `Q` has a greatest open on which
it has `P`, compatible with base change along morphisms with `R`. Let `(U, R, s, t, c)` be a
groupoid scheme such that `s` and `t` have `R`, and `g : U' ⟶ U` a morphism with `Q`. Then the
greatest open on which `h : U' ×_{g, U, t} R ⟶ U` has `P` is the inverse image of an open of `U'`.
-/
@[stacks 04LH]
theorem exists_open_with_preimage_maximal_locus
    (P Q R : MorphismProperty Scheme.{u})
    (hRQ : R ≤ Q) [Q.IsStableUnderComposition] [Q.IsStableUnderBaseChange]
    (hmax : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), Q f →
      ∃ V : X.Opens, IsGreatest {W : X.Opens | P (W.ι ≫ f)} V)
    (hbase : ∀ {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
      {p : X' ⟶ X} {q : Y' ⟶ Y}, Q f → R q → IsPullback p f' f q →
      ∀ {V : X.Opens}, IsGreatest {W : X.Opens | P (W.ι ≫ f)} V →
        IsGreatest {W' : X'.Opens | P (W'.ι ≫ f')} (p ⁻¹ᵁ V))
    {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Scheme.{u}}
    (g : U' ⟶ G.objects.left) (hs : R G.source.left) (ht : R G.target.left) (hg : Q g) :
    ∃ W : U'.Opens,
      IsGreatest
        {V : (pullback g G.target.left).Opens |
          P (V.ι ≫ pullback.snd g G.target.left ≫ G.source.left)}
        ((pullback.fst g G.target.left) ⁻¹ᵁ W) := by
  let p := pullback.fst g G.target.left
  let r := pullback.snd g G.target.left
  have hX : IsPullback p r g G.target.left := IsPullback.of_hasPullback _ _
  have hh : Q (r ≫ G.source.left) :=
    Q.comp_mem _ _ (MorphismProperty.IsStableUnderBaseChange.of_isPullback hX hg) (hRQ _ hs)
  obtain ⟨V, hV⟩ := hmax _ hh
  have he : G.identity.left ≫ G.target.left = 𝟙 G.objects.left :=
    congrArg Over.Hom.left G.target_identity
  let σ : U' ⟶ pullback g G.target.left := pullback.lift (𝟙 U') (g ≫ G.identity.left) (by simp [he])
  obtain ⟨k, h₁, h₂⟩ := exists_isPullback_projections G hX
  have h : V = p ⁻¹ᵁ (σ ⁻¹ᵁ V) := open_eq_pullback_of_section p σ (pullback.lift_fst _ _ _) V
    ((hbase hh ht h₁ hV).unique (hbase hh hs h₂ hV))
  exact ⟨σ ⁻¹ᵁ V, h ▸ hV⟩

end AlgebraicGeometry
