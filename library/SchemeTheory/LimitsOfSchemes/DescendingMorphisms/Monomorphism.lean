/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Monomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Diagonal

/-!
# Monomorphisms descend to a finite stage

Let a scheme be the limit of a cofiltered diagram of schemes with affine transition morphisms. A
morphism at one stage which is locally of finite type and becomes a monomorphism after base change
to the limit is already a monomorphism after base change to some later stage.

## Main results

* `AlgebraicGeometry.exists_mono_baseChange_of_mono_limitBaseChange` descends the monomorphism
  property from the inverse limit to a finite stage.

## References

* [Stacks Project, Tag 07RQ](https://stacks.math.columbia.edu/tag/07RQ)
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A square in an over category is a pullback if the underlying square is. -/
private theorem isPullback_over_of_isPullback_left {C : Type*} [Category C] {S : C}
    {P X Y Z : Over S} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst.left snd.left f.left g.left) : IsPullback fst snd f g :=
  IsPullback.of_isLimit <| PullbackCone.IsLimit.mk (Over.OverMorphism.ext (by simpa using h.w))
    (fun s ↦ Over.homMk (h.lift s.fst.left s.snd.left
      (by simpa using congrArg CommaMorphism.left s.condition))
      (by rw [← Over.w fst, ← Category.assoc, h.lift_fst, Over.w s.fst]))
    (fun s ↦ Over.OverMorphism.ext (by simp)) (fun s ↦ Over.OverMorphism.ext (by simp))
    fun s m hm₁ hm₂ ↦ Over.OverMorphism.ext <| h.hom_ext
      (by simpa using congrArg CommaMorphism.left hm₁)
      (by simpa using congrArg CommaMorphism.left hm₂)

/-- In a pullback square of a monomorphism with itself, a common section of the two projections is
an isomorphism. -/
private theorem isIso_diagonal_of_isPullback {C : Type*} [Category C] {P X Y : C} {p₁ : P ⟶ X}
    {p₂ : P ⟶ X} {f : X ⟶ Y} (h : IsPullback p₁ p₂ f f) (d : X ⟶ P) (hd₁ : d ≫ p₁ = 𝟙 X)
    [Mono f] : IsIso d := by
  have : IsIso p₁ := h.isIso_fst_of_mono
  exact isIso_of_comp_hom_eq_id p₁ hd₁

/-- A morphism whose diagonal is an isomorphism is a monomorphism. -/
private theorem mono_of_isIso_diagonal_of_isPullback {C : Type*} [Category C] {P X Y : C}
    {p₁ : P ⟶ X} {p₂ : P ⟶ X} {f : X ⟶ Y} (h : IsPullback p₁ p₂ f f) (d : X ⟶ P)
    (hd₁ : d ≫ p₁ = 𝟙 X) (hd₂ : d ≫ p₂ = 𝟙 X) [IsIso d] : Mono f := by
  refine ⟨fun a b hab ↦ ?_⟩
  calc
    a = h.lift a b hab ≫ p₁ := (h.lift_fst a b hab).symm
    _ = h.lift a b hab ≫ p₂ :=
      congrArg _ ((IsIso.inv_eq_of_hom_inv_id hd₁).symm.trans (IsIso.inv_eq_of_hom_inv_id hd₂))
    _ = b := h.lift_snd a b hab

/-- The diagonal of the underlying morphism of a morphism of objects over `S`, over `S`. -/
private noncomputable def overDiagonal {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    X ⟶ Over.mk (pullback.fst f.left f.left ≫ X.hom) :=
  Over.homMk (pullback.diagonal f.left) (by simp)

/-- The base change of a morphism is a monomorphism if and only if that of its diagonal is an
isomorphism. -/
private theorem mono_overPullback_map_left_iff {S S' : Scheme.{u}} (h : S' ⟶ S) {X Y : Over S}
    (f : X ⟶ Y) : Mono ((Over.pullback h).map f).left ↔
      IsIso ((Over.pullback h).map (overDiagonal f)).left := by
  let F := Over.pullback h
  let p₁ : Over.mk (pullback.fst f.left f.left ≫ X.hom) ⟶ X :=
    Over.homMk (pullback.fst f.left f.left) rfl
  let p₂ : Over.mk (pullback.fst f.left f.left ≫ X.hom) ⟶ X :=
    Over.homMk (pullback.snd f.left f.left) (by
      dsimp
      rw [← Over.w f, pullback.condition_assoc])
  have hD : IsPullback p₁ p₂ f f :=
    isPullback_over_of_isPullback_left (IsPullback.of_hasPullback f.left f.left)
  have hd₁ : overDiagonal f ≫ p₁ = 𝟙 X := by
    ext
    simp [overDiagonal, p₁]
  have hd₂ : overDiagonal f ≫ p₂ = 𝟙 X := by
    ext
    simp [overDiagonal, p₂]
  have : PreservesLimitsOfSize.{u, u} F := (Over.mapPullbackAdj h).rightAdjoint_preservesLimits
  constructor <;> intro hi
  · have : Mono (F.map f) := Over.mono_of_mono_left (F.map f)
    have := isIso_diagonal_of_isPullback (hD.map F) (F.map (overDiagonal f))
      (by rw [← F.map_comp, hd₁, F.map_id])
    exact inferInstanceAs (IsIso ((Over.forget _).map (F.map (overDiagonal f))))
  · have : IsIso ((Over.forget _).map (F.map (overDiagonal f))) := hi
    have : IsIso (F.map (overDiagonal f)) := isIso_of_reflects_iso _ (Over.forget _)
    have : Mono (F.map f) := mono_of_isIso_diagonal_of_isPullback (hD.map F)
      (F.map (overDiagonal f)) (by rw [← F.map_comp, hd₁, F.map_id])
      (by rw [← F.map_comp, hd₂, F.map_id])
    exact Over.mono_left_of_mono (F.map f)

/-- A morphism locally of finite type over a stage which becomes a monomorphism over the inverse
limit is a monomorphism at some later stage. -/
@[stacks 07RQ]
lemma exists_mono_baseChange_of_mono_limitBaseChange
    {I : Type u} [Category.{u} I] [IsCofiltered I]
    (S : I ⥤ Scheme.{u})
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (S.map g)]
    (c : Cone S) (hc : IsLimit c) (i₀ : I)
    (X₀ Y₀ : Over (S.obj i₀)) (f₀ : X₀ ⟶ Y₀)
    [CompactSpace (S.obj i₀)] [QuasiSeparatedSpace (S.obj i₀)]
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    [LocallyOfFiniteType f₀.left]
    [Mono ((Over.pullback (c.π.app i₀)).map f₀).left] :
    ∃ (i : I) (g : i ⟶ i₀), Mono ((Over.pullback (S.map g)).map f₀).left := by
  have : QuasiSeparated f₀.left := QuasiSeparated.of_comp f₀.left Y₀.hom
  have : LocallyOfFinitePresentation (overDiagonal f₀).left :=
    locallyOfFinitePresentation_diagonal f₀.left
  have : CompactSpace (Over.mk (pullback.fst f₀.left f₀.left ≫ X₀.hom)).left :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst f₀.left f₀.left)
  have : QuasiSeparatedSpace (Over.mk (pullback.fst f₀.left f₀.left ≫ X₀.hom)).left :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst f₀.left f₀.left)
  have : IsIso ((Over.pullback (c.π.app i₀)).map (overDiagonal f₀)).left :=
    (mono_overPullback_map_left_iff _ f₀).mp inferInstance
  obtain ⟨i, g, hi⟩ :=
    exists_isIso_baseChange_of_isIso_limitBaseChange S c hc i₀ _ _ (overDiagonal f₀)
  exact ⟨i, g, (mono_overPullback_map_left_iff _ f₀).mpr hi⟩

end AlgebraicGeometry
