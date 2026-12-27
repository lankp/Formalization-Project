/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.ProjectiveBundleProper
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.AffineBase

/-!
# Morphisms of algebraic spaces that are projective over affine schemes

A morphism `f : F ⟶ G` is projective over affine schemes if its base change to every affine scheme
`T` over `G` is a closed subscheme of a projective space `ℙⁿ_T`.  The projection `𝐏(ℰ) ⟶ X` of the
projective bundle of a quasi-coherent module of finite type is such a morphism (Stacks 01WB): over
`T` it is the projective bundle of the inverse image of `ℰ`.

## Main definitions

* `AlgebraicGeometry.Space.IsProjectiveOverAffine`: projective over affine schemes.

## Main results

* `AlgebraicGeometry.Space.isProjectiveOverAffine_projectiveBundleπ`: projective bundles.
* `AlgebraicGeometry.Space.IsProjectiveOverAffine.comp_of_isClosedImmersion`: closed subspaces.
* `AlgebraicGeometry.Space.IsProjectiveOverAffine.of_isPullback`: base change.
* `AlgebraicGeometry.Space.IsProjectiveOverAffine.comp_of_isPullback`: fibre products.

## References

* [Stacks, Tags 01W8, 01WB, 01WE, 01WF and 084B]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.RelativeProjQcohSheaf

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] preservesLimitsOfShape_walkingCospan_toScheme

/-- **Projective over affine schemes**: the base change of `f : F ⟶ G` to every affine scheme `T`
over `G` is a scheme with a closed immersion into some `ℙⁿ_T` over `T`. -/
def IsProjectiveOverAffine {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G) : Prop :=
  ∀ (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (g : yoneda.obj T ⟶ G),
    ∃ (P : BigFppfOver B S hS) (π : P ⟶ T) (t : yoneda.obj P ⟶ F),
      IsPullback t (yoneda.map π) f g ∧ IsProjectiveMorphism ((BigFppfOver.toScheme B S hS).map π)

/-- `f` is projective over every affine scheme of the site over `G` if and only if each base change
of `f` to one is represented by a projective morphism. -/
theorem isProjectiveOverAffine_iff {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G} :
    IsProjectiveOverAffine f ↔
      ∀ (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
        (g : yoneda.obj T ⟶ G), ∃ (P : BigFppfOver B S hS) (π : P ⟶ T) (t : yoneda.obj P ⟶ F),
          IsPullback t (yoneda.map π) f g ∧
            IsProjectiveMorphism ((BigFppfOver.toScheme B S hS).map π) :=
  .rfl

namespace IsProjectiveOverAffine

variable {F F' G G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A closed subspace of `F` is projective over affine schemes over `G` when `F` is. -/
theorem comp_of_isClosedImmersion {f : F ⟶ G} (hf : IsProjectiveOverAffine f) {j : F' ⟶ F}
    (hj : IsClosedImmersion B S hS j) : IsProjectiveOverAffine (j ≫ f) := fun T _ g ↦ by
  obtain ⟨P, π, t, sq, n, i, hi, hiπ⟩ := hf T g
  have hs : AlgebraicGeometry.IsClosedImmersion
    ((BigFppfOver.toScheme B S hS).map (hj.rep.snd t)) := hj.property_snd t
  refine ⟨hj.rep.pullback t, hj.rep.snd t ≫ π, hj.rep.fst t, ?_,
    n, (BigFppfOver.toScheme B S hS).map (hj.rep.snd t) ≫ i, inferInstance, ?_⟩
  · rw [Functor.map_comp]
    exact (hj.rep.isPullback t).paste_vert sq
  · rw [Functor.map_comp, Category.assoc, hiπ]

/-- Being projective over affine schemes is stable under base change. -/
theorem of_isPullback {f : F ⟶ G} (hf : IsProjectiveOverAffine f) {a : F' ⟶ F} {f' : F' ⟶ G'}
    {b : G' ⟶ G} (sq : IsPullback a f' f b) : IsProjectiveOverAffine f' := fun T _ g ↦ by
  obtain ⟨P, π, t, sqP, h⟩ := hf T (g ≫ b)
  exact ⟨P, π, _, IsPullback.of_right' sqP sq, h⟩

/-- The fibre product of two spaces over `G` that are projective over affine schemes is projective
over affine schemes. -/
theorem comp_of_isPullback {f : F ⟶ G} (hf : IsProjectiveOverAffine f) {f' : F' ⟶ G}
    (hf' : IsProjectiveOverAffine f') {R : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a : R ⟶ F'}
    {p : R ⟶ F} (sq : IsPullback a p f' f) : IsProjectiveOverAffine (p ≫ f) := fun T _ g ↦ by
  obtain ⟨P, π, t, sqP, h⟩ := hf T g
  obtain ⟨P', π', t', sqP', h'⟩ := hf' T g
  have sq₀ := IsPullback.of_hasPullback π' π
  have sq₁ := (sq₀.map yoneda).paste_horiz sqP'
  rw [← sqP.w] at sq₁
  have sq₂ := (IsPullback.of_right' sq₁ sq).paste_vert sqP
  have sq₃ := sq₀.map (BigFppfOver.toScheme B S hS)
  rw [← Functor.map_comp] at sq₂
  refine ⟨_, _, _, sq₂, ?_⟩
  rw [Functor.map_comp]
  exact ((h'.baseChange _).of_iso sq₃.isoPullback.symm (Iso.refl _) (by simp)).comp h

end IsProjectiveOverAffine

/-- **The projective bundle of a module of finite type is projective over affine schemes**: for `ℰ`
quasi-coherent of finite type on `X` and an affine scheme `T` over `X`, the scheme `T ×_X 𝐏(ℰ)` is
closed in some `ℙⁿ_T`. -/
theorem isProjectiveOverAffine_projectiveBundleπ (X : AlgebraicSpaces B S hS)
    (E : SheafOfModules.{u} (structureRingSheaf B S hS X)) (hE : E.IsQuasicoherentOnSite)
    (hb : SymmetricAlgebraBounded X E) (hft : SheafOfModules.IsFiniteTypeOnSite E) :
    IsProjectiveOverAffine (projectiveBundleπ X E hE hb).hom := fun T _ g ↦ by
  have := isQuasicoherent_pointZariskiModule X E hE T g
  have := isFiniteType_pointZariskiModule X E hE hft T g
  let d := (projectiveBundleSituation X E hE hb).relativeProjPoints
  let e : (BigFppfOver.toScheme B S hS).obj (d.fibre T g) ≅
      (Stacks.SymGraded.schemeProjectiveBundle (pointZariskiModule X E T g)
        (Stacks.SymGraded.isQuasicoherentPieces_of_isQuasicoherent _)).scheme :=
    d.fibreIso T g ≪≫ relativeProjCongr (pointAlgebraSymmetricHom X E hE hb T g)
      (isIso_pointAlgebraSymmetricHom_app X E hE hb T g)
  have h : IsProjective ((BigFppfOver.toScheme B S hS).map (d.fibreHom T g)) :=
    isProjective_of_isClosedImmersion (pointZariskiModule X E T g) e.hom
      ((Category.assoc _ _ _).trans ((congrArg ((d.fibreIso T g).hom ≫ ·)
        (relativeProjCongr_hom_comp_toBase _ _)).trans (d.fibreHom_comp T g).symm))
  exact ⟨d.fibre T g, d.fibreHom T g, d.fibreToSpace T g, d.isPullback T g,
    isProjectiveMorphism_of_isProjective_of_isAffine _ h⟩

end AlgebraicGeometry.Space
