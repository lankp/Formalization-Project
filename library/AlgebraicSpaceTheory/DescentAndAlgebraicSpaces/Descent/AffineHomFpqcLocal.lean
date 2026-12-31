/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineHomFpqcLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import Preliminaries.Topology.Dimension.SpecializingSurjection

/-!
# Base change of affine morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isAffineHom_of_isPullback`,
  `AlgebraicGeometry.Space.isAffineHom_hom_of_isPullback`: affine morphisms are stable under base
  change, among presheaves and among algebraic spaces.
* `AlgebraicGeometry.Space.respectsIso_isAffineHom`: being affine respects isomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Affine morphisms of presheaves on the big fppf site of `S` are stable under base change. -/
theorem isAffineHom_of_isPullback {F G F' G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : F ⟶ G} {g : G' ⟶ G} {p : F' ⟶ F} {q : F' ⟶ G'} (h : IsPullback p q f g)
    (hf : IsAffineHom B S hS f) : IsAffineHom B S hS q := by
  intro Z k
  obtain ⟨W, p₀, q₀, hpb⟩ := hf Z (k ≫ g)
  exact ⟨W, _, q₀, hpb.of_right' h⟩

/-- The composite of an isomorphism and an affine morphism of presheaves is affine. -/
theorem isAffineHom_iso_comp {F F' G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F' ⟶ F)
    [IsIso e] {f : F ⟶ G} (hf : IsAffineHom B S hS f) : IsAffineHom B S hS (e ≫ f) :=
  isAffineHom_of_isPullback (g := 𝟙 G)
    (IsPullback.of_horiz_isIso (fst := e) (snd := e ≫ f) ⟨by simp⟩) hf

/-- The composite of an affine morphism of presheaves and an isomorphism is affine. -/
theorem isAffineHom_comp_iso {F G G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (e : G ⟶ G') [IsIso e] (hf : IsAffineHom B S hS f) : IsAffineHom B S hS (f ≫ e) :=
  isAffineHom_of_isPullback (g := inv e)
    (IsPullback.of_horiz_isIso (fst := 𝟙 F) (snd := f ≫ e) ⟨by simp⟩) hf

/-- Affine morphisms of algebraic spaces over `S` are stable under base change (see [Stacks, Tag
03WG]). -/
theorem isAffineHom_hom_of_isPullback {F G H K : AlgebraicSpaces B S hS}
    {f : F ⟶ H} {g : G ⟶ H} {p : K ⟶ F} {q : K ⟶ G} (h : IsPullback p q f g)
    (hf : IsAffineHom B S hS f.hom) : IsAffineHom B S hS q.hom :=
  isAffineHom_of_isPullback (AlgebraicSpaces.isPullback_hom _ _ _ h) hf

/-- Being an affine morphism of algebraic spaces over `S` respects isomorphisms. -/
instance respectsIso_isAffineHom :
    MorphismProperty.RespectsIso
      (fun {X Y} (f : X ⟶ Y) ↦ IsAffineHom B S hS f.hom :
        MorphismProperty (AlgebraicSpaces B S hS)) :=
  MorphismProperty.RespectsIso.mk _
    (fun e _ hf ↦ isAffineHom_iso_comp e.hom.hom hf)
    (fun e _ hf ↦ isAffineHom_comp_iso e.hom.hom hf)

end AlgebraicGeometry.Space

end
