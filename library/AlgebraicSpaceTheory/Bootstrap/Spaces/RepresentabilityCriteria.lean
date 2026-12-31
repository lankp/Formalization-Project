/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentabilityCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfae
public import Preliminaries.Categories.Pullback
public import Preliminaries.Topology.Sober.Defs

/-!
# Representable morphisms and quasi-affine morphisms of algebraic spaces

A representable morphism of presheaves is representable by algebraic spaces.  Quasi-affine morphisms
of presheaves are stable under composition with isomorphisms.

## Main results

* `AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces.of_relativelyRepresentable`
* `AlgebraicGeometry.Space.respectsIso_isQuasiAffineHom`: quasi-affine morphisms of algebraic spaces
  are stable under composition with isomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-! ### Morphisms representable by algebraic spaces -/

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A representable morphism of presheaves is representable by algebraic spaces. -/
theorem IsRepresentableByAlgebraicSpaces.of_relativelyRepresentable
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {a : F ⟶ G}
    (ha : yoneda.relativelyRepresentable a) :
    IsRepresentableByAlgebraicSpaces B S hS a := fun _ ξ ↦
  (isAlgebraicSpace_yoneda B S hS (ha.pullback ξ)).of_iso
    (ha.isPullback ξ).flip.isoPullback

/-! ### Quasi-affineness respects isomorphisms -/

/-- The composite of an isomorphism and a quasi-affine morphism is quasi-affine. -/
theorem IsQuasiAffineHom.iso_comp {F F' G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F' ⟶ F)
    [IsIso e] {f : F ⟶ G} (hf : IsQuasiAffineHom B S hS f) :
    IsQuasiAffineHom B S hS (e ≫ f) :=
  IsQuasiAffineHom.of_isPullback (g := 𝟙 G)
    (IsPullback.of_horiz_isIso (fst := e) (snd := e ≫ f) ⟨by simp⟩) hf

/-- The composite of a quasi-affine morphism and an isomorphism is quasi-affine. -/
theorem IsQuasiAffineHom.comp_iso {F G G' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G}
    (e : G ⟶ G') [IsIso e] (hf : IsQuasiAffineHom B S hS f) :
    IsQuasiAffineHom B S hS (f ≫ e) :=
  IsQuasiAffineHom.of_isPullback (g := inv e)
    (IsPullback.of_horiz_isIso (fst := 𝟙 F) (snd := f ≫ e) ⟨by simp⟩) hf

/-- The quasi-affine morphisms of algebraic spaces over `S` are stable under composition with
isomorphisms. -/
instance respectsIso_isQuasiAffineHom :
    MorphismProperty.RespectsIso
      (fun {X Y} (f : X ⟶ Y) ↦ IsQuasiAffineHom B S hS f.hom :
        MorphismProperty (AlgebraicSpaces B S hS)) :=
  MorphismProperty.RespectsIso.mk _
    (fun e _ hf ↦ IsQuasiAffineHom.iso_comp e.hom.hom hf)
    (fun e _ hf ↦ IsQuasiAffineHom.comp_iso e.hom.hom hf)

end AlgebraicGeometry.Space

end
