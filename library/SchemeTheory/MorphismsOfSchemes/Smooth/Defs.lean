/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Smooth/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Preliminaries.Tags.StacksAttribute

/-!
# Smooth and standard smooth morphisms of schemes

The definitions of smooth morphisms and of smooth morphisms of relative dimension `d` are Mathlib's
`AlgebraicGeometry.Smooth` and `AlgebraicGeometry.SmoothOfRelativeDimension`.

## Main definitions

* `AlgebraicGeometry.IsStandardSmooth`: a morphism of affine schemes is standard smooth.

## References

* [Stacks Project, Tag 01V5](https://stacks.math.columbia.edu/tag/01V5)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory

universe u

add_to_stacks 01V5 "smooth_morphism" AlgebraicGeometry.Smooth
add_to_sga "1 II 1.1" AlgebraicGeometry.Smooth
add_to_sga "3 XI 1.1" AlgebraicGeometry.Smooth
add_to_sga "3 XI 1.6" AlgebraicGeometry.Smooth
add_to_sga "7 XIV 2.1" "partial" AlgebraicGeometry.Smooth
add_to_ega "IV 17.3.1" AlgebraicGeometry.Smooth

add_to_sga "1 II 1.5" "special case" AlgebraicGeometry.SmoothOfRelativeDimension
add_to_sga "4 XVII 6.3.8" "partial" AlgebraicGeometry.SmoothOfRelativeDimension
add_to_sga "7 XIV 2.1" "partial" AlgebraicGeometry.SmoothOfRelativeDimension
add_to_sga "7 XVIII 5.6.8" AlgebraicGeometry.SmoothOfRelativeDimension

/-- **Stacks 01V5.** A morphism of affine schemes is *standard smooth* if the ring map of global
sections is standard smooth. -/
@[stacks 01V5 "standard_smooth_affine"]
public abbrev IsStandardSmooth {X S : AlgebraicGeometry.Scheme.{u}}
    [AlgebraicGeometry.IsAffine X] [AlgebraicGeometry.IsAffine S] (f : X ⟶ S) : Prop :=
  f.appTop.hom.IsStandardSmooth

/-- Standard smoothness of morphisms of affine schemes is invariant under isomorphism of arrows. -/
public lemma isStandardSmooth_iff_of_arrow_iso
    {X S X' S' : Scheme.{u}} [IsAffine X] [IsAffine S] [IsAffine X'] [IsAffine S']
    (f : X ⟶ S) (g : X' ⟶ S') (e : Arrow.mk f ≅ Arrow.mk g) :
    IsStandardSmooth f ↔ IsStandardSmooth g := by
  rw [IsStandardSmooth, IsStandardSmooth, Arrow.iso_w' e,
    Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  let _ : IsIso e.hom.right := inferInstance
  let _ : IsIso e.inv.left := inferInstance
  let _ : IsIso e.hom.right.appTop := by change IsIso (e.hom.right.app ⊤); infer_instance
  let _ : IsIso e.inv.left.appTop := by change IsIso (e.inv.left.app ⊤); infer_instance
  let h := RingHom.isStandardSmooth_respectsIso
  exact (h.cancel_left_isIso e.hom.right.appTop f.appTop).symm.trans
    (h.cancel_right_isIso (e.hom.right.appTop ≫ f.appTop) e.inv.left.appTop).symm

end AlgebraicGeometry
