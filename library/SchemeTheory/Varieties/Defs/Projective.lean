/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Projective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import SchemeTheory.Divisors.NormInvertible.Recognition
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.Projective.AffineBase
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.Varieties.Defs.Basic

/-!
# Projective varieties

Let `k` be a field. A *projective variety* over `k` is a variety over `k` whose structure
morphism is projective. Equivalently, it is H-projective: the variety is isomorphic over `k` to a
closed subscheme of a projective space over `k`.

## Main definitions

* `AlgebraicGeometry.IsProjectiveVariety`: a projective variety over a field.

## Main results

* `AlgebraicGeometry.isProjectiveVariety_iff_isProjectiveMorphism`: a variety is projective if and
  only if its structure morphism is H-projective.
* `AlgebraicGeometry.isProjectiveVariety_iff_isProjective`: a variety is projective if and only if
  its structure morphism is projective.

## References

* [Stacks Project, Tag 04L1](https://stacks.math.columbia.edu/tag/04L1)
* [Stacks Project, Tag 01WB](https://stacks.math.columbia.edu/tag/01WB)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A variety over a field is projective if its structure morphism is H-projective. -/
@[stacks 04L1 "projective_variety"]
class IsProjectiveVariety (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : Prop extends IsVariety k f where
  /-- The structure morphism of a projective variety is H-projective. -/
  isProjective : IsProjectiveMorphism f

/-- A scheme over a field is a projective variety if and only if it is a variety and its structure
morphism is H-projective. -/
theorem isProjectiveVariety_iff (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) :
    IsProjectiveVariety k f ↔ IsVariety k f ∧ IsProjectiveMorphism f :=
  ⟨fun h ↦ ⟨h.toIsVariety, h.isProjective⟩,
    fun ⟨hv, hp⟩ ↦ { toIsVariety := hv, isProjective := hp }⟩

/-- A variety over `k` is projective if and only if its structure morphism is H-projective, that
is, if and only if it is isomorphic over `k` to a closed subscheme of $\mathbb{P}^n_k$ for
some `n`. -/
@[simp, stacks 04L1 "projective_variety_closed_subscheme"]
theorem isProjectiveVariety_iff_isProjectiveMorphism (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsVariety k f] :
    IsProjectiveVariety k f ↔ IsProjectiveMorphism f := by
  rw [isProjectiveVariety_iff, and_iff_right ‹IsVariety k f›]

/-- A scheme over a field is a projective variety if and only if it is a variety and its structure
morphism is projective. -/
@[stacks 04L1 "projective_variety_2"]
theorem isProjectiveVariety_iff_isVariety_and_isProjective (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) :
    IsProjectiveVariety k f ↔ IsVariety k f ∧ IsProjective f := by
  rw [isProjectiveVariety_iff, isProjective_iff_isProjectiveMorphism_of_isAffine]

/-- A variety over a field is projective if and only if its structure morphism is projective. -/
theorem isProjectiveVariety_iff_isProjective (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsVariety k f] :
    IsProjectiveVariety k f ↔ IsProjective f := by
  rw [isProjectiveVariety_iff_isVariety_and_isProjective, and_iff_right ‹IsVariety k f›]

/-- A projective variety is proper. -/
instance (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [h : IsProjectiveVariety k f] : IsProperVariety k f := by
  have := h.toIsVariety
  have := isProper_of_isProjectiveMorphism f h.isProjective
  exact IsProperVariety.mk

end AlgebraicGeometry

end
