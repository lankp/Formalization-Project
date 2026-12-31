/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.RingTheory.Localization.Cardinality
public import Preliminaries.SetTheory.OpenCover

/-!
# The size of an affine scheme

## Main results

* `AlgebraicGeometry.Scheme.size_of_isAffine`: the size of `Spec R` is the maximum of `ℵ₀` and the
  cardinality of `R`.
* `Cardinal.mk_le_of_isLocalization`: a bound for the cardinality of a localization.

## References

* [Stacks Project, Tag 000P](https://stacks.math.columbia.edu/tag/000P)
-/

@[expose] public section

open Cardinal CategoryTheory Opposite TopologicalSpace

universe u

namespace Cardinal

/-- A localization of a commutative ring `R` has cardinality at most `max ℵ₀ #R`. -/
lemma mk_le_of_isLocalization {R : Type u} [CommRing R] (M : Submonoid R) (A : Type u)
    [CommRing A] [Algebra R A] [IsLocalization M A] :
    #A ≤ max ℵ₀ #R :=
  (IsLocalization.cardinalMk_le M).trans (le_max_right _ _)

end Cardinal

namespace AlgebraicGeometry

/-- The size of an affine scheme with ring of global sections `R` is `max ℵ₀ #R`. -/
@[stacks 000P]
theorem Scheme.size_of_isAffine (S : Scheme.{u}) [IsAffine S] :
    S.size = max ℵ₀ #Γ(S, ⊤) :=
  le_antisymm
    (Scheme.size_le_of_affineCover (fun _ : PUnit.{u + 1} ↦ ⟨⊤, isAffineOpen_top S⟩) (by simp)
      (le_max_left _ _) (by simp) fun _ ↦ le_max_right _ _)
    (max_le S.aleph0_le_size (S.mk_sections_le_size ⟨⊤, isAffineOpen_top S⟩))

end AlgebraicGeometry
