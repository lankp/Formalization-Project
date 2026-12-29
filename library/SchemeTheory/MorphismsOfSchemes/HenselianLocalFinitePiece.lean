/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/HenselianLocalFinitePiece.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.EtaleSection
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.QuasiFiniteSplit
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.ArtinianIdempotents
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.ProductOfLocalRings
public import Mathlib.RingTheory.Localization.Away.Lemmas
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A finite piece of a quasi-finite morphism over a henselian local scheme

Let `R` be a henselian local ring and `f : X ⟶ Spec R` a morphism of schemes which is locally
of finite type and locally quasi-finite, and let `x` be a point of `X` over the closed point.
Then `x` has an open neighbourhood `U` such that `U ⟶ Spec R` is finite and `x` is the only
point of `U` over the closed point. This is the step of the proof of Stacks 0CVB which applies
Stacks 02LK over the strictly henselian base `Spec 𝒪_{Y, ȳ}`: over a henselian local base no
étale base change is needed.

## Implementation notes

The neighbourhood is `D(h)` inside an affine open `Spec Γ(X, V)` around `x`, for the idempotent
`h` of `exists_isIdempotentElem_finite_forall_eq_of_quasiFiniteAt`; it is the open range of
`Spec Γ(X, V)_h ⟶ X`, whose composite to `Spec R` is the spectrum of the finite ring map
`R → Γ(X, V)_h`.

## References

* [Stacks Project, Tag 02LK](https://stacks.math.columbia.edu/tag/02LK)
* [Stacks Project, Tag 04GG](https://stacks.math.columbia.edu/tag/04GG)
* [Stacks Project, Tag 0CVB](https://stacks.math.columbia.edu/tag/0CVB)
-/

@[expose] public section

universe u

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

/-- Evaluating a composite of morphisms of schemes at a point, from an equation of morphisms. -/
theorem Scheme.Hom.apply_eq_of_comp_eq {X Y Z : Scheme.{u}} {a : X ⟶ Y} {b : Y ⟶ Z}
    {c : X ⟶ Z} (h : a ≫ b = c) (x : X) : b (a x) = c x := by
  rw [← h, Scheme.Hom.comp_apply]

end AlgebraicGeometry

end
