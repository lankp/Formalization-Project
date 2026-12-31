/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RegularSectionSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact

/-!
# The short exact sequence of a regular section

Let `L` be a sheaf of modules on a scheme `X`, let `s` be a global section of `L` and write `f : 𝒪_X
⟶ L` for multiplication by `s`. Let `i : Z ⟶ X` be a closed subscheme and `g : L ⟶ i_* i^* L` the
unit of the adjunction. The sequence

`0 ⟶ 𝒪_X ⟶ L ⟶ i_* i^* L ⟶ 0`

is short exact if `f` is a monomorphism and `g` identifies `i_* i^* L` with the cokernel of `f`.

## Main results

* `CategoryTheory.ShortComplex.shortExact_of_cokernelIso`

## References

* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 01WY](https://stacks.math.columbia.edu/tag/01WY)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- If `f` is a monomorphism and `e : cokernel f ≅ D` is an isomorphism through which the cokernel
projection factors as `g`, then `f ≫ g = 0` and `0 ⟶ A ⟶ B ⟶ D ⟶ 0` is short exact. -/
theorem shortExact_of_cokernelIso {A B D : C} (f : A ⟶ B) (hf : Mono f) {g : B ⟶ D}
    (e : cokernel f ≅ D) (he : cokernel.π f ≫ e.hom = g) :
    ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).ShortExact := by
  have := hf
  have hcomp : f ≫ g = 0 := by
    rw [← he, ← Category.assoc, cokernel.condition, zero_comp]
  refine ⟨hcomp, ?_⟩
  refine shortExact_of_iso (S₁ := ShortComplex.mk f (cokernel.π f) (cokernel.condition f))
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e ?_ ?_) (shortExact_mk_cokernel_π f)
  · simp
  · simpa using he.symm

end CategoryTheory.ShortComplex

end
