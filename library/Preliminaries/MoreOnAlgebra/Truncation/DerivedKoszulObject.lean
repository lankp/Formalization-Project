/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/Truncation/DerivedKoszulObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs

/-!
# The Koszul complex of a sequence as an object of the derived category of a scheme

Let `f₁, …, f_r` be elements of a commutative ring `A`. This file defines the open subscheme of
`Spec A` on which not all `f_i` vanish, and the sheaf version of the Koszul complex `K_•(f₁, …,
f_r)` as an object of `D(𝒪_{Spec A})`.

## Main definitions

* `DCAG.Koszul.Truncation.openComplement`: the open set `⋃ D(f_i)`.
* `DCAG.Koszul.Truncation.koszulObject`: the Koszul complex as an object of `D(𝒪_{Spec A})`.

## Implementation notes

The Koszul complex is a chain complex indexed by `ℕ`. It is read as a cochain complex in degrees
`≤ 0`. The derived category is an argument, since the direct sums in Stacks 09IS and 0A9A need one
whose morphisms lie in the universe of the modules.

## References

* [Stacks Project, Tag 0GEK](https://stacks.math.columbia.edu/tag/0GEK)
* [Stacks Project, Tag 0623](https://stacks.math.columbia.edu/tag/0623)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe w u

namespace DCAG.Koszul.Truncation

/-- The functor `M ↦ M^~` from modules to sheaves of modules preserves zero morphisms. -/
instance tilde_functor_preservesZeroMorphisms (A : Type u) [CommRing A] :
    (tilde.functor (CommRingCat.of A)).PreservesZeroMorphisms :=
  ⟨fun _ _ ↦ tilde.map_zero (R := CommRingCat.of A)⟩

/-- The open subset `⋃ D(f_i)` of `Spec A`, for a finite sequence `f` in `A`. -/
abbrev openComplement {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A) : (Spec (.of A)).Opens :=
  ⨆ i, (Spec (.of A)).basicOpen ((Scheme.ΓSpecIso (.of A)).inv (f i))

/-- The Koszul complex `K_•(f₁, …, f_r)^~` in degrees `≤ 0`, as an object of the derived category of
`𝒪_{Spec A}`-modules. -/
abbrev koszulObject {A : Type u} [CommRing A] {r : ℕ}
    [HasDerivedCategory.{w} (Spec (CommRingCat.of A)).Modules] (f : Fin r → A) :
    DerivedCategory (Spec (.of A)).Modules :=
  DerivedCategory.Q.obj
    (((tilde.functor (.of A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat))

end DCAG.Koszul.Truncation
