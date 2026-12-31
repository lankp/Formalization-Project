/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/TorComparison/Resolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.RingTheory.Flat.Basic
public import Preliminaries.MoreOnAlgebra.Augmentation
public import Preliminaries.MoreOnAlgebra.Regular
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs

/-!
# The terms of the Koszul complex are free

The terms `⋀ⁿ(R^r)` of the Koszul complex of a sequence of length `r` are free `R`-modules, so they
are projective and flat.

## References

* [Stacks Project, Tag 0623](https://stacks.math.columbia.edu/tag/0623)
* [Stacks Project, Tag 062E](https://stacks.math.columbia.edu/tag/062E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace Koszul

variable {R : Type u} [CommRing R] {r : ℕ}

/-- The terms of the Koszul complex of a sequence are free. -/
instance instFreeSeqComplexX (f : Fin r → R) (i : ℕ) :
    Module.Free R ((Koszul.seqComplex f).X i) :=
  inferInstanceAs (Module.Free R (⋀[R]^i (Fin r → R)))

/-- The terms of the Koszul complex of a sequence are projective. -/
instance instProjectiveSeqComplexX (f : Fin r → R) (i : ℕ) :
    Projective ((Koszul.seqComplex f).X i) :=
  inferInstanceAs (Projective (ModuleCat.of R (⋀[R]^i (Fin r → R))))

/-- The terms of the Koszul complex of a sequence are flat. -/
instance instFlatSeqComplexX (f : Fin r → R) (i : ℕ) :
    Module.Flat R ((Koszul.seqComplex f).X i) :=
  inferInstanceAs (Module.Flat R (⋀[R]^i (Fin r → R)))

end Koszul
