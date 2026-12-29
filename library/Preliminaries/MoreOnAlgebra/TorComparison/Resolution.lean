/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/TorComparison/Resolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Flat.Basic
public import Preliminaries.MoreOnAlgebra.Augmentation
public import Preliminaries.MoreOnAlgebra.Regular
public import Preliminaries.MoreOnAlgebra.Relations
public import Preliminaries.Tags.StacksAttribute

/-!
# The Koszul complex of a Koszul-regular sequence is a free resolution

Let `R` be a commutative ring and `f₁, …, f_r ∈ R`. The Koszul complex `K_•(f₁, …, f_r)` of
`Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs` carries a canonical augmentation onto
`R ⧸ (f₁, …, f_r)` placed in degree `0`: in degree `0` it is the quotient map along
`⋀⁰(Rʳ) ≃ R`, and it kills the image of the degree-one differential because that image is
exactly the ideal `(f₁, …, f_r)`. Its degree-zero homology map is an isomorphism for every
sequence, so the augmentation is a quasi-isomorphism precisely when the higher Koszul homology
vanishes, that is, precisely when `f` is Koszul-regular.

Each term `⋀ⁿ(Rʳ)` of the Koszul complex is a finite free `R`-module, with the basis of wedges
of standard basis vectors. Hence for a Koszul-regular sequence the Koszul complex is a free —
in particular projective and flat — resolution of `R ⧸ (f₁, …, f_r)`, which is what makes it
compute `Tor_*^R(R ⧸ (f), -)`.

## Main definitions

The identification `Koszul.homologyZeroIso : H₀(K_•(f)) ≅ R ⧸ (f₁, …, f_r)`, the computation
`Koszul.range_d_zero` of the image of the degree-zero differential, and
`Koszul.singleZeroHomology_fac` are in the module
`DCAG.AlgebraicGeometry.Intersection.ComputingIntersectionMultiplicities`
`.KoszulResolution`, which this module imports.

## Main results

* `Koszul.instFreeSeqComplexX`, `Koszul.instProjectiveSeqComplexX`,
  `Koszul.instFlatSeqComplexX`: the terms of the Koszul complex are free, hence projective and
  flat.

## References

* [Stacks Project, Tag 0623](https://stacks.math.columbia.edu/tag/0623)
* [Stacks Project, Tag 062E](https://stacks.math.columbia.edu/tag/062E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace Koszul

variable {R : Type u} [CommRing R] {r : ℕ}

/-! ### Freeness of the terms -/

/-- Each term `⋀ⁿ(Rʳ)` of the Koszul complex of a sequence of length `r` is a free
`R`-module. -/
instance instFreeSeqComplexX (f : Fin r → R) (i : ℕ) :
    Module.Free R ((Koszul.seqComplex f).X i) :=
  inferInstanceAs (Module.Free R (⋀[R]^i (Fin r → R)))

/-- Each term of the Koszul complex is a projective object of `ModuleCat R`, being free. -/
instance instProjectiveSeqComplexX (f : Fin r → R) (i : ℕ) :
    Projective ((Koszul.seqComplex f).X i) :=
  inferInstanceAs (Projective (ModuleCat.of R (⋀[R]^i (Fin r → R))))

/-- Each term of the Koszul complex is a flat `R`-module, being free. -/
instance instFlatSeqComplexX (f : Fin r → R) (i : ℕ) :
    Module.Flat R ((Koszul.seqComplex f).X i) :=
  inferInstanceAs (Module.Flat R (⋀[R]^i (Fin r → R)))

end Koszul

end
