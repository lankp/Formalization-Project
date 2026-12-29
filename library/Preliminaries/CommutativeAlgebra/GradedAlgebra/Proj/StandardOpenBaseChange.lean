/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GradedAlgebra/Proj/StandardOpenBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.Maps
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.Construction
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Base change on standard opens of Proj

Let `A` be a graded algebra over a commutative ring `R`, with grading `𝒜 : ℕ → Submodule R A`,
and let `R'` be an `R`-algebra. Extension of scalars commutes with taking the degree-zero part of
the localization at a homogeneous element `f` of degree `d`: the canonical map

`R' ⊗[R] A₍f₎ → (R' ⊗[R] A)₍1 ⊗ f₎`,  `r ⊗ x ↦ r * (1 ⊗ x)`,

is an isomorphism of `R'`-algebras, and the same formula gives an isomorphism for every twist
`A(n)₍f₎` of the graded algebra. The two families of isomorphisms are compatible: the one on
twists is linear over the one on degree-zero rings.

Both maps are shown to be bijective by the same argument. Every element of a degree-zero
localization is a fraction `x / f ^ k` with `x` homogeneous, so after base change every element
comes from a numerator in a single homogeneous piece `R' ⊗[R] 𝒜 e`; surjectivity is then the
surjectivity of `Submodule.toBaseChange` onto the base-changed piece, and injectivity is the fact
that an element of `R' ⊗[R] 𝒜 e` killed by a power of `1 ⊗ f` is already zero after multiplying
by that power, which `DirectSum.IsInternal.toBaseChange_injective` reads back inside the piece.

## Main definitions

* `DCAG.ProjStandardOpenBaseChange.twistAway` is the degree-zero localization of a twist.

## Implementation notes

The base-changed graded ring is the literal tensor product `R' ⊗[R] A`, graded by the scalar
extensions of the homogeneous pieces. The twist `A(n)₍f₎` is represented inside `A[1/f]` as the
span, over the degree-zero ring `A₍f₎`, of the fractions whose numerator has degree `k * d + n`
and whose denominator is `f ^ k`. Writing that degree condition in `ℤ` permits arbitrary twists
while the ring itself remains nonnegatively graded. The formulas on pure tensors make both
isomorphisms canonical, and `twistEquiv_smul` records their compatibility.

`DCAG.ProjBaseChange.includeRight`, with the grading `DCAG.ProjBaseChange.grading`, is the
same graded map when `R`, `A` and `R'` lie in one universe; here the three universes are
independent.

## References

* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
-/

@[expose] public section

open Algebra TensorProduct
open HomogeneousLocalization

universe u v w

namespace DCAG.ProjStandardOpenBaseChange

variable {R : Type u} {R' : Type v} {A : Type w}
variable [CommRing R] [CommRing R'] [CommRing A]
variable [Algebra R R'] [Algebra R A]

/-- The degree-zero localization of the twist `A(n)` at a homogeneous element
`f` of degree `d`.  It is the submodule of `A[1/f]` spanned over `A_(f)` by
the fractions `x / f^k` with `x` homogeneous of degree `k * d + n`.

Writing the degree condition in `ℤ` permits arbitrary twists while the ring
itself remains nonnegatively graded. -/
@[ega "II 8.2.1" "partial"]
noncomputable def twistAway (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (f : A) (d : ℕ) (n : ℤ) :
    Submodule (Away 𝒜 f) (Localization (Submonoid.powers f)) :=
  Submodule.span (Away 𝒜 f)
    {z | ∃ (k e : ℕ) (x : A), (e : ℤ) = (k * d : ℕ) + n ∧ x ∈ 𝒜 e ∧
      z = Localization.mk x
        ⟨f ^ k, Submonoid.pow_mem _ (Submonoid.mem_powers f) k⟩}

/-- The restriction of scalars which makes a localized twist an `R`-module. -/
noncomputable instance instModuleTwistAway (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (f : A) (d : ℕ) (n : ℤ) : Module R (twistAway 𝒜 f d n) :=
  Module.compHom _ (algebraMap R (Away 𝒜 f))

end DCAG.ProjStandardOpenBaseChange
