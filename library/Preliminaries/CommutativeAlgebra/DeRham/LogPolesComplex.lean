/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DeRham/LogPolesComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialQuasiIso
public import Preliminaries.CommutativeAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Wedge
public import Preliminaries.CommutativeAlgebra.SymmetricPower.Presentation
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Laurent
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Koszul

/-!
# The de Rham complex of log poles for a divisor

Let `A → R` be a ring map and let `t ∈ R` cut out the effective Cartier divisor
`Y = Spec (R ⧸ (t))` in `X = Spec R`.  Assume the de Rham complex of log poles is defined for
`Y ⊆ X` over `S = Spec A`, which by Stacks Tag 0FMV means that `g ↦ g · dt` is a split injection
`R → Ω[R⁄A]` and that `Ω^p_{R/A}` is `t`-torsion free for every `p`.  Stacks Tag 0FMW constructs
the complex `Ω^•_{X/S}(log Y)` together with the short exact sequence

`0 → Ω^•_{X/S} → Ω^•_{X/S}(log Y) → Ω^•_{Y/S}[-1] → 0`

and Stacks Tag 0FUA *names* that complex the de Rham complex of log poles for `Y ⊆ X` over `S`.
This file introduces that name, and then proves the fact that entitles the name to its definite
article: the complex depends only on the divisor, not on the local equation chosen to present it.
Two equations of the same divisor differ by a unit, and the two complexes they build are
canonically isomorphic, compatibly with the inclusion of the forms with no pole.

## Main definitions

* `DCAG.LogPoles.dlogUnit`: the one-form `dlog u = u⁻¹ du` of a unit `u`.

## Implementation notes

The complex of Stacks Tag 0FMW is genuine data in the library,
`DCAG.LogPoles.logComplex`, built from the pair model: a form of degree `p + 1` is a pair
`(ω, η)` standing for `ω + dlog t ∧ η`, taken modulo the relations `t ω + dt ∧ η = 0`.  Tag 0FUA
is therefore introduced as a `def` whose body is that complex, not as a predicate and not as an
existence statement; nothing is chosen.

`DCAG.LogPoles.logComplex` needs only the `t`-torsion freeness of the forms, the second
condition of Tag 0FMV, so that is the only hypothesis of
`DCAG.LogPoles.deRhamComplexLogPoles`.  The splitting, the first condition, enters only with
the residue, and so appears only on the statements that mention it.

**Canonicity.**  The source proves the complex independent of the local equation inside the proof
of Tag 0FMW, by observing that `dlog (u t) - dlog t = dlog u` is a section of `Ω_{X/S}`.  In the
pair model that observation becomes an explicit isomorphism: the degree-`p + 1` comparison is
`(ω, η) ↦ (ω + dlog u ∧ η, η)`, which carries the relations for `u t` to the relations for `t`
because `d(u t) = u · dt + t · du`.  It commutes with the differential `(ω, η) ↦ (dω, -dη)`
because `dlog u` is closed, and is the identity on the forms with no pole because those are the
pairs `(ω, 0)`.  Its inverse is the comparison for `u⁻¹`.

The hypotheses are satisfiable: the library establishes both conditions of Tag 0FMV, for a
formally smooth ring map in a tower, in
`DCAG.LogPoles.exists_linearMap_apply_D_eq_one` and
`DCAG.LogPoles.isSMulRegular_exteriorPower_kaehlerDifferential`, and at the scheme level for a
smooth morphism in `AlgebraicGeometry.Scheme.Hom.hasLogPolesDeRhamComplex_of_smooth`.  Those live
in the `DCAG.AlgebraicGeometry.DeRham.LogPoles` tree, which is downstream of this file, so
they are cited rather than imported.

The two complexes have the *same* residue target only up to the equality of ideals
`(u t) = (t)`; the quotients `R ⧸ (u t)` and `R ⧸ (t)` are equal ideals but not the same term, so
compatibility with the residue is not stated here, where it would be an equality between maps
into two different types.  The inclusion, whose source is `Ω^•_{X/S}` for both equations, carries
no such transport, and it is the half that pins the isomorphism down.

## References

* [Stacks Project, Tag 0FUA](https://stacks.math.columbia.edu/tag/0FUA), the definition
* [Stacks Project, Tag 0FMW](https://stacks.math.columbia.edu/tag/0FMW), the construction
* [Stacks Project, Tag 0FMV](https://stacks.math.columbia.edu/tag/0FMV), the hypothesis
-/

@[expose] public noncomputable section

open CategoryTheory KaehlerDifferential

universe u

namespace DCAG.LogPoles

variable {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]

/-! ### `dlog` of a unit -/

/-- **Definition 5.1** (`def:dlog`): the logarithmic differential `dlog u = u⁻¹ du` of a unit `u` of
`R`.

Source statement: "Let $k$ be an algebraically closed field.
Suppose $T$ is a torus over $k$.
Denote by $\partial\colon k(T) \to \Omega^1_{k(T)/k}$ the universal derivation.
We define the \textbf{logarithmic differential} by
$\operatorname{dlog}\colon k(T) \setminus \{0\} \to \Omega^1_{k(T)/k}, \qquad
c \mapsto c^{-1} \partial c.$
Since $\partial$ is a derivation, $\operatorname{dlog}(c c^\prime) = \operatorname{dlog} c +
\operatorname{dlog} c^\prime$ for all nonzero elements $c,c^\prime \in k(T)$."

Here `R` is any algebra over a ring `A`; the source has `A = k` and `R = k(T)`, whose units are the
nonzero elements.  The last sentence of the source is `DCAG.LogPoles.dlogUnit_mul`.

It is the difference `dlog (u t) - dlog t` of the logarithmic differentials of two equations of the
same divisor, and unlike those it is a form with no pole. -/
def dlogUnit (A : Type u) [CommRing A] [Algebra A R] (u : Rˣ) : Ω[R⁄A] :=
  (↑u⁻¹ : R) • KaehlerDifferential.D A R (u : R)

end DCAG.LogPoles

end
