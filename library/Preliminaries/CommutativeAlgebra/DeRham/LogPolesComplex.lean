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
# The logarithmic differential of a unit

## Main definitions

* `DCAG.LogPoles.dlogUnit`: the one-form `dlog u = u⁻¹ du` of a unit `u`.

## References

* [Stacks Project, Tag 0FMW](https://stacks.math.columbia.edu/tag/0FMW)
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
