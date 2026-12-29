/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/AmpleFormalSystemAmbient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import SchemeTheory.CohomologyOfSchemes.Algebraization
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TensorProduct.Quotient
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective

/-!
# The ambient projective space of Grothendieck's algebraization theorem

We define the projective space `ℙᴺ_S` over `S = Spec A` and its structure morphism, and show that
it is H-projective and proper over `S`. Given a tower of schemes `Xₙ` over the thickenings `Sₙ` of
`S` with cartesian squares, and a compatible tower of morphisms `gₙ : Xₙ ⟶ ℙᴺ_ℤ` to the integral
model, we construct the induced morphisms `Xₙ ⟶ ℙᴺ_S ×_S Sₙ` into the adic base changes of `ℙᴺ_S`
and show that their squares over the transition maps are cartesian.

## Main definitions

* `DCAG.AmpleFormalSystemAmbient.ambient` and
  `DCAG.AmpleFormalSystemAmbient.ambientHom` — the scheme `ℙᴺ_{Spec A}` and its structure
  morphism to `Spec A`.

## Main results

* `DCAG.AmpleFormalSystemAmbient.isProjectiveMorphism_ambientHom` and
  `DCAG.AmpleFormalSystemAmbient.isProper_ambientHom` — the ambient scheme is H-projective, and
  hence proper, over `Spec A`.

## References

* [Stacks Project, Tag 089A](https://stacks.math.columbia.edu/tag/089A)
* [Stacks Project, Tag 0899](https://stacks.math.columbia.edu/tag/0899)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AmpleFormalSystemAmbient

variable (A : Type u) [CommRing A] (I : Ideal A) (N : ℕ)

/-! ### The ambient scheme -/

/-- The projective space `ℙᴺ_{Spec A}` over `Spec A`. -/
public abbrev ambient : Scheme.{u} := projectiveSpaceOver N (Spec (.of A))

/-- The structure morphism `ℙᴺ_{Spec A} ⟶ Spec A`. -/
public abbrev ambientHom : ambient A N ⟶ Spec (.of A) := ambient A N ↘ Spec (.of A)

/-- **The ambient scheme is proper over `Spec A`.** -/
public instance isProper_ambientHom : IsProper (ambientHom A N) :=
  isProper_projectiveSpaceOver N _

end DCAG.AmpleFormalSystemAmbient

end
