/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/CoordinateBlowupFormsDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.CartierCentre
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjOfPolynomialOneVariable
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceZero
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.Divisors.DivisorInvertibleSheaf
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import SchemeTheory.Divisors.ExceptionalCartier
public import SchemeTheory.Divisors.DivisorSum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Blowup.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.RingHom.Smooth
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import SchemeTheory.MorphismsOfSchemes.Differentials.DifferentialMap
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Preliminaries.SheavesOfModules.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import Preliminaries.CommutativeAlgebra.Kaehler.JacobiZariski
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import SchemeTheory.MorphismsOfSchemes.Differentials.FormallyUnramified
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Transport
public import SchemeTheory.MoreOnMorphisms.Smooth.CotangentQuasicoherent
public import Mathlib.AlgebraicGeometry.Gluing
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
public import Preliminaries.CommutativeAlgebra.CechAcyclicity
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.LimitsOfSchemes.AffineTilde

/-!
# Direct images of differential forms along the standard coordinate blowup

Fix a ring `R`, put `S = Spec(R)` and fix integers `0 ≤ m` and `1 ≤ n`. Let

`Z = 𝐀^m_S ⟶ 𝐀^{m+n}_S = X`

be the coordinate closed immersion, let `b : L ⟶ X` be the blowing up of `X` along `Z`, and let
`P = 𝐏^{n-1}_Z` with its projection `p : P ⟶ Z`. This is the standing situation of Section 50.16
of the source, in which [Stacks, Tag 0FUR] compares differential forms upstairs and downstairs.
`StacksFrontier.AlgebraicGeometry.DeRham.BlowupDifferentialFormsComparison` sets up `S`, `X`, `L`
and `b`; this file adds the centre `Z`, the projective bundle `P` and its projection `p`, the two
canonical maps on direct images of relative differential forms

`Ω^a_{X/S} ⟶ b_*Ω^a_{L/S}` and `Ω^a_{Z/S} ⟶ p_*Ω^a_{P/S}`,

and the two clauses of the tag that assert these are isomorphisms, in the case `n = 1`.

Both maps are instances of one construction: the transpose, under `f^* ⊣ f_*`, of the canonical
map `f^*Ω^a_{X/S} ⟶ Ω^a_{Y/S}` of [Stacks, Tag 01UV] attached to a morphism `f : Y ⟶ X` of
schemes over `S`. Whenever `f` is an isomorphism that transpose is an isomorphism, and `n = 1`
is exactly the case in which both `b` and `p` are isomorphisms.

## Which clauses of the tag this is, and what is not proved

The tag has three clauses, for every `a ≥ 0`: that `Ω^a_{X/S} ⟶ b_*Ω^a_{L/S}` is an isomorphism,
that `Ω^a_{Z/S} ⟶ p_*Ω^a_{P/S}` is an isomorphism, and that `Rb_*Ω^a_{L/S} ⟶ i_*Rp_*Ω^a_{P/S}`
is an isomorphism on cohomology sheaves in degrees `≥ 1`. What is proved below is the first two
clauses, in **every** degree `a`, but only in the case `n = 1`; the attribute strings say so.
This is the case the source's own proof of clause (1) disposes of first, and the case in which
clause (2) is the statement that `P` is the centre. Clause (2) at general `n` in the single
degree `a = 0` is proved in the sibling file
`StacksFrontier.AlgebraicGeometry.DeRham.CoordinateBundleFormsDegreeZero`.

Three things are **not** proved here.

* **Clauses (1) and (2) for `n > 1`.** The source's proof of clause (2) decomposes
  `Ω^a_{P/S}` as the direct sum over `a = r + s` of `pr₁^*Ω^r_{Z/S} ⊗ pr₂^*Ω^s_{𝐏^{n-1}_S/S}`
  and pushes each summand forward by the projection formula, so that only the `s = 0` summand
  survives. That decomposition of the forms of a product is not available in the development,
  and neither is the projection formula in the shape the argument needs; the one input of the
  argument that does exist is the vanishing of the higher direct images of the twists of the
  structure sheaf of projective space
  (`SchemeTheory.CohomologyOfSchemes.Vanishing`). The source's
  proof of clause (1) for `n > 1` runs through the affine blowup charts `A[A₊/yᵢ]` and the
  statement that a form on the blowup vanishing off the exceptional divisor vanishes.
  The exception is the single degree `a = 0` of clause (2), where both sides are structure
  sheaves and the assertion is `p_*𝒪_P = 𝒪_Z`. That degree *is* proved, at every `n`, in the
  sibling file `StacksFrontier.AlgebraicGeometry.DeRham.CoordinateBundleFormsDegreeZero`: the
  degree-zero identification `AlgebraicGeometry.Scheme.Hom.relativeDifferentialFormsZeroIso`
  is shown there to be compatible with
  `AlgebraicGeometry.Scheme.Hom.relativeDifferentialFormsMap`, so that the comparison map below
  is in degree `0` the canonical map on structure sheaves, and that map is an isomorphism
  because the direct image of the structure sheaf of projective space is the structure sheaf of
  the base. What remains unproved in clause (2) at `n > 1` is therefore the degrees `a > 0`.
* **Clause (3), in any case at all.** It is a statement about the cohomology sheaves of the right
  derived pushforwards, and the affine-local computations it rests on
  (`Preliminaries.CommutativeAlgebra.DeRham.WeightComparison`, `DCAG.RingTheory.DeRham`
  `.LaurentResidue`) are carried only affine-locally, by their own attribute strings; the
  Hodge cohomology of projective space it also needs
  (`StacksFrontier.AlgebraicGeometry.DeRham.ProjectiveSpaceHodgeCohomology`) is carried only
  conditionally on an undischarged filtration hypothesis.
* **The identification of `P` with the exceptional divisor `E` of the blowup.** The tag's
  Situation provides it, and clause (3) uses it; nothing below needs it, so nothing below
  asserts it.

## Implementation notes

The degree of a form is an integer in `AlgebraicGeometry.Scheme.Hom.relativeDifferentialForms`,
while the source's `a` is a natural number bounded below by `0`. The two maps below are therefore
indexed by a natural number cast into `ℤ`, which makes the source's constraint `a ≥ 0` automatic
and the statements below genuinely quantified over every degree the tag speaks about.

`P` is `AlgebraicGeometry.projectiveSpaceOver (n-1) Z`, the fibre product of `Z` with the
integral model `𝐏^{n-1}_ℤ` over the terminal scheme. This is the source's `Z ×_S 𝐏^{n-1}_S`,
because `𝐏^{n-1}_S` is itself the base change of the integral model to `S`, and the source
identifies that fibre product with `𝐏^{n-1}_Z`. Its projection to `Z` is the canonical `Over`
structure, that is, the first projection of the fibre product.

For `n = 1` the centre is cut out on the whole of the affine scheme `X` by the single coordinate
`y₁`, which is a nonzerodivisor, so `Z ⊆ X` is an effective Cartier divisor and `b` is an
isomorphism by [Stacks, Tag 0807]. At `n = 1` the bundle is `P = 𝐏⁰_Z`, the base change of
`Proj` of a polynomial ring in one variable, which is the spectrum of its ring of coefficients
and so terminal; hence `p` is an isomorphism too. The first of those two facts is
`DCAG.DeRham.isIso_coordinateBlowupToAmbient_one`, in the ambient situation file
`StacksFrontier.AlgebraicGeometry.DeRham.BlowupDifferentialFormsComparison`, and is reused from
there rather than restated.

The adjunction unit `ℱ ⟶ f_*f^*ℱ` is an isomorphism when `f` is, because pullback along an
isomorphism is an equivalence of categories
(`AlgebraicGeometry.Scheme.Modules.isEquivalence_pullback_of_isIso`); that is reused rather than
restated.

## References

* [Stacks Project, Tag 0FUR](https://stacks.math.columbia.edu/tag/0FUR)
* [Stacks Project, Tag 0FUB](https://stacks.math.columbia.edu/tag/0FUB)
* [Stacks Project, Tag 0807](https://stacks.math.columbia.edu/tag/0807)
* [Stacks Project, Tag 01UV](https://stacks.math.columbia.edu/tag/01UV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.DeRham

variable (R : Type u) [CommRing R] (m n : ℕ)

/-! ### The case `n = 1`: both `b` and `p` are isomorphisms -/

section OneCoordinate

open MvPolynomial
/-- **`𝐏⁰` over the integers is a terminal scheme.** `Proj` of a graded polynomial ring in one
variable is the spectrum of its ring of coefficients, and the spectrum of `ULift ℤ` is
terminal. -/
theorem isIso_terminalFrom_projectiveSpaceAtUniverse_of_zero :
    IsIso (terminal.from (AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 0)) := by
  have hspec : IsIso (terminal.from (Spec (.of (ULift.{u} ℤ)))) :=
    isIso_of_isTerminal specULiftZIsTerminal terminalIsTerminal _
  have e : AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 0 ≅ Spec (.of (ULift.{u} ℤ)) :=
    AlgebraicGeometry.ProjectiveSpace.oneVariableProjIsoSpec (ULift.{u} ℤ)
  have hcomp : terminal.from (AlgebraicGeometry.projectiveSpaceAtUniverse.{u} 0) =
      e.hom ≫ terminal.from (Spec (.of (ULift.{u} ℤ))) := terminal.hom_ext _ _
  rw [hcomp]
  infer_instance

end OneCoordinate

end DCAG.DeRham

end
