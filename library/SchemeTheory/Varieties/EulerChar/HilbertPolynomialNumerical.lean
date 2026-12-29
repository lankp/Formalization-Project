/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/EulerChar/HilbertPolynomialNumerical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjOfPolynomialOneVariable
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import SchemeTheory.Divisors.ProjIdealSheaf.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistPowers.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistSection.Basic
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.FieldExtension
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.Basic
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport
public import SchemeTheory.Varieties.EulerChar.ProperVanishing
public import SchemeTheory.Varieties.Curve.SectionDegree
public import Mathlib.Algebra.BigOperators.Finprod
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.EulerChar.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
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
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Radical.NatInt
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

/-!
# The Hilbert polynomial of a coherent sheaf on projective space is a numerical polynomial

For a field `k`, an integer `n ≥ 0` and a coherent sheaf `ℱ` on `ℙⁿ_k`, the function
`d ↦ χ(ℙⁿ_k, ℱ(d))` is a polynomial. This is [Stacks, Tag 08AC], and "is a polynomial" is the
source's own notion of a *numerical polynomial*: by [Stacks, Tag 00JX] a function `f : ℤ → A`
into an abelian group is a numerical polynomial when `f d = ∑_{i ≤ r} (d choose i) • aᵢ` for all
sufficiently large `d`. That is the notion the source's proof produces, since the proof concludes
with [Stacks, Tag 00JZ], whose hypothesis and conclusion are both "is a numerical polynomial" and
whose statement is about functions defined for all sufficiently large arguments. Here it is
`IsNumericalPolynomial`.

The source's proof is an induction on `n`. For `n = 0` projective space is `Spec k`, the twists
are trivial and the function is constant. For `n > 0` a hyperplane `i : H ⟶ ℙⁿ_k` gives short
exact sequences `0 ⟶ ℱ(d-1) ⟶ ℱ(d) ⟶ i_*𝒢(d) ⟶ 0`, and additivity of the Euler characteristic
turns the first difference of `d ↦ χ(ℙⁿ_k, ℱ(d))` into `d ↦ χ(H, 𝒢(d))`, which the induction
hypothesis handles because `H ≅ ℙⁿ⁻¹_k`; [Stacks, Tag 00JZ] then returns the function itself.

## The twists on `ℙ⁰` are trivial

On `ℙ⁰_k = Spec k` the source says "`ℱ(d) = ℱ`", and that identification is proved here, for an
arbitrary base ring and in every integer degree, as `AlgebraicGeometry.projectiveTwistZeroIso`.
`AlgebraicGeometry.projectiveTwist` is the tensor product with the inverse image of the twisting
sheaf of integral projective space, so the work is to trivialise that twisting sheaf on
`Proj ℤ[T₀]`; the route is the following chain, whose pieces are the other declarations of this
file.

* `AlgebraicGeometry.isIso_unitHomEquiv_symm_of_nonvanishingOpen_eq_top`: a global section of an
  invertible module that vanishes **nowhere** trivialises it on all of the space. This is the
  trivialization clause of [Stacks, Tag 01CY] with the nonvanishing locus taken to be everything,
  so that the conclusion is an isomorphism of modules on the space itself rather than on the
  localized site over the locus.
* `AlgebraicGeometry.unitModuleIsoTwistingSheafOneOneVariable`: on `Proj A[T₀]` — a polynomial
  ring in a **single** variable — the section `T₀/1` of `𝒪(1)` vanishes nowhere, since its
  nonvanishing locus contains `D₊(T₀)` and the irrelevant ideal of `A[T₀]` is generated by `T₀`,
  so `D₊(T₀)` is everything. Hence `𝒪 ≅ 𝒪(1)`.
* `AlgebraicGeometry.twistingSheafIsoUnitModuleOneVariable`: therefore `𝒪(d) ≅ 𝒪` on `Proj A[T₀]`
  for every `d ∈ ℤ`, because `𝒪(1)^{⊗ d} ≅ 𝒪(d)` ([Stacks, Tag 01CU], a polynomial ring being
  generated in degree one) and every integer tensor power of a module isomorphic to `𝒪` is
  isomorphic to `𝒪`.
* `AlgebraicGeometry.projectiveTwistingSheafZeroIsoUnit`: pulling that back along the projection
  `ℙ⁰_S ⟶ ℙ⁰_ℤ` gives `𝒪(d) ≅ 𝒪` on `ℙ⁰_S` for an arbitrary base scheme `S`, invertible modules
  and the structure sheaf both being stable under inverse image.
* Tensoring with it and cancelling the structure sheaf is `projectiveTwistZeroIso`.

## What `hstep` is

It is the displayed equation of the source's inductive step, together with the identification
`H ≅ ℙⁿ⁻¹_k` under which the right-hand side becomes a Hilbert polynomial on `ℙⁿ⁻¹_k`. Its own
inputs are the short exact sequence of [Stacks, Tag 08A0], the twisted sequence and its
cohomology of [Stacks, Tag 0EGK], the identification of the hyperplane with `ℙⁿ⁻¹_k` of
[Stacks, Tag 089Z], and additivity of the Euler characteristic, [Stacks, Tag 08AA]. The last
two of those four are reduced to the sequence itself by
`AlgebraicGeometry.hilbertPolynomial_sub_eq_eulerCharacteristic_of_shortExact'`, so what `hstep`
still asks for beyond a short exact sequence is the geometry of the hyperplane.

**The base field is fixed throughout**, so [Stacks, Tag 08AB] — the source's reduction to an
infinite base field, used only to produce the hyperplane — is not needed here: `hstep` is asked
for the given field directly. It *is* needed to discharge `hstep`, since the hyperplane exists
only over an infinite field; that is done downstream.

**`hstep` is a theorem**, in
`StacksFrontier/AlgebraicGeometry/Variety/EulerChar/HilbertPolynomialPolynomial.lean`:
`AlgebraicGeometry.exists_coherent_hilbertPolynomial_sub_eq` is `hstep` over an infinite field,
from the twisted hyperplane restriction sequences of
`AlgebraicGeometry.exists_restrictionSequences`. So nothing below is open; what `hstep` does is
keep the induction separate from the geometry that feeds it.

## Implementation notes

**[Stacks, Tag 08AC] is registered on**
`AlgebraicGeometry.exists_polynomial_eval_eq_hilbertPolynomial`, in
`StacksFrontier/AlgebraicGeometry/Variety/EulerChar/HilbertPolynomialFiniteDetermination.lean`: a
`P ∈ ℚ[X]` with `χ(ℙⁿ_k, ℱ(d)) = P(d)` for every `d ∈ ℤ`, over an arbitrary field and with no
hypothesis. `AlgebraicGeometry.isNumericalPolynomial_hilbertPolynomial` carries no tag: it is the
source's induction with `hstep` as an argument, and supplies the passage from the Hilbert
polynomial to the Euler characteristic, the base case in full, the induction on `n`, and the
application of [Stacks, Tag 00JZ] through `main_00JZ`.

**Coherence of the twists** is `AlgebraicGeometry.isCoherent_projectiveTwist`, made available to
instance search locally rather than globally so that no instance is added to the library.

**The grading of a polynomial ring** is supplied as a local instance in the section proving the
triviality of the twists on `ℙ⁰`, since the twisting sheaves of `Proj` are indexed by it.

## References

* [Stacks Project, Tag 08AC](https://stacks.math.columbia.edu/tag/08AC)
* [Stacks Project, Tag 08AD](https://stacks.math.columbia.edu/tag/08AD)
* [Stacks Project, Tag 00JX](https://stacks.math.columbia.edu/tag/00JX)
* [Stacks Project, Tag 00JZ](https://stacks.math.columbia.edu/tag/00JZ)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 08AA](https://stacks.math.columbia.edu/tag/08AA)
* [Stacks Project, Tag 08A0](https://stacks.math.columbia.edu/tag/08A0)
* [Stacks Project, Tag 089Z](https://stacks.math.columbia.edu/tag/089Z)
* [Stacks Project, Tag 0EGK](https://stacks.math.columbia.edu/tag/0EGK)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-! ### The twists on `ℙ⁰` are trivial -/

section TwistsOnProjectiveZero

attribute [local instance] MvPolynomial.gradedAlgebra

/-- **A global section vanishing nowhere trivialises an invertible module.** If the nonvanishing
locus of a global section `s` of an invertible module `L` on a ringed space with local stalks is
the whole space, then multiplication by `s` is an isomorphism `𝒪_X ⟶ L`.

This is the trivialization clause of [Stacks, Tag 01CY],
`DCAG.SheafOfModules.isIso_over_nonvanishingOpen`, read at a nonvanishing locus equal to `⊤`:
every open is then contained in it, so every component of the morphism is bijective by
`DCAG.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen`, and a morphism of sheaves of
modules with all components isomorphisms is an isomorphism. The point of the restriction to `⊤`
is that the conclusion is about `L` itself rather than about its restriction to the localized
site over the locus. -/
@[ega "0 5.5.2" "special case"]
public theorem isIso_unitHomEquiv_symm_of_nonvanishingOpen_eq_top
    {X : RingedSpace.{u, u}}
    [∀ x : X.carrier,
      IsLocalRing (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X x)]
    (L : SheafOfModules.{u}
      (structureSheafRing X))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X).property L]
    (s : L.sections) (h : DCAG.SheafOfModules.nonvanishingOpen L s = ⊤) :
    IsIso (L.unitHomEquiv.symm s) := by
  refine DCAG.SheafOfModules.isIso_of_isIso_val_app _ fun A => ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  exact DCAG.SheafOfModules.bijective_smul_eval_of_le_nonvanishingOpen L s A.unop (h ▸ le_top)

/-- **`𝒪 ≅ 𝒪(1)` on `Proj A[T₀]`.** A polynomial ring in a single variable has its irrelevant
ideal generated by that variable, so the standard open `D₊(T₀)` is the whole of `Proj A[T₀]`
(`AlgebraicGeometry.ProjectiveSpace.oneVariable_basicOpen_X_zero_eq_top`). The section `T₀/1` of
`𝒪(1)` does not vanish on `D₊(T₀)`
(`DCAG.ProjTwistSection.basicOpen_le_nonvanishingOpen_homogeneousSection`), hence vanishes
nowhere, and `isIso_unitHomEquiv_symm_of_nonvanishingOpen_eq_top` turns multiplication by it into
an isomorphism.

Invertibility of `𝒪(1)` is [Stacks, Tag 01MW] for a ring generated in degree one over its
degree-zero part, which a polynomial ring is. -/
public def unitModuleIsoTwistingSheafOneOneVariable (A : Type u) [CommRing A] :
    DCAG.Ample.unitModule
        (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 1) A)) ≅
      ProjectiveSpectrum.Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Fin 1) A) 1 := by
  have hf : (MvPolynomial.X 0 : MvPolynomial (Fin 1) A) ∈
      MvPolynomial.homogeneousSubmodule (Fin 1) A 1 := MvPolynomial.isHomogeneous_X A 0
  haveI : DCAG.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (Fin 1) A)).toRingedSpace.presheaf
      (structureSheafRing (AlgebraicGeometry.Proj
        (MvPolynomial.homogeneousSubmodule (Fin 1) A)).toRingedSpace).property
      (DCAG.ProjTwistSection.twistingModule
        (MvPolynomial.homogeneousSubmodule (Fin 1) A) 1) :=
    DCAG.AlgebraicGeometry.ProjDegreeOne.isInvertible_twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Fin 1) A)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 1) A) 1
  have htop : DCAG.SheafOfModules.nonvanishingOpen
      (X := (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 1) A)).toRingedSpace)
      (DCAG.ProjTwistSection.twistingModule (MvPolynomial.homogeneousSubmodule (Fin 1) A) 1)
      (DCAG.ProjTwistSection.homogeneousSection
        (MvPolynomial.homogeneousSubmodule (Fin 1) A) (MvPolynomial.X 0) hf) = ⊤ := by
    refine top_le_iff.mp (le_trans (le_of_eq ?_)
      (DCAG.ProjTwistSection.basicOpen_le_nonvanishingOpen_homogeneousSection
        (MvPolynomial.homogeneousSubmodule (Fin 1) A) (MvPolynomial.X 0) hf))
    exact (AlgebraicGeometry.ProjectiveSpace.oneVariable_basicOpen_X_zero_eq_top A).symm
  exact @asIso _ _ _ _ _ (isIso_unitHomEquiv_symm_of_nonvanishingOpen_eq_top _ _ htop)

/-- **`𝒪(d) ≅ 𝒪` on `Proj A[T₀]` in every integer degree.** The degree-one case is
`unitModuleIsoTwistingSheafOneOneVariable`; the passage to an arbitrary degree is the
identification `𝒪(1)^{⊗ d} ≅ 𝒪(d)` of [Stacks, Tag 01CU] for a ring generated in degree one
(`DCAG.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf`) together with the
fact that every integer tensor power of a module isomorphic to the structure sheaf is isomorphic
to the structure sheaf (`DCAG.RelativeAmple.tensorPowModuleIsoUnitModule`). -/
public def twistingSheafIsoUnitModuleOneVariable (A : Type u) [CommRing A] (d : ℤ) :
    ProjectiveSpectrum.Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 1) A) d ≅
      DCAG.Ample.unitModule
        (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 1) A)) :=
  (DCAG.AlgebraicGeometry.ProjTwistPowers.tensorPowModuleIsoTwistingSheaf
      (MvPolynomial.homogeneousSubmodule (Fin 1) A)
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 1) A) d).symm ≪≫
    DCAG.RelativeAmple.tensorPowModuleIsoUnitModule
      (AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 1) A))
      (ProjectiveSpectrum.Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Fin 1) A) 1)
      (unitModuleIsoTwistingSheafOneOneVariable A).symm d

/-- **`𝒪(d) ≅ 𝒪` on `ℙ⁰_S` in every integer degree, over an arbitrary base scheme.** The twisting
sheaf of `ℙ⁰_S` is the inverse image along `ℙ⁰_S ⟶ ℙ⁰_ℤ` of the twisting sheaf of the integral
model, which is `Proj ℤ[T₀]`; that one is trivial by `twistingSheafIsoUnitModuleOneVariable`, and
the inverse image of the structure sheaf is the structure sheaf
(`DCAG.RelativeAmple.pullbackUnitModuleIso`). -/
public def projectiveTwistingSheafZeroIsoUnit (S : Scheme.{u}) (d : ℤ) :
    (Scheme.Modules.pullback (projectiveSpaceOver.toIntegralAtUniverse 0 S)).obj
        (ProjectiveSpectrum.Proj.twistingSheaf
          (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) (ULift.{u} ℤ)) d) ≅
      DCAG.Ample.unitModule (projectiveSpaceOver 0 S) :=
  (Scheme.Modules.pullback (projectiveSpaceOver.toIntegralAtUniverse 0 S)).mapIso
      (twistingSheafIsoUnitModuleOneVariable (ULift.{u} ℤ) d) ≪≫
    DCAG.RelativeAmple.pullbackUnitModuleIso
      (projectiveSpaceOver.toIntegralAtUniverse 0 S)

end TwistsOnProjectiveZero

end AlgebraicGeometry

end
