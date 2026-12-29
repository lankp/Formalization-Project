/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjDegreeOneRepresents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartCocycleMatch
public import SchemeTheory.ConstructionsOfSchemes.ProjF1DegreeOneChart.Basic
public import SchemeTheory.Divisors.TwistDegreeOne
import Preliminaries.Tags.EgaSgaAttribute

/-!
# `Proj` of a graded ring generated in degree one

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring which is generated as an `𝒜 0`-algebra by `𝒜 1`, and
let `X = Proj A`. Stacks Tag 01NA classifies the morphisms of a scheme `Y` into `X` by the pairs
`(L, ψ)` with `L` an invertible `𝒪_Y`-module and `ψ : A ⟶ Γ_*(Y, L)` a graded ring map whose
degree-one part generates `L`: the source's proof is the one sentence *"we have `X = U_1` and
the lemma is a reformulation of Lemma 27.12.2"*.

This file supplies both halves of that sentence over the whole of `Proj A`.

* `X = U_1`: the standard opens of the degree-one elements cover `Proj A`, so the open
  `U_1 = ⋃_{f ∈ 𝒜 1} D₊(f)` of Equation 27.12.0.1 is all of `X`. Consequently the universal
  family lives on `X` itself: `𝒪_X(1)` is an invertible `𝒪_X`-module and the global sections
  attached to the degree-one elements generate it.
* the universal property: for a pair `(L, ψ)` as above there is one and only one pair
  `(φ, α)` consisting of a morphism `φ : Y ⟶ X` and an isomorphism `α : φ⁎𝒪_X(1) ≅ L ^⊗ 1`
  compatible with `ψ`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjDegreeOneRepresents.factorThroughDegreeOpenOne` — a morphism
  into `Proj A` read as a morphism into `U_1`, when `U_1` is everything.

## Main results

* `DCAG.AlgebraicGeometry.ProjDegreeOneRepresents.degreeOpen_one_eq_top` — **`X = U_1`**, the
  input the source's proof of Tag 01NA names;
  `DCAG.AlgebraicGeometry.ProjDegreeOneRepresents.degreeOpen_eq_top` — **`X = U_d`** in every
  positive degree; and
  `DCAG.AlgebraicGeometry.ProjDegreeOneRepresents.whereInvertible_eq_top` — **`X = W_d`**, so
  the `d`-divisible twists are invertible on all of `Proj A`.
* `DCAG.AlgebraicGeometry.ProjDegreeOneRepresents.isInvertibleModule_twistingSheafOne` and
  `iSup_nonvanishingOpen_degreeSection_eq_top` — **the universal family of Tag 01NA on `X`**:
  `𝒪_X(1)` is invertible on all of `Proj A`, and the global sections attached to the degree-one
  elements generate it, their nonvanishing opens covering `X`.

## Implementation notes

**The graded map `ψ` is taken in the degreewise spelling
`DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections`**, which at `d = 1` is a family
of additive maps `𝒜 n ⟶ Γ(Y, L ^⊗ n)`, one for each `n`, multiplicative across degrees. This is
the graded ring map `A = A^{(1)} ⟶ Γ_*(Y, L)` of the source written out componentwise, with the
unit axiom `ψ(1) = 1` not required; since `ψ` is a hypothesis of every statement below,
dropping that axiom strengthens them. It is also the spelling the existence half of
[Stacks, Tag 01N8] is stated in, so no bridge is introduced.

**Where the compatibility between `φ` and `ψ` lives.** The source states it as the commuting
square `α ∘ ψ^1_φ = ψ` of graded ring maps. The graded ring map `ψ^1_φ` into `Γ_*(Y, φ⁎𝒪_X(1))`
is *not* available: `DCAG.AlgebraicGeometry.MorphismsIntoProj.psiPullbackVeroneseHom` has
`Γ(Y, φ⁎𝒪_X(n))` as its degree-`n` target rather than `Γ(Y, (φ⁎𝒪_X(1)) ^⊗ n)`, and the graded
ring isomorphism identifying the two is the open problem recorded in the implementation notes of
`library/SchemeTheory/ConstructionsOfSchemes/Constructions/ProjDegreeOpenSections.lean` — a coherent
family of
module isomorphisms `𝒪_{U_d}(d) ^⊗ n ≅ 𝒪_{U_d}(nd)` exists
(`DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen.theta`) but its multiplicativity is
known only in bidegree `(n, 1)`. So `Classifies` states the square in the equivalent form the
source's own proof establishes and uses: clause `app_pullbackSectionOne` is the square in degree
one, and clause `appLE_awayToSection` is the square in all degrees after dividing by the
trivializing section — it says that the ring map `Γ(X, D₊(f)) ⟶ Γ(Y, Y_{ψ(f)})` induced by `φ`
is the dehomogenization `ψ_{(f)} : A_{(f)} ⟶ Γ(Y, Y_{ψ(f)})`, `a/f^n ↦ ψ(a)/ψ(f)^n`, which is
how the source defines `φ` in the first place.

**`α` lands in `L ^⊗ 1`, not in `L`.** The two differ by the left unitor, and the sections
`ψ(f)` are by construction sections of `L ^⊗ 1`; carrying the unitor through every statement
would add a transport that says nothing. This is the convention of the whole `Proj` chart
development, see
`library/SchemeTheory/ConstructionsOfSchemes/Constructions/ProjChartAlphaInstance.lean`.

**Where the degree-one generation hypothesis is used.** Only to put the universal family on `X`
and to turn a morphism into `X` into a morphism into `U_1`; the existence of the classifying
pair needs no hypothesis on `A`, because clause `preimage_basicOpen` forces `φ` to factor
through `U_1` whatever `A` is. That is exactly the division of labour in the source, where Tag
01NA adds `X = U_1` to Tag 01N9 and nothing else.

## References

* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Equation 01N5](https://stacks.math.columbia.edu/tag/01N5)
* [Stacks Project, Tag 01N6](https://stacks.math.columbia.edu/tag/01N6)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.Proj (degreeOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjChartAlphaInstance
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.NonvanishingOpen (nonvanishingOpen)
open DCAG.TensorPowers (natTensorPow)

universe u w

namespace DCAG.AlgebraicGeometry.ProjDegreeOneRepresents

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-! ### `X = U_1` -/

/-- **`X = U_1`.** When `A` is generated as an `𝒜 0`-algebra by its degree-one part, the open
`U_1 = ⋃_{f ∈ 𝒜 1} D₊(f)` of Equation 27.12.0.1 is all of `Proj A`. This is the one input the
source's proof of [Stacks, Tag 01NA] names, and it is
`DCAG.AlgebraicGeometry.ProjDegreeOne.iSup_basicOpen_degreeOne_eq_top` read through the
definition of `U_1`. -/
@[stacks 01NA "X = U₁"]
theorem degreeOpen_one_eq_top (hgen : Algebra.adjoin (𝒜 0) ((𝒜 1 : Set A)) = ⊤) :
    degreeOpen 𝒜 1 = ⊤ :=
  DCAG.AlgebraicGeometry.ProjDegreeOne.iSup_basicOpen_degreeOne_eq_top 𝒜 hgen

variable {Y : Scheme.{u}}

/-- **A morphism into `Proj A` read as a morphism into `U_1`**, available as soon as `U_1` is all
of `Proj A`. The factorization is through the open immersion `U_1 ⟶ Proj A`. -/
def factorThroughDegreeOpenOne (htop : degreeOpen 𝒜 1 = ⊤) (φ : Y ⟶ Proj 𝒜) :
    Y ⟶ (degreeOpen 𝒜 1).toScheme :=
  ProjF1DegreeOneChart.opensHomEquiv (degreeOpen 𝒜 1) ⟨φ, by rw [htop]; simp⟩

/-- The factorization of `factorThroughDegreeOpenOne` really is one. -/
theorem toProj_factorThroughDegreeOpenOne (htop : degreeOpen 𝒜 1 = ⊤) (φ : Y ⟶ Proj 𝒜) :
    toProj 𝒜 (factorThroughDegreeOpenOne 𝒜 htop φ) = φ :=
  congrArg Subtype.val
    ((ProjF1DegreeOneChart.opensHomEquiv (X := Y) (degreeOpen 𝒜 1)).symm_apply_apply
      ⟨φ, by rw [htop]; simp⟩)

end DCAG.AlgebraicGeometry.ProjDegreeOneRepresents

end
