/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjDegreeOneRepresents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartCocycleMatch
public import SchemeTheory.ConstructionsOfSchemes.MorphismsIntoProj
public import SchemeTheory.ConstructionsOfSchemes.ProjF1DegreeOneChart.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.Blowup.Basic
public import SchemeTheory.Divisors.TwistDegreeOne

/-!
# `Proj` of a graded ring generated in degree one

Let `A = ⨁ 𝒜 n` be a graded ring generated over `𝒜 0` by `𝒜 1`.  Then `Proj A` is the open
`U_1 = ⋃_{f ∈ 𝒜 1} D₊(f)`, so morphisms into `Proj A` are morphisms into `U_1`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjDegreeOneRepresents.factorThroughDegreeOpenOne`: a morphism into
  `Proj A` as a morphism into `U_1`.

## Main results

* `DCAG.AlgebraicGeometry.ProjDegreeOneRepresents.degreeOpen_one_eq_top`: `U_1 = Proj A`.

## References

* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.Proj (degreeOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.NonvanishingOpen (nonvanishingOpen)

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

/-- If `A` is generated over `𝒜 0` by `𝒜 1`, then `U_1 = ⋃_{f ∈ 𝒜 1} D₊(f)` is all of `Proj A`. -/
@[stacks 01NA "X = U₁"]
theorem degreeOpen_one_eq_top (hgen : Algebra.adjoin (𝒜 0) ((𝒜 1 : Set A)) = ⊤) :
    degreeOpen 𝒜 1 = ⊤ :=
  DCAG.AlgebraicGeometry.ProjDegreeOne.iSup_basicOpen_degreeOne_eq_top 𝒜 hgen

variable {Y : Scheme.{u}}

/-- A morphism into `Proj A` as a morphism into `U_1`, if `U_1 = Proj A`. -/
def factorThroughDegreeOpenOne (htop : degreeOpen 𝒜 1 = ⊤) (φ : Y ⟶ Proj 𝒜) :
    Y ⟶ (degreeOpen 𝒜 1).toScheme :=
  ProjF1DegreeOneChart.opensHomEquiv (degreeOpen 𝒜 1) ⟨φ, by rw [htop]; simp⟩

/-- The morphism `factorThroughDegreeOpenOne 𝒜 htop φ`, followed by the inclusion of `U_1`, is `φ`.
-/
theorem toProj_factorThroughDegreeOpenOne (htop : degreeOpen 𝒜 1 = ⊤) (φ : Y ⟶ Proj 𝒜) :
    toProj 𝒜 (factorThroughDegreeOpenOne 𝒜 htop φ) = φ :=
  congrArg Subtype.val
    ((ProjF1DegreeOneChart.opensHomEquiv (X := Y) (degreeOpen 𝒜 1)).symm_apply_apply
      ⟨φ, by rw [htop]; simp⟩)

end DCAG.AlgebraicGeometry.ProjDegreeOneRepresents
