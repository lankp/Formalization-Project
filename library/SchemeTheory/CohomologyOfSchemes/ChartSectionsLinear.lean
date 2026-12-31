/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/ChartSectionsLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Preliminaries.MoreOnAlgebra.Derivation.Extension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import SchemeTheory.CohomologyOfSchemes.ChartSectionsComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjMapData.Basic
public import SchemeTheory.DeRhamCohomology.ProjEulerSequence.StructureMorphism
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative

/-!
# The action of the coefficients on the sections of the twists of the structure sheaf

An element of `R` gives a global section of the structure sheaf of `ℙⁿ_R`, which acts on the
sections of `𝒪(d)`.  Over `D₊(∏_{i ∈ s} Tᵢ)` this is the action of `R` on the free module on the
Laurent monomials.

## Main definitions

* `DCAG.ProjectiveSpace.Cohomology.coeffToGlobalSections`,
  `DCAG.ProjectiveSpace.Cohomology.coeffToChartSections`: the ring homomorphisms from `R` to the
  sections of the structure sheaf over `ℙⁿ_R` and over `D₊(∏_{i ∈ s} Tᵢ)`.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.chartSectionsAddEquivTwistChart_smul`: the statement on the
  actions.

## References

* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory TopologicalSpace
  Opposite

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveSpace.Cohomology

/-! ### The coefficients as sections of the structure sheaf -/

/-- The ring homomorphism from `R` to the global sections of the structure sheaf of `ℙⁿ_R`. -/
def coeffToGlobalSections (R : Type u) [CommRing R] (n : ℕ) :
    R →+* Γ(AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R), ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
    (DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff R n).appTop).hom

section Restriction

variable {R : Type u} [CommRing R] {n : ℕ} {f : MvPolynomial (Fin (n + 1)) R}

/-- The restriction to `D₊(f)` of the global section given by `r : R` is the image of `r` in the
part of degree zero of the localization at `f`. -/
theorem res_coeffToGlobalSections (r : R) :
    (ProjectiveSpectrum.Proj.structureSheaf _).obj.map
        (homOfLE (le_top : ProjectiveSpectrum.basicOpen _ f ≤ ⊤)).op
        (coeffToGlobalSections R n r)
      = ProjectiveSpectrum.Proj.awayToSection _ f
          (algebraMap R (HomogeneousLocalization.Away _ f) r) := by
  refine Subtype.ext (funext fun p => HomogeneousLocalization.val_injective _ ?_)
  refine Eq.trans
    (DCAG.AlgebraicGeometry.ProjEulerSequence.projToSpecCoeff_appTop_val R n r p.1) ?_
  refine Eq.trans ?_ (ProjectiveSpectrum.Proj.awayToSection_apply
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) f
    (algebraMap R (HomogeneousLocalization.Away _ f) r) p).symm
  rw [HomogeneousLocalization.val_algebraMap,
    IsScalarTower.algebraMap_apply R (MvPolynomial (Fin (n + 1)) R) (Localization.Away f),
    MvPolynomial.algebraMap_eq]
  exact Eq.trans rfl (IsLocalization.map_eq (M := Submonoid.powers f)
    (S := Localization.Away f) (g := RingHom.id (MvPolynomial (Fin (n + 1)) R)) _
    (MvPolynomial.C r)).symm

end Restriction

variable (R : Type u) [CommRing R] (n : ℕ) (d : ℤ) (s : Finset (Fin (n + 1)))

/-- The restriction of `coeffToGlobalSections R n` to `D₊(∏_{i ∈ s} Tᵢ)`. -/
def coeffToChartSections :
    R →+* (ProjectiveSpectrum.Proj.structureSheaf
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).obj.obj
          (op (ProjectiveSpectrum.basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (chartDenom R n s))) :=
  ((ProjectiveSpectrum.Proj.structureSheaf
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).obj.map
      (homOfLE (le_top : ProjectiveSpectrum.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (chartDenom R n s) ≤ ⊤)).op).hom.comp
    (coeffToGlobalSections R n)

/-- The section over `D₊(∏_{i ∈ s} Tᵢ)` given by `r : R` is the image of `r` in the part of degree
zero of the localization. -/
theorem coeffToChartSections_apply (r : R) :
    coeffToChartSections R n s r
      = ProjectiveSpectrum.Proj.awayToSection _ (chartDenom R n s)
          (algebraMap R (HomogeneousLocalization.Away _ (chartDenom R n s)) r) :=
  res_coeffToGlobalSections r

/-! ### The two scalar actions on the sections over a chart -/

/-- The sections of `𝒪(d)` over `D₊(∏_{i ∈ s} Tᵢ)` are a module over those of the structure sheaf.
-/
instance chartSheafSectionsModule :
    Module ((ProjectiveSpectrum.Proj.structureSheaf
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)).obj.obj
          (op (ProjectiveSpectrum.basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (chartDenom R n s))))
      (chartSheafSections R n d s) :=
  AlgebraicGeometry.ProjectiveSpectrum.Proj.modulePresheafModule _ _ _

/-! ### `R`-linearity of the monomial model -/

/-- The image of `r : R` in the part of degree zero of the localization acts on the localization as
`r`. -/
theorem val_algebraMap_smul (r : R)
    (z : LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R)) :
    (algebraMap R (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (chartDenom R n s)) r).val • z
      = r • z := by
  rw [HomogeneousLocalization.val_algebraMap]
  exact IsScalarTower.algebraMap_smul _ r z

/-- The isomorphism from the sections of `𝒪(d)` to the part of degree `d` of the localization is
linear over the part of degree zero. -/
theorem coe_chartSectionsAddEquiv_smul (hs : s.Nonempty)
    (c : HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (chartDenom R n s))
    (x : chartSheafSections R n d s) :
    ((chartSectionsAddEquiv R n d s hs (c • x) : twistSections R n d s) :
        LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R))
      = c.val • ((chartSectionsAddEquiv R n d s hs x : twistSections R n d s) :
          LocalizedModule.Away (chartDenom R n s) (MvPolynomial (Fin (n + 1)) R)) :=
  congrArg Subtype.val
    (map_smul (AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheafStandardOpenEquiv
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
      (twistGrading (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) d)
      (chartDenom_mem_homogeneousSubmodule n s) (Finset.card_pos.2 hs)) c x)

/-- The isomorphism from the sections of `𝒪(d)` to the part of degree `d` of the localization is
`R`-linear. -/
theorem chartSectionsAddEquiv_algebraMap_smul (hs : s.Nonempty) (r : R)
    (x : chartSheafSections R n d s) :
    chartSectionsAddEquiv R n d s hs
        ((algebraMap R (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (chartDenom R n s)) r) • x)
      = r • chartSectionsAddEquiv R n d s hs x :=
  Subtype.ext ((coe_chartSectionsAddEquiv_smul R n d s hs
      (algebraMap R (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (chartDenom R n s)) r) x).trans
    (val_algebraMap_smul R n s r _))

/-- The isomorphism from the sections of `𝒪(d)` to the free module on the exponents is `R`-linear,
for the action of `R` through the part of degree zero of the localization. -/
theorem chartSectionsAddEquivTwistChart_algebraMap_smul (hs : s.Nonempty) (r : R)
    (x : chartSheafSections R n d s) :
    chartSectionsAddEquivTwistChart R n d s hs
        ((algebraMap R (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (chartDenom R n s)) r) • x)
      = r • chartSectionsAddEquivTwistChart R n d s hs x :=
  (congrArg (fun w : twistSections R n d s => (twistChartEquivTwistSections R n d s).symm w)
    (chartSectionsAddEquiv_algebraMap_smul R n d s hs r x)).trans (map_smul _ r _)

/-- The isomorphism from the sections of `𝒪(d)` to the free module on the exponents is `R`-linear,
for the action of `R` through the sections of the structure sheaf. -/
theorem chartSectionsAddEquivTwistChart_smul (R : Type u) [CommRing R] (n : ℕ) (d : ℤ)
    (s : Finset (Fin (n + 1))) (hs : s.Nonempty) (r : R) (x : chartSheafSections R n d s) :
    chartSectionsAddEquivTwistChart R n d s hs (coeffToChartSections R n s r • x)
      = r • chartSectionsAddEquivTwistChart R n d s hs x :=
  (congrArg (fun g => chartSectionsAddEquivTwistChart R n d s hs (g • x))
      (coeffToChartSections_apply R n s r)).trans
    (chartSectionsAddEquivTwistChart_algebraMap_smul R n d s hs r x)

end DCAG.ProjectiveSpace.Cohomology

end
