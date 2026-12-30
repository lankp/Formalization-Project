/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleFiniteAffineNonvanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# Affine nonvanishing loci containing a finite set

Let `X` be a scheme and `L` an ample invertible `𝒪_X`-module. Let `E ⊆ X` be a finite set of
points contained in an open `W`. Then there are an `n ≥ 1` and a global section `s` of `L ^⊗ n`
such that the nonvanishing locus `X_s` is affine and `E ⊆ X_s ⊆ W`.

## Main results

* `DCAG.AmpleFiniteAffineNonvanishing.exists_tensorPow_powNonvanishingOpen_eq`: a homogeneous
  element of degree `d` of the section ring of `L` is a global section of the `d`-th integer tensor
  power of `L` with the same nonvanishing open.
* `DCAG.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite`: the
  statement above, over `Γ(L ^⊗ n, ⊤)` and the scheme-level nonvanishing open.

## Implementation notes

Ampleness is `DCAG.Ample.IsAmple`, stated over the integer tensor powers
`DCAG.Ample.tensorPowModule`. The graded section ring is stated over
`CategoryTheory.MonoidalCategory.tensorPow`; in nonnegative degree the two modules are equal by
`DCAG.SectionRingGeometric.natTensorPow_eq_tensorPow`, and a nonvanishing locus is unchanged by
transporting its section along an isomorphism of modules by `DCAG.Ample.nonvanishingLocus_congr`.

`CategoryTheory.MonoidalCategory.tensorPow` is stated for an abstract monoidal category and
`AlgebraicGeometry.Scheme.Modules` is a `def`, so the `eqToIso` transporting the equality of
modules has its category pinned as `eqToIso (C := X.Modules)` and is bound with `let`; otherwise it
lands in the `SheafOfModules` category, where the `app` field used by
`DCAG.Ample.nonvanishingLocus_congr` does not resolve.

The nonvanishing open appears in two forms: `DCAG.AmpleTheory.powNonvanishingOpen`, the
scheme-level open over `Γ(·, ⊤)`, and `DCAG.NonvanishingTrivialize.nonvanishingOpen`, the
ringed-space open over `sections`. They are identified by
`DCAG.NonvanishingSpelling.sectionsEquiv` and
`DCAG.NonvanishingSpelling.nonvanishingOpen_symm_eq`.

## References

* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 00JS](https://stacks.math.columbia.edu/tag/00JS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.Ample DCAG.NonvanishingSpelling

universe u

namespace DCAG.AmpleFiniteAffineNonvanishing

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-- A homogeneous element of degree `d` of the section ring of `L` is a global section of the
`d`-th integer tensor power of `L` with the same nonvanishing open. -/
theorem exists_tensorPow_powNonvanishingOpen_eq {d : ℕ}
    (a : DCAG.GradedSections.powSections L d) :
    ∃ s : Γ(tensorPowModule X L (d : ℤ), ⊤),
      DCAG.AmpleTheory.powNonvanishingOpen X L d s =
        DCAG.AmpleFiniteAvoidance.nvOpen L a := by
  have heq : (MonoidalCategory.tensorPow L d : X.Modules) = tensorPowModule X L (d : ℤ) :=
    DCAG.SectionRingGeometric.natTensorPow_eq_tensorPow
      (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L d
  let e : (MonoidalCategory.tensorPow L d : X.Modules) ≅ tensorPowModule X L (d : ℤ) :=
    eqToIso (C := X.Modules) heq
  refine ⟨e.hom.app ⊤ (DCAG.SectionProduct.globalSection X _ a), Opens.ext ?_⟩
  rw [DCAG.AmpleTheory.coe_powNonvanishingOpen, DCAG.AmpleFiniteAvoidance.coe_nvOpen,
    DCAG.AmpleFiniteAvoidance.nvLocus]
  exact nonvanishingLocus_congr e _

/-- Let `L` be an ample invertible `𝒪_X`-module on a scheme `X`. A finite subset `E` of an open
`W` of `X` lies in an affine nonvanishing locus of a global section of a positive tensor power of
`L`, with that locus contained in `W`. -/
theorem exists_affine_nonvanishingOpen_containing_finite (hL : IsAmple X L) {E : Set X}
    (hE : E.Finite) (W : X.Opens) (hEW : E ⊆ (W : Set X)) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ s : Γ(tensorPowModule X L (n : ℤ), ⊤),
      IsAffineOpen (DCAG.AmpleTheory.powNonvanishingOpen X L n s) ∧
        E ⊆ (DCAG.AmpleTheory.powNonvanishingOpen X L n s : Set X) ∧
          (DCAG.AmpleTheory.powNonvanishingOpen X L n s : Set X) ⊆ (W : Set X) := by
  obtain ⟨d, a, hd, hEa, haW, haff⟩ :=
    DCAG.SectionExtension.exists_affine_nvOpen_containing_finite_le_of_isAmple L hL hE W hEW
  obtain ⟨s, hs⟩ := exists_tensorPow_powNonvanishingOpen_eq L a
  refine ⟨d, hd, s, ?_⟩
  rw [hs]
  exact ⟨haff, hEa, SetLike.coe_subset_coe.mpr haW⟩

end DCAG.AmpleFiniteAffineNonvanishing

end
