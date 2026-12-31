/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleFiniteAffineNonvanishing/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers

/-!
# Affine nonvanishing loci containing a finite set

## Main results

* `DCAG.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite`: for an
  ample invertible module `L`, a finite subset `E` of an open `W` lies in an affine nonvanishing
  locus `X_s ⊆ W` with `s ∈ Γ(X, L^⊗ n)` and `n ≥ 1`.

## Implementation notes

Ampleness uses the integer powers `DCAG.Ample.tensorPowModule`, the section ring the natural powers
`CategoryTheory.MonoidalCategory.tensorPow`; `exists_tensorPow_powNonvanishingOpen_eq` compares
them.

## References

* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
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

/-- An element of degree `d` of the section ring of `L` is a global section of the integer tensor
power `L^⊗ d` with the same nonvanishing locus. -/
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

/-- Let `L` be an ample invertible module on a scheme.  A finite subset of an open `W` lies in an
affine nonvanishing locus, contained in `W`, of a global section of a positive tensor power of
`L`. -/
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
