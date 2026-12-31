/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorSectionProduct/Consumer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Basic
public import SchemeTheory.PropertiesOfSchemes.TensorSectionProduct.Basic

/-!
# The nonvanishing locus of an extended section

## Main results

* `DCAG.TensorSectionProduct.exists_tensorPow_tensorSection_nonvanishingLocus`: a section `t` of an
  invertible quasi-coherent module `F` over a nonvanishing open `X_s` gives a global section of some
  `F ⊗ L ^⊗ p` that vanishes on `X_s` exactly where `t` does.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open DCAG.Ample DCAG.AmpleTheory DCAG.ModuleStalk

universe u

namespace DCAG.TensorSectionProduct

section Extension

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

/-- Let `X` be quasi-compact and quasi-separated, let every point lie in the nonvanishing locus of a
section of a positive power of the invertible module `L`, let `s` be a section of `L ^⊗ n`, where
`n ≥ 1`, and let `t` be a section over `X_s` of the invertible quasi-coherent module `F`. Then there
are a multiple `p` of `n`, a section `σ` of `L ^⊗ p` with `X_σ = X_s` and a global section `τ` of
`F ⊗ L ^⊗ p` that vanishes at a point of `X_s` if and only if `t` does. -/
theorem exists_tensorPow_tensorSection_nonvanishingLocus [CompactSpace X]
    [QuasiSeparatedSpace X] (hpt : DCAG.SectionExtensionNoAmple.HasPointwiseNonvanishing L)
    (F : X.Modules) [F.IsQuasicoherent] [IsInvertibleModule X F] {n : ℕ} (hn : 1 ≤ n)
    (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) (t : Γ(F, powNonvanishingOpen X L n s)) :
    ∃ (p : ℕ) (σ : Γ(tensorPowModule X L (p : ℤ), ⊤))
      (τ : Γ((F ⊗ tensorPowModule X L (p : ℤ) : X.Modules), ⊤)), n ∣ p ∧
      powNonvanishingOpen X L n s = powNonvanishingOpen X L p σ ∧
      ∀ (y : X) (hy : y ∈ powNonvanishingOpen X L n s),
        (y ∈ nonvanishingLocus (F ⊗ tensorPowModule X L (p : ℤ) : X.Modules) τ ↔
          (F.presheaf.germ (powNonvanishingOpen X L n s) y hy).hom t ∉ maximalSmul F y) := by
  obtain ⟨p, σ, τ, hdvd, hσ, heq⟩ :=
    DCAG.SectionExtensionNoAmple.exists_tensorPow_tensorSection_of_hasPointwiseNonvanishing
      L hpt F hn s t
  have hinv : IsInvertibleModule X (tensorPowModule X L (p : ℤ)) :=
    isInvertibleModule_tensorPowModule X L (p : ℤ)
  refine ⟨p, σ, τ, hdvd, hσ, fun y hy ↦ ?_⟩
  have hσy : ((tensorPowModule X L (p : ℤ)).presheaf.germ
      (powNonvanishingOpen X L n s) y hy).hom
        (DCAG.SectionExtension.resTop (powNonvanishingOpen X L n s) σ) ∉
      maximalSmul (tensorPowModule X L (p : ℤ)) y := by
    rw [DCAG.SectionExtension.resTop,
      TopCat.Presheaf.Γgerm_res_apply (C := Ab.{u})
        (i := homOfLE (le_top : powNonvanishingOpen X L n s ≤ ⊤))
        (tensorPowModule X L (p : ℤ)).presheaf y hy σ]
    exact (hσ ▸ hy : y ∈ powNonvanishingOpen X L p σ)
  rw [mem_nonvanishingLocus_iff_of_resTop_eq τ t
    (DCAG.SectionExtension.resTop (powNonvanishingOpen X L n s) σ) heq hy]
  exact and_iff_left hσy

end Extension

end DCAG.TensorSectionProduct
