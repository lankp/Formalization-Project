/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceSections/Preimage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.Glue
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Sum
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction

/-!
# The preimage of a standard open under the morphism given by sections

Let `L` be an invertible module on a scheme `X`, and let `s₀, …, sₙ` be global sections of `L` whose
nonvanishing loci cover `X`. For the morphism `φ : X ⟶ ℙⁿ` given by them the preimage of the
standard open `D₊(Tᵢ)` is the nonvanishing locus of `sᵢ`.

## Main definitions

* `DCAG.ProjectiveSpaceSections.standardOpen`: the open `D₊(Tᵢ)` of `ℙⁿ`.

## Main results

* `DCAG.ProjectiveSpaceSections.basicOpen_divBySection`: the function `sₖ / sᵢ` on `X_{sᵢ}` is
  invertible precisely on `X_{sₖ} ∩ X_{sᵢ}`.
* `DCAG.ProjectiveSpaceSections.morphismAtUniverse_preimage_basicOpen`: the preimage of `D₊(Tᵢ)` is
  `X_{sᵢ}`.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 0A27](https://stacks.math.columbia.edu/tag/0A27)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Limits
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.ProjectiveSpaceSections

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf (structureSheafRing X.toRingedSpace).property L]

section Chart

variable {n : ℕ} (s : Fin (n + 1) → L.sections) (i k : Fin (n + 1))

/-- The function `sₖ / sᵢ` on `X_{sᵢ}` is invertible precisely on `X_{sₖ} ⊓ X_{sᵢ}`. -/
theorem basicOpen_divBySection :
    X.basicOpen (SheafOfModules.divBySection (X := X.toRingedSpace) L (s i) le_rfl
        ((s k).eval (op (nonvanishingChart L (s i)))))
      = nonvanishingChart L (s k) ⊓ nonvanishingChart L (s i) := by
  have hsec : ∀ t : L.sections,
      SheafOfModules.sectionsOfTop (X := X.toRingedSpace) L (t.eval (op ⊤)) = t :=
    fun t ↦ SheafOfModules.Invertible.sectionsOfTop_eval_top_self (X := X.toRingedSpace) L t
  have h := Scheme.Modules.basicOpen_eq_inf_nonvanishingOpen_of_smul_eq L
    (nonvanishingChart L (s i)) ((s k).eval (op ⊤)) ((s i).eval (op ⊤))
    (by rw [hsec (s i)]; exact le_rfl)
    (SheafOfModules.divBySection (X := X.toRingedSpace) L (s i) le_rfl
      ((s k).eval (op (nonvanishingChart L (s i)))))
    (by
      rw [hsec (s i), hsec (s k)]
      exact SheafOfModules.smul_divBySection (X := X.toRingedSpace) L (s i) le_rfl _)
  rwa [hsec (s k)] at h

/-- The basic open of the function `sₖ / sᵢ` on the scheme `X_{sᵢ}` has the image `X_{sₖ} ⊓ X_{sᵢ}`
in `X`. -/
theorem ι_image_basicOpen_chartRatio :
    (nonvanishingChart L (s i)).ι ''ᵁ
        (nonvanishingChart L (s i)).toScheme.basicOpen (chartRatio L s i k)
      = nonvanishingChart L (s k) ⊓ nonvanishingChart L (s i) :=
  (Scheme.Opens.ι_image_basicOpen_topIso_inv (nonvanishingChart L (s i)) _).trans
    (basicOpen_divBySection L s i k)

end Chart

section Glue

/-- The standard open `D₊(Tᵢ)` of `ℙⁿ`. -/
noncomputable abbrev standardOpen (n : ℕ) (i : Fin (n + 1)) :
    (projectiveSpaceAtUniverse.{u} n).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))
    (MvPolynomial.X i)

variable {n : ℕ} (s : Fin (n + 1) → L.sections)
  (hs : (⨆ i, nonvanishingChart L (s i)) = ⊤)

/-- On the chart `X_{sⱼ}` the preimage of `D₊(Tᵢ)` is the nonvanishing locus of `sᵢ`. -/
private theorem chart_inf_preimage_eq (i j : Fin (n + 1)) :
    nonvanishingChart L (s j) ⊓ (morphismAtUniverse L s hs ⁻¹ᵁ standardOpen.{u} n i)
      = nonvanishingChart L (s j) ⊓ nonvanishingChart L (s i) := by
  rw [← AlgebraicGeometry.RelativeMayerVietoris.ι_image_preimage,
    ← Scheme.Hom.comp_preimage,
    nonvanishingChart_ι_morphismAtUniverse, standardOpen,
    chartMorphism_preimage_basicOpen, ι_image_basicOpen_chartRatio, inf_comm]

/-- The preimage of the standard open `D₊(Tᵢ)` under the morphism to projective space given by the
sections `s` is the nonvanishing locus of `sᵢ`. -/
theorem morphismAtUniverse_preimage_basicOpen (i : Fin (n + 1)) :
    morphismAtUniverse L s hs ⁻¹ᵁ standardOpen.{u} n i = nonvanishingChart L (s i) := by
  rw [← top_inf_eq (_ ⁻¹ᵁ _), ← top_inf_eq (nonvanishingChart L (s i)), ← hs, iSup_inf_eq,
    iSup_inf_eq]
  exact iSup_congr fun j ↦ chart_inf_preimage_eq L s hs i j

end Glue

end DCAG.ProjectiveSpaceSections

end
