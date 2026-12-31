/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjAndSpecBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Morphism.Nested
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Chart
public import SchemeTheory.ConstructionsOfSchemes.ProjPolynomialSections.GradedIso
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Inverse images of standard opens of homogeneous spectra

## Main results

* `DCAG.AlgebraicGeometry.ProjAndSpec.mapHomOfTop_preimage_basicOpen`: the inverse image of `D₊(f)`
  under the morphism given by a graded homomorphism `φ` is `D₊(φ f)`.

## References

* [Stacks Project, Tag 0EKG](https://stacks.math.columbia.edu/tag/0EKG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry.ProjPolynomialSections DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.ProjAndSpec

universe u

/-! ### Standard opens and everywhere-defined homomorphisms -/

section Charts

variable {A B : Type u} {σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- Let the graded homomorphism `φ` define a morphism on all of `Proj ℬ`.  Then the inverse image of
`D₊(f)` is `D₊(φ f)`. See also [EGA II, 3.7.2]. -/
@[ega "II 2.8.1" "(2.8.1.1)"]
theorem mapHomOfTop_preimage_basicOpen (φ : 𝒜 →+*ᵍ ℬ) (hdom : mapDomain 𝒜 ℬ φ = ⊤) (f : A)
    (d : ℕ) (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    mapHomOfTop 𝒜 ℬ φ hdom ⁻¹ᵁ Proj.basicOpen 𝒜 f = Proj.basicOpen ℬ (φ f) := by
  rw [mapHomOfTop, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
    mapHom_preimage_basicOpen 𝒜 ℬ φ f d hf hd, ← Scheme.Hom.comp_preimage,
    ← Scheme.Hom.comp_preimage, Category.assoc, topIso_inv_isoOfEq_hom_ι 𝒜 ℬ φ hdom,
    Scheme.Hom.id_preimage]

end Charts

end DCAG.AlgebraicGeometry.ProjAndSpec
