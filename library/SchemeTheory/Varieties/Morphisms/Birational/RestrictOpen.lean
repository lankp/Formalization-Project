/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Birational/RestrictOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Polynomial.Subring
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.SurjectiveOnStalks
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Topology.Irreducible
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.Stability
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.UniversalProperty
public import SchemeTheory.MorphismsOfSchemes.Normalization.GenericPointResidueSpectrum
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Varieties.Curve.Normalization
public import SchemeTheory.Varieties.Defs.Basic

/-!
# Generic points and open embeddings

Under an open embedding, a point is a generic point of an irreducible component if and only if its
image is one.

## Main results

* `Topology.IsOpenEmbedding.mem_genericPoints_iff`

## References

* [Stacks Project, Tag 01RO](https://stacks.math.columbia.edu/tag/01RO)
* [Stacks Project, Tag 0BXC](https://stacks.math.columbia.edu/tag/0BXC)
* [Stacks Project, Tag 0C1R](https://stacks.math.columbia.edu/tag/0C1R)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace Topology.IsOpenEmbedding

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open embedding carries a generic point of an irreducible component to a generic point of
an irreducible component. -/
theorem mem_genericPoints {i : X → Y} (hi : Topology.IsOpenEmbedding i) {x : X}
    (hx : x ∈ genericPoints X) : i x ∈ genericPoints Y := by
  obtain ⟨D, hD, hCD⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (closure ({i x} : Set Y)) isIrreducible_singleton.closure
  have hmem : i x ∈ D := hCD (subset_closure (Set.mem_singleton _))
  have hpre : i ⁻¹' D ∈ irreducibleComponents X :=
    preimage_mem_irreducibleComponents hD hi ⟨i x, hmem, ⟨x, rfl⟩⟩
  have hCpre : closure ({x} : Set X) ⊆ i ⁻¹' D := by
    simpa [hi.closure_eq_preimage_closure_image, Set.image_singleton] using
      (Set.preimage_mono hCD (f := i))
  have hEq : closure ({x} : Set X) = i ⁻¹' D :=
    Set.Subset.antisymm hCpre (hx.2 hpre.1 hCpre)
  have hclosure : closure (i '' (i ⁻¹' D)) = D :=
    closure_image_preimage_of_isPreirreducible i hi.isOpenMap D ⟨x, hmem⟩ hD.1.2
      (isClosed_of_mem_irreducibleComponents D hD)
  have hC : closure ({i x} : Set Y) = D := by
    simpa [← hEq, closure_image_closure hi.continuous] using hclosure
  change closure ({i x} : Set Y) ∈ irreducibleComponents Y
  simpa only [hC] using hD

/-- A point whose image under an open embedding is a generic point of an irreducible component
is itself one. -/
theorem mem_genericPoints_of_image {i : X → Y} (hi : Topology.IsOpenEmbedding i) {x : X}
    (hx : i x ∈ genericPoints Y) : x ∈ genericPoints X := by
  have hpre : i ⁻¹' closure {i x} ∈ irreducibleComponents X :=
    preimage_mem_irreducibleComponents hx hi
      ⟨i x, subset_closure (Set.mem_singleton _), ⟨x, rfl⟩⟩
  change closure ({x} : Set X) ∈ irreducibleComponents X
  rw [hi.closure_eq_preimage_closure_image]
  simpa using hpre

/-- An open embedding both preserves and reflects membership in the set of generic points of
irreducible components. -/
theorem mem_genericPoints_iff {i : X → Y} (hi : Topology.IsOpenEmbedding i) {x : X} :
    i x ∈ genericPoints Y ↔ x ∈ genericPoints X :=
  ⟨hi.mem_genericPoints_of_image, hi.mem_genericPoints⟩

end Topology.IsOpenEmbedding

add_to_stacks 0C1R "finite_normalization" AlgebraicGeometry.Scheme.isFinite_normalization
