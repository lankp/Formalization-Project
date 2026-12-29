/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Birational/RestrictOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.Stability
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Topology.Irreducible
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Polynomial.Subring
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.SurjectiveOnStalks
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.UniversalProperty
public import SchemeTheory.MorphismsOfSchemes.NormalizationBirational.Basic
public import SchemeTheory.Varieties.Curve.Normalization
public import SchemeTheory.Varieties.Defs.Basic

/-!
# Birational morphisms restricted to an open of the target

Birationality of a morphism of schemes is a condition on the generic points of the irreducible
components of its source and target, and both the set of such generic points and the local ring
at one of them are unchanged by passing to an open neighbourhood. Consequently a birational
morphism stays birational after restriction over any open of its target, and in particular the
normalization morphism of a reduced scheme is birational over every open.

## Main results

* `Topology.IsOpenEmbedding.mem_genericPoints_iff`: an open embedding both preserves and
  reflects membership in the set of generic points of irreducible components.

Preservation of birationality under restriction over an open of the target is
`AlgebraicGeometry.IsBirational.morphismRestrict`.

## Implementation notes

The restriction of `f : X ⟶ Y` over an open `U : Y.Opens` is `f ∣_ U`, a morphism from the
open subscheme `f ⁻¹ᵁ U` of `X` to the open subscheme `U` of `Y`. Both ends are open
subschemes, so the generic-point statement is applied twice, once at each end.

Finiteness and surjectivity of the normalization morphism are
`AlgebraicGeometry.Scheme.isFinite_normalization` and
`AlgebraicGeometry.Scheme.surjective_normalization`; birationality holds without the Nagata or
dimension assumptions of [Stacks Project, Tag 0C1R] and over an arbitrary open.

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
public theorem mem_genericPoints {i : X → Y} (hi : Topology.IsOpenEmbedding i) {x : X}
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
public theorem mem_genericPoints_of_image {i : X → Y} (hi : Topology.IsOpenEmbedding i) {x : X}
    (hx : i x ∈ genericPoints Y) : x ∈ genericPoints X := by
  have hpre : i ⁻¹' closure {i x} ∈ irreducibleComponents X :=
    preimage_mem_irreducibleComponents hx hi
      ⟨i x, subset_closure (Set.mem_singleton _), ⟨x, rfl⟩⟩
  change closure ({x} : Set X) ∈ irreducibleComponents X
  rw [hi.closure_eq_preimage_closure_image]
  simpa using hpre

/-- An open embedding both preserves and reflects membership in the set of generic points of
irreducible components. -/
public theorem mem_genericPoints_iff {i : X → Y} (hi : Topology.IsOpenEmbedding i) {x : X} :
    i x ∈ genericPoints Y ↔ x ∈ genericPoints X :=
  ⟨hi.mem_genericPoints_of_image, hi.mem_genericPoints⟩

end Topology.IsOpenEmbedding

add_to_stacks 0C1R "finite_normalization" AlgebraicGeometry.Scheme.isFinite_normalization
