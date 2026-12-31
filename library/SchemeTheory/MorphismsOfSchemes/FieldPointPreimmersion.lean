/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FieldPointPreimmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Henselian
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Cardinality
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic

/-!
# Monomorphisms from the spectrum of a field

A monomorphism from the spectrum of a field to a scheme is, up to isomorphism, the inclusion of the
residue field of a point; in particular it is a preimmersion. A monomorphism of schemes need not be
a preimmersion: the morphism `Spec ℚ(x) ⊔ Spec ℚ ⟶ Spec ℚ[x]` given by the generic point and the
origin is a quasi-compact monomorphism and not an embedding.

## Main results

* `AlgebraicGeometry.isPreimmersion_of_mono_of_field`: a monomorphism from the spectrum of a field
  is a preimmersion.

## References

* [Stacks Project, Tag 01L3](https://stacks.math.columbia.edu/tag/01L3)
-/

@[expose] public section

open CategoryTheory TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### Epimorphic field extensions -/

/-! ### Monomorphisms out of the spectrum of a field -/

/-- A ring map whose spectrum is a monomorphism of schemes is an epimorphism of rings. -/
theorem epi_of_mono_specMap {A C : CommRingCat.{u}} (g : A ⟶ C) (h : Mono (Spec.map g)) :
    Epi g := by
  have h' : Mono (Scheme.Spec.map g.op) := h
  have := Scheme.Spec.mono_of_mono_map h'
  exact unop_epi_of_mono g.op

/-- A monomorphism from the spectrum of a field is a preimmersion. -/
theorem isPreimmersion_of_mono_of_field (K : Type u) [Field K] {X : Scheme.{u}}
    (f : Spec (CommRingCat.of K) ⟶ X) [Mono f] : IsPreimmersion f := by
  have hfac := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X f
  set φ := Scheme.descResidueField (Scheme.stalkClosedPointTo f) with hφ
  have hmono : Mono (Spec.map φ) := by
    have h2 : Mono (Spec.map φ ≫ X.fromSpecResidueField (f (IsLocalRing.closedPoint K))) := by
      rw [hfac]; infer_instance
    exact mono_of_mono (Spec.map φ) (X.fromSpecResidueField (f (IsLocalRing.closedPoint K)))
  have hepi : Epi φ := epi_of_mono_specMap φ hmono
  have hbij : Function.Bijective φ.hom := by
    algebraize [φ.hom]
    have hae : Algebra.IsEpi (X.residueField (f (IsLocalRing.closedPoint K))) K :=
      CommRingCat.epi_iff_epi.mp hepi
    exact ⟨φ.hom.injective, Algebra.IsEpi.surjective_algebraMap_of_field⟩
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr hbij
  rw [← hfac]
  infer_instance

end AlgebraicGeometry

end
