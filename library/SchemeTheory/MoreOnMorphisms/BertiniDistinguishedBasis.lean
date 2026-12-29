/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniDistinguishedBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Basis
public import SchemeTheory.DeRhamCohomology.DeRham.LineBundle.TrivializingAffineCover
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Morphisms.Fibres.BertiniFamilyDivisors
public import SchemeTheory.MoreOnMorphisms.BertiniPullbackTrivialization
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.Topology.Irreducible
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.CodimensionOpen
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.LocalDimension

/-!
# A basis of the linear system beginning with the three distinguished vectors

Under the hypotheses of [Stacks, Tag 0G4F], the linear system `V` has a basis indexed by
`Fin (m + 3)` whose members at `0, 1, 2` are the three distinguished vectors `v₁, v₂, v₃` of
hypothesis (3).

## Main results

* `Module.Basis.exists_sumExtend`: the extension of a linearly independent family to a basis agrees
  with the family on the left summand of the index.

## References

* [Stacks Project, Tag 0G4F](https://stacks.math.columbia.edu/tag/0G4F)
-/

@[expose] public noncomputable section

universe u v w

/-- A linearly independent family `v : ι → V` extends to a basis of `V` indexed by `ι ⊕ T`, for
some type `T`, whose value at `Sum.inl i` is `v i`. -/
theorem Module.Basis.exists_sumExtend {ι K : Type*} {V : Type w} [DivisionRing K]
    [AddCommGroup V] [Module K V] {v : ι → V} (hv : LinearIndependent K v) :
    ∃ (T : Type w) (W : Module.Basis (ι ⊕ T) K V), ∀ i, W (Sum.inl i) = v i := by
  classical
  refine ⟨↥((hv.linearIndepOn_id.extend (Set.subset_univ _)) \ Set.range v : Set V),
    (Module.Basis.extend hv.linearIndepOn_id).reindex
      (((Equiv.ofInjective v hv.injective).sumCongr (Equiv.refl _)).trans
        (Equiv.Set.sumDiffSubset (Module.Basis.subset_extend hv.linearIndepOn_id))).symm,
    fun i ↦ ?_⟩
  simp [Module.Basis.coe_reindex, Equiv.Set.sumDiffSubset_apply_inl, Set.inclusion]

end
