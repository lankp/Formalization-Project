/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/QuotientExtConcentration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.DerivedCoextensionIsDualizing
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDualityRing.Ext
public import Preliminaries.DerivedCategories.DerivedHomologyLinear
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Preliminaries.MoreOnAlgebra.LocalizedEquiv
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Depth.Nakayama
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Free
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.GroupTheory.GroupAction.Ring
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Localization.Module
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Depth.ShortExact
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.Serre.Criterion
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.Topology.Dimension.Krull
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CanonicalModuleDepth
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Normalized
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayCriterion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunction
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizedExt
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransport
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.RingHom.Surjective
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# `Ext` out of a Cohen--Macaulay quotient into a dualizing module

Let `S` be a Noetherian ring with a dualizing module `ω`, and let `I ⊂ S` be an ideal such that
`C = S ⧸ I` is Cohen--Macaulay of constant codimension `c`: `dim S_P = dim C_P + c` at every prime
`P ⊇ I`. Then `Ext^j_S(C, ω) = 0` for `j ≠ c`, and `Ext^c_S(C, ω)` is a dualizing module over `C`.
This is the computation used for the charts of a blowup embedded in a polynomial ring, where
`S = A[x_1, …, x_N]`, `ω = ω_A ⊗_A S` and `c = N`.

## Implementation notes

The vanishing is checked after localizing at the primes of `S`. Localization commutes with `Ext`
out of a finite module (`Dualizing.localized_ext_nontrivial_iff`), a dualizing module localizes
to a dualizing module [Stacks, Tag 0A7G], and at a prime `P ⊇ I` the localization `(S ⧸ I)_P` is a
Cohen--Macaulay `S_P`-module whose support has dimension `dim (S ⧸ I)_P`; the Cohen--Macaulay
criterion of [Stacks, Tag 0B5A], read against the normalized shift of `ω_P`, locates the only
nonzero `Ext` in degree `dim S_P - dim (S ⧸ I)_P = c`. The `S ⧸ I`-module structure of the
conclusion is that of the cohomology of `RHom_S(S ⧸ I, ω)`, which is identified with
`Ext^c_S(S ⧸ I, ω)` by [Stacks, Tag 0A71]; once its cohomology is concentrated in degree `c`, that
dualizing complex is `H^c` placed in degree `c`.

The Cohen--Macaulay and dimension hypotheses are indexed by the primes `Q` of `S ⧸ I`, the
corresponding prime of `S` being `Q.comap (Ideal.Quotient.mk I)`; this is the same data as the
primes of `S` containing `I`.

## References

* [Stacks Project, Tag 0AX0](https://stacks.math.columbia.edu/tag/0AX0)
* [Stacks Project, Tag 0B5A](https://stacks.math.columbia.edu/tag/0B5A)
* [Stacks Project, Tag 0A7G](https://stacks.math.columbia.edu/tag/0A7G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- Being a dualizing complex depends on the object only through its isomorphism class. -/
theorem isDualizingComplex_iff_of_iso {B : Type u} [CommRing B] [IsNoetherianRing B]
    {K L : DerivedCategory (ModuleCat.{u} B)} (e : K ≅ L) :
    IsDualizingComplex K ↔ IsDualizingComplex L := by
  suffices h : ∀ {K L : DerivedCategory (ModuleCat.{u} B)}, (K ≅ L) →
      IsDualizingComplex K → IsDualizingComplex L from ⟨h e, h e.symm⟩
  intro K L e hK
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨a, b, I, hge, hle, hinj, ⟨eI⟩⟩ := hK.finiteInjectiveDimension
    exact ⟨a, b, I, hge, hle, hinj, ⟨e.symm ≪≫ eI⟩⟩
  · intro i
    have : Module.Finite B ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).obj K) :=
      hK.finiteCohomology i
    exact Module.Finite.equiv
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).mapIso e).toLinearEquiv
  · rintro I ⟨eI⟩ hinj hbound
    exact hK.homothetyQuasiIso I ⟨eI ≪≫ e.symm⟩ hinj hbound

end Dualizing

end
