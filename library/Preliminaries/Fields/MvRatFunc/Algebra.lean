/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/FieldTheory/MvRatFunc/Algebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; the docstrings.
-/
module

public import Mathlib.RingTheory.NormalClosure
public import Preliminaries.Fields.MvRatFunc.Basic

/-!
# Rational functions over an extension of domains

## Main definitions

* `MvRatFunc.algebra`: for an injective algebra `S` over `R`, rational functions over `S` form an
  algebra over those over `R`.

## Main results

* `MvRatFunc.rank`: for algebraic `S` over `R`, the rank is that of `S` over `R`.

## References

* [Stacks Project, Tag 0G1M](https://stacks.math.columbia.edu/tag/0G1M)
-/

@[expose] public section

namespace MvRatFunc

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Let `S` be a domain and an algebra over `R` with `R → S` injective. Then `MvRatFunc σ S` is an
algebra over `MvRatFunc σ R`. It is reducible, so that it can be a local instance. -/
noncomputable abbrev algebra (R S σ : Type*)
    [CommRing R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] :
    Algebra (MvRatFunc σ R) (MvRatFunc σ S) :=
  have : IsDomain R := .of_faithfulSMul R S
  Ring.instAlgebraFractionRing _ _

attribute [local instance] MvRatFunc.algebra

/-- The two maps from `MvPolynomial σ R` to `MvRatFunc σ S`, over `MvRatFunc σ R` and over
`MvPolynomial σ S`, agree. -/
@[simp] theorem algebraMap_algebraMap_mvPolynomial (R S σ : Type*) [CommRing R] [CommRing S]
    [IsDomain S] [Algebra R S] [FaithfulSMul R S] (p : MvPolynomial σ R) :
    algebraMap (MvRatFunc σ R) (MvRatFunc σ S) (algebraMap (MvPolynomial σ R) (MvRatFunc σ R) p) =
    algebraMap (MvPolynomial σ S) (MvRatFunc σ S)
      (algebraMap (MvPolynomial σ R) (MvPolynomial σ S) p) := by
  simp_rw [← Algebra.algHom_apply R, ← AlgHom.comp_apply]
  congr
  ext
  simp only [AlgHom.coe_comp, IsScalarTower.coe_toAlgHom', Function.comp_apply,
    ← IsScalarTower.algebraMap_apply, MvPolynomial.algebraMap_def, MvPolynomial.map_X]
  simp [IsScalarTower.algebraMap_apply (MvPolynomial σ R) (MvPolynomial σ S) (MvRatFunc σ S)]

/-- The map from `MvRatFunc σ R` to `MvRatFunc σ S` sends each variable to itself. -/
theorem algebraMap_algebraMap_X (R S : Type*) {σ : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [FaithfulSMul R S] (i : σ) :
    algebraMap (MvRatFunc σ R) (MvRatFunc σ S) (algebraMap (MvPolynomial σ R) _ (.X i)) =
      algebraMap (MvPolynomial σ S) _ (.X i) := by
  rw [algebraMap_algebraMap_mvPolynomial, MvPolynomial.algebraMap_def, MvPolynomial.map_X]

/-- Let `S` be a domain that is algebraic over `R`, with `R → S` injective. The rank of
`MvRatFunc σ S` over `MvRatFunc σ R` is the rank of `S` over `R`. -/
@[simp, stacks 0G1M]
theorem rank (R S σ : Type*) [CommRing R] [CommRing S]
    [IsDomain S] [Algebra R S] [Algebra.IsAlgebraic R S] [FaithfulSMul R S] :
    Module.rank (MvRatFunc σ R) (MvRatFunc σ S) = Cardinal.lift (Module.rank R S) :=
  Algebra.IsAlgebraic.rank_fractionRing_mvPolynomial _

universe u

/-- Let `S` be a domain that is algebraic and free over `R`. Then `MvRatFunc σ S` is finite over
`MvRatFunc σ R` if and only if `S` is finite over `R`. -/
@[simp] theorem finite_iff (R S σ : Type*) [CommRing R] [CommRing S]
    [IsDomain S] [Algebra R S] [Algebra.IsAlgebraic R S] [Module.Free R S] :
    Module.Finite (MvRatFunc σ R) (MvRatFunc σ S) ↔ Module.Finite R S := by
  have : IsDomain R := .of_faithfulSMul R S
  simp [← Module.rank_lt_aleph0_iff]

end MvRatFunc
