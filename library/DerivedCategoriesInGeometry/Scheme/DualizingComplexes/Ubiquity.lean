/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/Ubiquity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinRingDualizing
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars

/-!
# Fields have a dualizing complex

## Main results

* `Dualizing.exists_isDualizingComplex`: every field has a dualizing complex.

## References

* [Stacks Project, Tag 0BFR](https://stacks.math.columbia.edu/tag/0BFR)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- **Stacks Project, Tag 0BFR (fields).**  Every field has a dualizing complex. -/
@[stacks 0BFR "fields"]
theorem exists_isDualizingComplex (k : Type u) [Field k] :
    ∃ K : DerivedCategory (ModuleCat.{u} k), IsDualizingComplex K :=
  ⟨(DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k),
    IsRegularLocalRing.isGorensteinLocalRing k⟩

/-- **Over a regular ring of Krull dimension `d` the regular module has injective dimension at
most `d`.** The global dimension of such a ring is `d` ([Stacks, Tag 00OE]), so every cyclic
module has projective dimension at most `d` and therefore `Ext^{d + 1}(A/I, A) = 0` for every
ideal `I`; Baer's criterion in the form `ModuleCat.hasInjectiveDimensionLE_of_quotients` turns
that vanishing into the bound on the injective dimension of `A`. -/
theorem hasInjectiveDimensionLE_of_isRegularRing (A : Type u) [CommRing A] [IsRegularRing A]
    (d : ℕ) (hdim : ringKrullDim A = (d : WithBot ℕ∞)) :
    HasInjectiveDimensionLE (ModuleCat.of A A : ModuleCat.{u} A) d := by
  have hinput : IsRegularRing A ∧ ringKrullDim A = (d : WithBot ℕ∞) := ⟨‹IsRegularRing A›, hdim⟩
  have hgl : (⨆ M : ModuleCat.{u} A, projectiveDimension M) = (d : WithBot ℕ∞) :=
    ((isRegularRing_tfae (R := A) d).out 1 2).mpr hinput
  refine ModuleCat.hasInjectiveDimensionLE_of_quotients (ModuleCat.of A A) d fun I => ?_
  let M : ModuleCat.{u} A := ModuleCat.of A (Shrink.{u, u} (A ⧸ I))
  have hpdlt : projectiveDimension M < ((d + 1 : ℕ) : WithBot ℕ∞) := by
    change projectiveDimension M < (d : WithBot ℕ∞) + 1
    exact (ENat.WithBot.lt_add_one_iff (n := projectiveDimension M) (m := d)).2
      ((le_iSup (fun N : ModuleCat.{u} A => projectiveDimension N) M).trans hgl.le)
  have : HasProjectiveDimensionLT M (d + 1) := projectiveDimension_lt_iff.mp hpdlt
  exact HasProjectiveDimensionLT.subsingleton M (d + 1) (d + 1) le_rfl (ModuleCat.of A A)

end Dualizing

end
