/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/LocalCriteria/TorAndNilpotentDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.SnakeLemma
public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.PUnit
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Smooth.Quotient
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
import all Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
import all Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
import all Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria

/-!
# The local criterion for flatness along a nilpotent ideal

## Main results

* `DCAG.Flatness.flat_quotient_map_of_isLocalization`: if `N ⧸ IN` is flat over `R ⧸ I`, then
  `N ⧸ (IA)N` is flat over `A ⧸ IA`, for a localization `A` of `R` and an `A`-module `N`.

## References

* [Stacks Project, Tag 051J](https://stacks.math.columbia.edu/tag/051J)
-/

section

universe u v w

@[expose] public section

end

open TensorProduct

open TensorProduct

end

@[expose] public section

open TensorProduct

namespace DCAG.Flatness

/-- Flatness of `N/IN` over `R/I` passes to `N/(IA)N` over `A/IA` for a localization `A` of `R`
and `N` an `A`-module.

`A/IA` is the localization of `R/I` at the image of `T` (`IsLocalization.of_surjective` applied
to the two quotient maps), so `Module.flat_iff_of_isLocalization` reduces the goal to flatness
over `R/I`, and there `Ideal.smul_restrictScalars` identifies `N/(IA)N` with `N/IN`. -/
public theorem flat_quotient_map_of_isLocalization {R : Type*} [CommRing R] (T : Submonoid R)
    (A : Type*) [CommRing A] [Algebra R A] [IsLocalization T A] (I : Ideal R) (N : Type*)
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (h : Module.Flat (R ⧸ I) (N ⧸ (I • (⊤ : Submodule R N)))) :
    Module.Flat (A ⧸ I.map (algebraMap R A))
      (N ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A N))) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) T)
      (A ⧸ I.map (algebraMap R A)) :=
    IsLocalization.of_surjective T A (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk (I.map (algebraMap R A))) Ideal.Quotient.mk_surjective rfl (by simp)
  let _ : Module (R ⧸ I) (N ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A N))) :=
    Module.compHom _ (algebraMap (R ⧸ I) (A ⧸ I.map (algebraMap R A)))
  have _ : IsScalarTower (R ⧸ I) (A ⧸ I.map (algebraMap R A))
      (N ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A N))) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have _ : IsScalarTower R (R ⧸ I) (N ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A N))) := by
    refine IsScalarTower.of_algebraMap_smul fun r x => ?_
    calc (algebraMap R (R ⧸ I)) r • x
        = algebraMap (R ⧸ I) (A ⧸ I.map (algebraMap R A)) (algebraMap R (R ⧸ I) r) • x := rfl
      _ = algebraMap A (A ⧸ I.map (algebraMap R A)) (algebraMap R A r) • x := by
          rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      _ = algebraMap R A r • x := IsScalarTower.algebraMap_smul _ _ _
      _ = r • x := IsScalarTower.algebraMap_smul _ _ _
  rw [Module.flat_iff_of_isLocalization (A ⧸ I.map (algebraMap R A))
    (Algebra.algebraMapSubmonoid (R ⧸ I) T)]
  have hEq : Submodule.restrictScalars R (I.map (algebraMap R A) • (⊤ : Submodule A N))
      = I • (⊤ : Submodule R N) := by
    rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  exact Module.Flat.of_linearEquiv
    (LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (hEq ▸ Submodule.Quotient.restrictScalarsEquiv R
        (I.map (algebraMap R A) • (⊤ : Submodule A N))).symm)

end DCAG.Flatness

end
