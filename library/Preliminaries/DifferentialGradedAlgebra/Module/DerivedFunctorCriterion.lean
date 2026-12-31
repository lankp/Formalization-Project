/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedFunctorCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.DerivedCategories.OrthogonalResolutions
public import Preliminaries.DifferentialGradedAlgebra.Module.QuasiIsomorphism

/-!
# Derived functors on the homotopy category of differential graded modules

A functor on `K(A, d)` has a left derived functor with respect to the quasi-isomorphisms if every
differential graded `A`-module receives a quasi-isomorphism from a module that is orthogonal on the
left to the acyclic modules.  Dually for right derived functors.

## Main results

* `DifferentialGradedModule.isRightDerivable_of_exists_quasiIso_rightOrthogonal`
* `DifferentialGradedModule.hasLeftDerivedFunctor_of_exists_quasiIso_leftOrthogonal`
* `DifferentialGradedModule.hasRightDerivedFunctor_of_exists_quasiIso_rightOrthogonal`

## References

* [Stacks Project, Tag 06XN](https://stacks.math.columbia.edu/tag/06XN)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DifferentialGradedModule

universe u v w v' u'

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra.{u, v} R)

/-- The morphisms of `K(A, d)` whose cone is acyclic, that is, the quasi-isomorphisms, form a
saturated multiplicative system. -/
theorem isSaturatedMultiplicative_trW_acyclic :
    (acyclic.{u, v, w} A).trW.IsSaturatedMultiplicative := by
  rw [acyclic_trW_eq_quasiIsomorphisms]
  exact (quasiIsomorphisms_isSaturated A).isSaturatedMultiplicative

/-- If every module has a quasi-isomorphism from a module orthogonal on the left to the acyclic
modules, then so has every object of `K(A, d)`. -/
theorem exists_trW_leftOrthogonal_of_exists_quasiIso_leftOrthogonal
    (hres : ∀ M : DifferentialGradedModule.{u, v, w} A,
      ∃ (P : DifferentialGradedModule.{u, v, w} A) (f : P ⟶ M),
        QuasiIso ((forgetToCochainComplex A).map f) ∧
          (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj P))
    (X : HomotopyCategory.{u, v, w} A) :
    ∃ (P : HomotopyCategory.{u, v, w} A) (s : P ⟶ X),
      (acyclic A).trW s ∧ (acyclic A).leftOrthogonal P := by
  obtain ⟨M⟩ := X
  obtain ⟨P, f, hf, hP⟩ := hres M
  refine ⟨(toHomotopyCategory A).obj P, (toHomotopyCategory A).map f, ?_, hP⟩
  rwa [acyclic_trW_eq_quasiIsomorphisms, quasiIsomorphisms_map_iff]

/-- If every module has a quasi-isomorphism to a module orthogonal on the right to the acyclic
modules, then so has every object of `K(A, d)`. -/
theorem exists_trW_rightOrthogonal_of_exists_quasiIso_rightOrthogonal
    (hres : ∀ M : DifferentialGradedModule.{u, v, w} A,
      ∃ (I : DifferentialGradedModule.{u, v, w} A) (f : M ⟶ I),
        QuasiIso ((forgetToCochainComplex A).map f) ∧
          (acyclic A).rightOrthogonal ((toHomotopyCategory A).obj I))
    (X : HomotopyCategory.{u, v, w} A) :
    ∃ (I : HomotopyCategory.{u, v, w} A) (s : X ⟶ I),
      (acyclic A).trW s ∧ (acyclic A).rightOrthogonal I := by
  obtain ⟨M⟩ := X
  obtain ⟨I, f, hf, hI⟩ := hres M
  refine ⟨(toHomotopyCategory A).obj I, (toHomotopyCategory A).map f, ?_, hI⟩
  rwa [acyclic_trW_eq_quasiIsomorphisms, quasiIsomorphisms_map_iff]

variable {H : Type u'} [Category.{v'} H] (F : HomotopyCategory.{u, v, w} A ⥤ H)

/-- If every module has a quasi-isomorphism to a module orthogonal on the right to the acyclic
modules, then the right derived functor of every functor on `K(A, d)` is defined everywhere. -/
theorem isRightDerivable_of_exists_quasiIso_rightOrthogonal
    (hres : ∀ M : DifferentialGradedModule.{u, v, w} A,
      ∃ (I : DifferentialGradedModule.{u, v, w} A) (f : M ⟶ I),
        QuasiIso ((forgetToCochainComplex A).map f) ∧
          (acyclic A).rightOrthogonal ((toHomotopyCategory A).obj I)) :
    F.IsRightDerivable (quasiIsomorphisms A) := by
  rw [← acyclic_trW_eq_quasiIsomorphisms]
  exact (acyclic A).isRightDerivable_of_rightOrthogonal_resolutions F
    (exists_trW_rightOrthogonal_of_exists_quasiIso_rightOrthogonal A hres)
    (isSaturatedMultiplicative_trW_acyclic A)

/-- If every module has a quasi-isomorphism from a module orthogonal on the left to the acyclic
modules, then every functor on `K(A, d)` has a left derived functor. -/
theorem hasLeftDerivedFunctor_of_exists_quasiIso_leftOrthogonal
    (hres : ∀ M : DifferentialGradedModule.{u, v, w} A,
      ∃ (P : DifferentialGradedModule.{u, v, w} A) (f : P ⟶ M),
        QuasiIso ((forgetToCochainComplex A).map f) ∧
          (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj P)) :
    F.HasLeftDerivedFunctor (quasiIsomorphisms A) := by
  rw [← acyclic_trW_eq_quasiIsomorphisms]
  exact (acyclic A).hasLeftDerivedFunctor_of_leftOrthogonal_resolutions F
    (exists_trW_leftOrthogonal_of_exists_quasiIso_leftOrthogonal A hres)

/-- If every module has a quasi-isomorphism to a module orthogonal on the right to the acyclic
modules, then every functor on `K(A, d)` has a right derived functor. -/
theorem hasRightDerivedFunctor_of_exists_quasiIso_rightOrthogonal
    (hres : ∀ M : DifferentialGradedModule.{u, v, w} A,
      ∃ (I : DifferentialGradedModule.{u, v, w} A) (f : M ⟶ I),
        QuasiIso ((forgetToCochainComplex A).map f) ∧
          (acyclic A).rightOrthogonal ((toHomotopyCategory A).obj I)) :
    F.HasRightDerivedFunctor (quasiIsomorphisms A) := by
  rw [← acyclic_trW_eq_quasiIsomorphisms]
  exact (acyclic A).hasRightDerivedFunctor_of_rightOrthogonal_resolutions F
    (exists_trW_rightOrthogonal_of_exists_quasiIso_rightOrthogonal A hres)

end DifferentialGradedModule
