/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/ModulePushforwardComparison/BoundedBelowComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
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
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
import Preliminaries.Categories.Abelian.RightDerivedPostcompose
import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# Right acyclic objects and compositions of right derived functors

## Main definitions

* `CategoryTheory.Functor.rightDerivedFunctorPlusObjSingleIso`: $RF(X[0]) \cong F(X)[0]$ for a right
  acyclic object $X$.

## Main results

* `CategoryTheory.Functor.isRightDerivedFunctor_comp_of_rightAcyclic`: $RG \circ RF$ is a right
  derived functor of $G \circ F$ if $F$ maps injective objects to right acyclic ones.
* `CategoryTheory.Functor.rightAcyclic_of_exact_comp`: an object that is right acyclic for $F$ is
  right acyclic for $G \circ F$ if $G$ is exact.

## References

* [Stacks Project, Tag 015C](https://stacks.math.columbia.edu/tag/015C)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 05T2](https://stacks.math.columbia.edu/tag/05T2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

-- This instance is found before the search that asks for injective terms of an unknown complex.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {C : Type*} {D : Type*} {E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]

/-- If $F$ maps injective objects to right acyclic objects for $G$, then $RG \circ RF$ with its
comparison transformation is a right derived functor of $G \circ F$ on bounded below complexes. -/
theorem isRightDerivedFunctor_comp_of_rightAcyclic (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] [EnoughInjectives C] [EnoughInjectives D]
    (h : ∀ I : C, Injective I → G.rightAcyclic (F.obj I)) :
    (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (rightComparisonUnit F G) (HomotopyCategory.Plus.quasiIso C) :=
  (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc
      (F ⋙ G).rightDerivedFunctorPlus (F ⋙ G).rightDerivedFunctorPlusUnith
      (HomotopyCategory.Plus.quasiIso C) _ _).2
    ((Functor.isIso_iff_rightAcyclic_obj_injective F G _
      (Functor.rightDerived_fac _ _ _ _ _)).2 h)

/-- The unit of $RF$ is an isomorphism at the complex $X[0]$ for a right acyclic object $X$. -/
theorem isIso_rightDerivedFunctorPlusUnith_app_single (F : C ⥤ D) [F.Additive] [EnoughInjectives C]
    {X : C} (hX : F.rightAcyclic X) :
    IsIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj X)) := by
  let u := (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
    DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)
  have : IsIso (F.rightDerivedFunctorPlus.rightDerivedDesc F.rightDerivedFunctorPlusUnith
      (HomotopyCategory.Plus.quasiIso C) _ u) :=
    (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _ _ _ _ _).1 inferInstance
  have hX' : IsIso (u.app ((HomotopyCategory.Plus.singleFunctor C 0).obj X)) := hX
  rw [← Functor.rightDerived_fac_app F.rightDerivedFunctorPlus F.rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso C) _ u] at hX'
  exact (isIso_comp_right_iff _ _).1 hX'

/-- The isomorphism $RF(X[0]) \cong F(X)[0]$ for a right acyclic object $X$. -/
noncomputable def rightDerivedFunctorPlusObjSingleIso (F : C ⥤ D) [F.Additive] [EnoughInjectives C]
    {X : C} (hX : F.rightAcyclic X) :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C 0).obj X) ≅
      (DerivedCategory.Plus.singleFunctor D 0).obj (F.obj X) :=
  have := isIso_rightDerivedFunctorPlusUnith_app_single F hX
  F.rightDerivedFunctorPlus.mapIso ((Functor.singleFunctorPlusIsoCompQh 0).app X) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor C 0).obj X))).symm ≪≫
    (Functor.mapSingleFunctorCompQhIso F).app X

/-- Let $G$ be exact and $H \cong G \circ F$ left exact.  An object that is right acyclic for $F$ is
right acyclic for $H$. -/
theorem rightAcyclic_of_exact_comp [EnoughInjectives C]
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E) [F.Additive] [G.Additive] [H.Additive]
    [G.PreservesHomology] [PreservesFiniteLimits H] (e : F ⋙ G ≅ H) {M : C}
    (hM : F.rightAcyclic M) : H.rightAcyclic M := by
  have h := ((Functor.rightAcyclic_iff_isIso_and_isZero_rightDerivedPlus F M).1.mp hM).2
  refine (DCAG.DerivedIndexing.rightAcyclic_iff_forall_nat H M).2 fun n hn ↦ ?_
  exact (Functor.map_isZero G ((DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff F rfl M).1
    (h n (by lia)))).of_iso
      (((Functor.rightDerivedIsoOfNatIso e n).symm ≪≫ rightDerivedCompIso F G n).app M)

end CategoryTheory.Functor

end
