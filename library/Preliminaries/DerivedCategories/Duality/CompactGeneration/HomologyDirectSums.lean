/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/HomologyDirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall

/-!
# The cohomology of direct sums in a derived category

Let `A` be a Grothendieck category.

## Main results

* `DCAG.Duality.preservesColimitsOfShape_derivedHomologyFunctor`: the cohomology functors of `D(A)`
  commute with direct sums.
* `DCAG.Duality.isLE_sigmaObj`, `DCAG.Duality.isGE_sigmaObj`: a direct sum of objects in degrees `≤
  n`, or `≥ n`, lies in these degrees.

## References

* [Stacks Project, Tag 08DT](https://stacks.math.columbia.edu/tag/08DT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w' w v u

namespace DCAG.Duality

/-- A direct sum of zero objects is a zero object. -/
theorem isZero_sigmaObj {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w}
    (X : J → C) [HasCoproduct X] (hX : ∀ j, IsZero (X j)) : IsZero (∐ X) := by
  refine (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun j ↦ ?_)
  rw [comp_zero, Category.comp_id]
  exact (hX j).eq_of_src _ _

variable (A : Type u) [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  [HasDerivedCategory.{w'} A] {J : Type w}

/-- The cohomology functors on the derived category of a Grothendieck category commute with direct
sums. -/
theorem preservesColimitsOfShape_derivedHomologyFunctor (n : ℤ) :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.homologyFunctor A n) :=
  DerivedCategory.preservesColimitsOfShape_discrete_homologyFunctor A J n

attribute [local instance] DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

/-- If `Hⁱ(K j) = 0` for all `j`, then `Hⁱ(∐ K) = 0`. -/
theorem isZero_homologyFunctor_sigmaObj (K : J → DerivedCategory A) (i : ℤ)
    (hK : ∀ j, IsZero ((DerivedCategory.homologyFunctor A i).obj (K j))) :
    IsZero ((DerivedCategory.homologyFunctor A i).obj (∐ K)) :=
  have := preservesColimitsOfShape_derivedHomologyFunctor A (J := J) i
  (isZero_sigmaObj (fun j ↦ (DerivedCategory.homologyFunctor A i).obj (K j)) hK).of_iso
    (PreservesCoproduct.iso (DerivedCategory.homologyFunctor A i) K)

/-- A direct sum of objects of `D(A)` in degrees `≤ n` lies in degrees `≤ n`. -/
theorem isLE_sigmaObj (K : J → DerivedCategory A) (n : ℤ) (hK : ∀ j, (K j).IsLE n) :
    (∐ K).IsLE n :=
  (DerivedCategory.isLE_iff _ n).2 fun i hi ↦
    isZero_homologyFunctor_sigmaObj A K i fun j ↦
      have := hK j
      DerivedCategory.isZero_of_isLE (K j) n i hi

/-- A direct sum of objects of `D(A)` in degrees `≥ n` lies in degrees `≥ n`. -/
theorem isGE_sigmaObj (K : J → DerivedCategory A) (n : ℤ) (hK : ∀ j, (K j).IsGE n) :
    (∐ K).IsGE n :=
  (DerivedCategory.isGE_iff _ n).2 fun i hi ↦
    isZero_homologyFunctor_sigmaObj A K i fun j ↦
      have := hK j
      DerivedCategory.isZero_of_isGE (K j) n i hi

end DCAG.Duality

end
