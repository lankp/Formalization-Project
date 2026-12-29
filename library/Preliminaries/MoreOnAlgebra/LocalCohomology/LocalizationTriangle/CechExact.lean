/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/LocalizationTriangle/CechExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Support
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Module.Shrink
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import Preliminaries.Tags.StacksAttribute

/-!
# The extended alternating Čech complex is an exact functor of the module

Let `A` be a commutative ring and `f₁, …, f_r ∈ A`. Each term of the extended alternating Čech
complex `C^•(f₁, …, f_r; M)` is a finite direct sum of localizations of `M`, and localization of
modules is exact, so the whole complex is an exact functor of `M`: a short exact sequence of
`A`-modules induces a short exact sequence of Čech complexes.

## Main results

* `DCAG.LocalCohomology.extendMap_smul` — the extension of a morphism of `ℕ`-indexed complexes
  to `ℤ` is linear in the morphism.

## References

* [Stacks Project, Tag 0A6R](https://stacks.math.columbia.edu/tag/0A6R)
* [Stacks Project, Tag 0G6K](https://stacks.math.columbia.edu/tag/0G6K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace DCAG.LocalCohomology

variable {R : Type u} [CommRing R] {r : ℕ} (f : Fin r → R)
  {M N P : ModuleCat.{max u v} R}

/-! ### Exactness on the terms of the complex -/

/-- The extension of a morphism of `ℕ`-indexed complexes to `ℤ` is linear in the morphism. -/
theorem extendMap_smul {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [Linear R C]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    {K L : HomologicalComplex C c} (a : R) (φ : K ⟶ L) (e : c.Embedding c') :
    HomologicalComplex.extendMap (a • φ) e = a • HomologicalComplex.extendMap φ e := by
  ext i'
  rcases Classical.em (∃ i, e.f i = i') with ⟨i, hi⟩ | hi'
  · simp [HomologicalComplex.extendMap_f _ e hi, HomologicalComplex.smul_f_apply]
  · exact (K.isZero_extend_X e i' (fun i hi ↦ hi' ⟨i, hi⟩)).eq_of_src _ _

end DCAG.LocalCohomology

end
