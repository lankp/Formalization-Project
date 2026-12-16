/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.Algebra.Module.IPowerTorsion
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowSerreImage
import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategory
import StacksFrontier.RingTheory.Dualizing.DerivedTorsion
import StacksFrontier.RingTheory.LocalCohomology.LongExactSequence.Triangulated

/-!
# `D_{V(I)}(A)` is a thick subcategory of `D(A)`

For a commutative ring `A` and a finitely generated ideal `I`, AxiomMath's
`Dualizing.derivedPowerTorsionProperty A I hI` is the full subcategory `D_{V(I)}(A)` of `D(A)` on
the complexes whose cohomology modules are `I`-power torsion (Stacks 0A6N).  AxiomMath proves
that it is closed under isomorphisms and triangulated
(`Stacks.LocalCohomology.derivedPowerTorsionProperty_isClosedUnderIsomorphisms` and
`Stacks.LocalCohomology.derivedPowerTorsionProperty_isTriangulated`) and uses these as local
instances.  This file makes them global instances, and adds that `D_{V(I)}(A)` is stable under
retracts, so that it is a thick subcategory.

The last fact comes from writing `D_{V(I)}(A)` as AxiomMath's `D_B(A)` for the Serre class `B`
of `I`-power-torsion modules (`Dualizing.powerTorsionModuleProperty_isSerreClass`), whose
stability under retracts is `DerivedCategoryB.derivedCategoryB_isStableUnderRetracts`.

## Main results

* `Dualizing.derivedPowerTorsionProperty_iff`: membership in `D_{V(I)}(A)` is `I`-power torsion
  of every cohomology module.
* `Dualizing.derivedPowerTorsionProperty_eq_derivedCategoryB`: `D_{V(I)}(A)` is `D_B(A)` for
  `B` the `I`-power-torsion modules.
* `Dualizing.isStableUnderRetracts_derivedPowerTorsionProperty`: `D_{V(I)}(A)` is stable under
  retracts.
* `Dualizing.derivedPowerTorsionProperty_congr`: `D_{V(I)}(A)` depends only on `I`.
* `Dualizing.derivedPowerTorsionProperty_sup_iff`: `D_{V(I ⊔ J)}(A) = D_{V(I)}(A) ∩ D_{V(J)}(A)`.

## References

* [Stacks Project, Tag 0A6N](https://stacks.math.columbia.edu/tag/0A6N)
-/

open CategoryTheory

universe u v

attribute [instance] Stacks.LocalCohomology.derivedPowerTorsionProperty_isClosedUnderIsomorphisms
  Stacks.LocalCohomology.derivedPowerTorsionProperty_isTriangulated

namespace Dualizing

attribute [local instance] HasDerivedCategory.standard

variable (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG)

/-- `D_{V(I)}(A)` is `D_B(A)` for the Serre class `B` of `I`-power-torsion `A`-modules. -/
theorem derivedPowerTorsionProperty_eq_derivedCategoryB :
    derivedPowerTorsionProperty.{u, v} A I hI =
      DerivedCategoryB.derivedCategoryB (powerTorsionModuleProperty.{u, v} A I hI) :=
  rfl

/-- An object of `D(A)` lies in `D_{V(I)}(A)` iff each of its cohomology modules is `I`-power
torsion. -/
theorem derivedPowerTorsionProperty_iff (X : DerivedCategory (ModuleCat.{v} A)) :
    derivedPowerTorsionProperty.{u, v} A I hI X ↔
      ∀ i : ℤ, IsIPowerTorsion A ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj X) I :=
  Iff.rfl

/-- `D_{V(I)}(A)` is stable under retracts. -/
instance isStableUnderRetracts_derivedPowerTorsionProperty :
    (derivedPowerTorsionProperty.{u, v} A I hI).IsStableUnderRetracts := by
  rw [derivedPowerTorsionProperty_eq_derivedCategoryB]
  exact DerivedCategoryB.derivedCategoryB_isStableUnderRetracts _
    (WeakSerre.isWeakSerre_of_isWeakSerreClass _)

variable {A} in
/-- `D_{V(I)}(A)` depends only on the ideal `I`, not on the proof that it is finitely generated. -/
theorem derivedPowerTorsionProperty_congr {I J : Ideal A} (hI : I.FG) (hJ : J.FG) (h : I = J) :
    derivedPowerTorsionProperty.{u, v} A I hI = derivedPowerTorsionProperty A J hJ := by
  subst h
  rfl

variable {A} in
/-- For finitely generated ideals `I` and `J`, `D_{V(I ⊔ J)}(A) = D_{V(I)}(A) ∩ D_{V(J)}(A)`. -/
theorem derivedPowerTorsionProperty_sup_iff {I J : Ideal A} (hI : I.FG) (hJ : J.FG)
    (hIJ : (I ⊔ J).FG) (X : DerivedCategory (ModuleCat.{v} A)) :
    derivedPowerTorsionProperty.{u, v} A (I ⊔ J) hIJ X ↔
      derivedPowerTorsionProperty A I hI X ∧ derivedPowerTorsionProperty A J hJ X := by
  simp only [derivedPowerTorsionProperty_iff, isIPowerTorsion_sup_iff hI hJ hIJ, forall_and]

end Dualizing
