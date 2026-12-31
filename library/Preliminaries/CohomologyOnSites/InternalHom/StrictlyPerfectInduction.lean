/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso
import Preliminaries.DerivedCategories.DerivedCategory.BoundedComplexInduction

/-!
# Induction on strictly perfect complexes

Let `X` be a ringed site. A bounded complex whose terms are direct summands of finite free
`O`-modules is built from the complexes `O[-k]` by extensions which split in each degree and by
retracts.

## Main results

* `AlgebraicGeometry.RingedSite.prop_of_isFiniteFreeSummand`: a property of complexes which passes
  to such extensions and to retracts, and which holds for the `O[-k]`, holds for these complexes.

## References

* [Stacks Project, Tag 08FL](https://stacks.math.columbia.edu/tag/08FL)
-/

public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] hasFiniteBiproducts_sheafOfModules

/-- Let `P` be a property of complexes of `O`-modules which passes to retracts, holds for zero
complexes, and holds for the middle term of a degreewise split short exact sequence if it holds for
the outer ones. If `P` holds for `O` placed in each degree, then it holds for the bounded complexes
whose terms are direct summands of finite free `O`-modules. -/
theorem prop_of_isFiniteFreeSummand (X : RingedSite.{u, u, u})
    (P : ObjectProperty (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ))
    [P.IsStableUnderRetracts] (hzero : ∀ K, IsZero K → P K)
    (hext : ∀ S : ShortComplex (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ),
      (∀ n, (S.map (HomologicalComplex.eval _ (.up ℤ) n)).Splitting) → P S.X₁ → P S.X₃ → P S.X₂)
    (hunit : ∀ k, P ((HomologicalComplex.single _ (.up ℤ) k).obj (.unit (ringSheaf X.O))))
    (K : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hK : {i : ℤ | ¬ IsZero (K.X i)}.Finite) (hterm : ∀ i, IsFiniteFreeSummand X (K.X i)) :
    P K := by
  refine CochainComplex.prop_of_bounded P hzero hext K hK fun k ↦ ?_
  have hpow (r : ℕ) : P ((HomologicalComplex.single _ (.up ℤ) k).obj (unitPower X r)) := by
    induction r with
    | zero => exact hzero _ (Functor.map_isZero _ (isZero_zero _))
    | succ r ih =>
      exact hext ((unitPowerShortComplex X r).map (HomologicalComplex.single _ (.up ℤ) k))
        (fun n ↦ ((ShortComplex.Splitting.ofHasBinaryBiproduct (unitPower X r) _).map _).map _)
        ih (hunit k)
  obtain ⟨r, ⟨ρ⟩⟩ := hterm k
  exact P.prop_of_retract (ρ.map _) (hpow r)

end AlgebraicGeometry.RingedSite
