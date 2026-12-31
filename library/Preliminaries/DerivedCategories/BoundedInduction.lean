/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactness
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.DerivedCategories.AcyclicCohomology
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Mathlib
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.Categories.MittagLefflerSections
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.DerivedCategories.Functor
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedComparison
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology

/-!
# Induction on the cohomology of a bounded object

A property of objects of the derived category of an abelian category that holds for zero and is
closed under isomorphisms and extensions holds for a bounded object `K` as soon as it holds for the
cohomology objects of `K`, placed in their degrees.

## Main results

* `DerivedCategory.prop_of_prop_homology`: the induction, from the same statement for a t-structure.

## References

* [Lan26m] P. Lank, proof of Lemma 2.15.

## Tags

derived category, truncation, dévissage
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DerivedCategory

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

/-- Let `P` be a property of objects of `D(𝒜)` that holds for zero and is closed under isomorphisms
and extensions, and let `K` be an object whose cohomology is concentrated in the `m` degrees
`a, …, a + m - 1`.  If `P` holds for every cohomology object `H^i(K)[-i]`, then `P` holds for
`K`. -/
theorem prop_of_prop_homology (P : ObjectProperty (DerivedCategory A)) [P.ContainsZero]
    [P.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂] (a : ℤ) (m : ℕ)
    (K : DerivedCategory A) (hKa : K.IsGE a) (hK : K.IsLE (a + m - 1))
    (h : ∀ i, P ((singleFunctor A i).obj ((homologyFunctor A i).obj K))) : P K := by
  obtain _ | m := m
  · have : TStructure.t.IsLE K (a - 1) := by simpa using hK
    exact P.prop_of_isZero (TStructure.t.isZero K (a - 1) a (by lia))
  · exact TStructure.t.prop_of_prop_truncGELT P a m K hKa (by simpa [← add_assoc] using hK)
      fun q _ _ ↦ P.prop_of_iso
        ((truncGELTIsoHomologyFunctorCompSingleFunctor q).app K).symm (h q)

end DerivedCategory
