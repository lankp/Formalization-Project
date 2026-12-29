/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectClassicalGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
public import Preliminaries.DerivedCategories.Triangulated.Generators

/-!
# A perfect generator finitely builds the perfect objects

Let `X` be a quasi-compact quasi-separated algebraic space and `G` a perfect object that generates
`D_qc(X)`.  Every perfect object of `D(𝒪_X)` lies in the thick envelope of `G`.

## Main results

* `DCAG.Perfectness.perf_le_triangEnvelope_of_isWeakTriangulatedGenerator`: the
  statement above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 09M8, 09SR, 0GFC.

## Tags

perfect complex, compact generator, thick subcategory
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.Perfectness

open DCAG.AlgebraicSpace

open CategoryTheory.ObjectProperty

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `X` be quasi-compact and quasi-separated and `G` a perfect generator of `D_qc(X)`.  Every
perfect object lies in the thick envelope of `G` in `D(𝒪_X)`: it does in `D_qc(X)` (Stacks 0GFC),
and the inclusion `D_qc(X) ⥤ D(𝒪_X)` is triangulated. -/
theorem perf_le_triangEnvelope_of_isWeakTriangulatedGenerator {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X)
    (G : (Dqc X).FullSubcategory) (hG : Perf X G.obj)
    (hgen : (singleton G).IsWeakTriangulatedGenerator) :
    Perf X ≤ (singleton G.obj).triangEnvelope := by
  intro E hE
  have hG' : (singleton G).Nonempty := nonempty_of_prop ((singleton_iff _ _).2 rfl)
  have hO : (singleton G.obj).Nonempty := nonempty_of_prop ((singleton_iff _ _).2 rfl)
  have h := triangEnvelope_eq_isPerfect_of_isWeakTriangulatedGenerator X hXqc hXqs G hG hgen
  have hE' : (singleton G).triangEnvelope ⟨E, qcohDerived_of_isPerfect_derivedCategoryB X E hE⟩ :=
    (congrFun h _).mpr hE
  have hle : ((singleton G).map (Dqc X).ι).triangEnvelope ≤ (singleton G.obj).triangEnvelope := by
    rw [triangEnvelope_le_iff]
    rintro _ ⟨_, ⟨⟩, ⟨e⟩⟩
    exact prop_of_iso _ e (le_triangEnvelope _ _ ((singleton_iff _ _).2 rfl))
  exact hle _ (triangEnvelope_map_le (singleton G) (Dqc X).ι _ ⟨_, hE', ⟨Iso.refl _⟩⟩)

end DCAG.Perfectness
