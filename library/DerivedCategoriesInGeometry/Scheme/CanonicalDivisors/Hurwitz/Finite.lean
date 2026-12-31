/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Divisors.Ramification.Defs
public import SchemeTheory.MorphismsOfSchemes.MaximallyDominating
public import SchemeTheory.PropertiesOfSchemes.ExcellentOverRat.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Existence
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FieldTrace.Divisor
import SchemeTheory.Divisors.Ramification.Basic
import SchemeTheory.Divisors.WeilDivisor.Basic
import SchemeTheory.PropertiesOfSchemes.ExcellentOverRat.CharZero

/-!
# A finite cover has finitely many ramified prime divisors

## Main results

* `AlgebraicGeometry.finite_setOf_ramificationIndex_ne_one`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.16 (3).
-/

public section

open CategoryTheory TopologicalSpace Order
open DCAG.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W V : Scheme.{u}} [IsIntegral W] [IsNormal W] [IsNoetherian W] [IsNoetherian V]
  [IsNormal V]

/-- **Lemma 9.16 (3)** (`lem:vanishing-hurwitz`), the ramified prime divisors.

Source statement: "In particular, $r_{P^\prime} = 1$ for all but finitely many $P^\prime$." -/
@[paper Lan26m "lem:vanishing-hurwitz" "(3, finitely many ramified prime divisors)"]
theorem finite_setOf_ramificationIndex_ne_one (hW : IsExcellentOverRat W) (g : V ⟶ W) [IsFinite g]
    (hg : IsMaximallyDominating g)
    (hω : ∃ ω : quasiCoherentDerivedCategory W, IsDualizingComplex ω.obj) :
    {x : V | coheight x = 1 ∧ g.ramificationIndex x ≠ 1}.Finite := by
  obtain ⟨ω, hω⟩ := hω
  obtain ⟨s⟩ := RationalSection.nonempty hω
  have : CharZero W.functionField := hW.charZero_stalk _
  obtain ⟨s', hs', -⟩ := existsUnique_isFieldTraceSection hω s g hg
  have h1 := (s'.divisor (isDualizingComplex_properShriek g ω hω)).finite_support
  have h2 := (s.divisor hω).finite_support
  refine (h1.union (g.finite_preimage h2)).subset fun x ⟨hx, hr⟩ ↦ ?_
  by_contra h
  simp only [Set.mem_union, Set.mem_preimage, Function.mem_support, not_or, not_not] at h
  have h3 := divisor_apply_of_isFieldTraceSection hω s g hg hW hs' hx
  rw [h.1, h.2, mul_zero, zero_add] at h3
  exact hr (by lia)

end AlgebraicGeometry
