/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundle.ProjectiveLineBundle
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.Dimension
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.Integral

/-!
# The dimension of a projective line bundle

## Main results

* `DCAG.Duality.IsProjectiveLineBundle.isIntegral`
* `DCAG.Duality.IsProjectiveLineBundle.topologicalKrullDim_eq`
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality.IsProjectiveLineBundle

variable {P S : Scheme.{u}} {p : P ⟶ S} {L : P.Modules} (h : IsProjectiveLineBundle p L)
include h

/-- A projective line bundle over an integral scheme is integral. -/
theorem isIntegral [IsIntegral S] : IsIntegral P := by
  obtain ⟨E, _, hE, b, -, -⟩ := h
  have := DCAG.RelativeProj.isIntegral_projectiveBundle E hE
  have : Nonempty P := .map b.inv inferInstance
  exact isIntegral_of_isOpenImmersion b.hom

/-- A projective line bundle has dimension one more than its base. -/
theorem topologicalKrullDim_eq [IsLocallyNoetherian S] :
    topologicalKrullDim P = topologicalKrullDim S + 1 := by
  obtain ⟨E, _, hE, b, -, -⟩ := h
  have := (Scheme.Modules.isFiniteLocallyFreeOfRank_iff E (1 + 1)).mp hE
  rw [IsHomeomorph.topologicalKrullDim_eq _ b.hom.homeomorph.isHomeomorph]
  exact_mod_cast DCAG.RelativeProj.topologicalKrullDim_projectiveBundle E 1

end DCAG.Duality.IsProjectiveLineBundle
