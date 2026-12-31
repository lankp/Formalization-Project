/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.Tags.Attribute
import SchemeTheory.EtaleCohomology.Curves.ClosedPointCodimension
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
import SchemeTheory.MorphismsOfSchemes.Birational.Basic
import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Existence
public import SchemeTheory.PropertiesOfSchemes.Normal

/-!
# Proper birational morphisms onto normal schemes of dimension one

## Main results

* `AlgebraicGeometry.IsBirational.isIso_of_topologicalKrullDim_le_one`: a proper birational morphism
  onto a normal scheme of dimension at most one is an isomorphism.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 9.12.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Remark 9.12** (`rem:vanishing-comparison`), the models of a scheme of dimension one.

Source statement: "Finally, suppose that $\dim W = 1$.  Then $W$ is regular.  By Lemma 9.6, every
proper birational morphism from a normal scheme to $W$ is an isomorphism."

It is enough that the dimension of `W` is at most one and that `Y` is reduced.  That `W` is regular
is AxiomMath's `AlgebraicGeometry.isRegular_of_isNormal_of_topologicalKrullDim_le_one` ([Stacks, Tag
0BX2]). -/
@[paper Lan26m "rem:vanishing-comparison" "(models in dimension one)"]
theorem IsBirational.isIso_of_topologicalKrullDim_le_one {W Y : Scheme.{u}} [IsNoetherian W]
    [IsNormal W] [IsReduced Y] {h : Y ⟶ W} [IsProper h] (hh : IsBirational h)
    (hW : topologicalKrullDim W ≤ 1) : IsIso h := by
  have h1 : h.isoOpen = ⊤ := top_unique fun w _ ↦ mem_isoOpen_of_coheight_le_one h hh
    (by exact_mod_cast (coheight_le_topologicalKrullDim w).trans hW)
  have h2 : IsIso (h ∣_ ⊤) := h1 ▸ h.isIso_morphismRestrict_isoOpen
  have h3 : IsIso (⊤ : W.Opens).ι := inferInstanceAs (IsIso W.topIso.hom)
  have h4 : IsIso (h ⁻¹ᵁ ⊤).ι := inferInstanceAs (IsIso Y.topIso.hom)
  have h5 : IsIso ((h ⁻¹ᵁ ⊤).ι ≫ h) := morphismRestrict_ι h ⊤ ▸ IsIso.comp_isIso' h2 h3
  exact IsIso.of_isIso_comp_left (h ⁻¹ᵁ ⊤).ι h

end AlgebraicGeometry
