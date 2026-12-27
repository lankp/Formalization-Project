/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Existence

/-!
# The strict transform along a proper birational morphism

The strict transform of a prime divisor along a proper birational morphism to a normal Noetherian
scheme, and the strict transform of a cycle.  A prime divisor is given by its generic point.

## Main definitions

* `AlgebraicGeometry.strictTransform`: the generic point of the strict transform $h^{-1}_*P$.
* `AlgebraicGeometry.strictTransformCycle`: the strict transform $h^{-1}_*D$ of a cycle.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.6.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {Y W : Scheme.{u}} (h : Y ⟶ W)

/-- The strict transform $h^{-1}_*D$ of a cycle `D` on `W`: its coefficient at a point `y` above the
open subset $U_h$ over which `h` is an isomorphism is the coefficient of `D` at the image of `y`,
and the other coefficients are zero.  So for a divisor $D = \sum_P d_P P$ it is
$\sum_P d_P h^{-1}_*P$. -/
noncomputable def strictTransformCycle {R : Type*} [Zero R] (D : AlgebraicCycle W R) :
    AlgebraicCycle Y R := by
  classical exact
  { toFun := fun y ↦ if h y ∈ h.isoOpen then D (h y) else 0
    supportWithinDomain' := Set.subset_univ _
    supportLocallyFiniteWithinDomain' := fun y _ ↦ by
      obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain' (h y) trivial
      refine ⟨h ⁻¹' t, h.continuous.continuousAt.preimage_mem_nhds ht,
        Set.Finite.of_finite_image (hfin.subset ?_) (f := h) fun a ha b hb hab ↦ ?_⟩
      · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
        exact ⟨hz, fun h0 ↦ hz' (by simp [show D (h z) = 0 from h0])⟩
      · have hU : h a ∈ h.isoOpen := by
          by_contra hn
          exact ha.2 (by simp [hn])
        exact (existsUnique_apply_eq_of_isIso_restrict h h.isoOpen hU).unique rfl hab.symm }

variable [IsNoetherian W] [IsNormal W] [IsReduced Y] [IsProper h] (hh : IsBirational h)

/-- The generic point of the strict transform $h^{-1}_*P$ of the prime divisor `P` with generic
point `w` ([Lan26m, Lemma 9.6]). -/
noncomputable def strictTransform {w : W} (hw : coheight w = 1) : Y :=
  (existsUnique_strictTransform_mem_isoOpen h hh hw).choose

end AlgebraicGeometry
