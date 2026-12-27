/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Defs

/-!
# Properties of strict transforms along a proper birational morphism

Let `h : Y ⟶ W` be a proper birational morphism from a reduced scheme to a normal Noetherian scheme.
Then a prime divisor of `W` and its strict transform on `Y` have the same local ring at the generic
points, and the prime divisors of `Y` which are not strict transforms are the exceptional ones.  A
prime divisor is given by its generic point.

## Main results

* `AlgebraicGeometry.isIso_stalkMap_strictTransform`: the local rings at the two generic points are
  isomorphic.
* `AlgebraicGeometry.isExceptionalPoint_iff_forall_ne_strictTransform`: the exceptional prime
  divisors are those which are not strict transforms.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.6.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {Y W : Scheme.{u}} (h : Y ⟶ W)

section

variable [IsNoetherian W] [IsNormal W] [IsReduced Y] [IsProper h] (hh : IsBirational h)

/-- The strict transform lies above the open subset over which `h` is an isomorphism. -/
theorem apply_strictTransform_mem_isoOpen {w : W} (hw : coheight w = 1) :
    h (strictTransform h hh hw) ∈ h.isoOpen :=
  (existsUnique_strictTransform_mem_isoOpen h hh hw).choose_spec.1.1

/-- The strict transform of `P` maps to `P`. -/
@[simp]
theorem apply_strictTransform {w : W} (hw : coheight w = 1) : h (strictTransform h hh hw) = w :=
  (existsUnique_strictTransform_mem_isoOpen h hh hw).choose_spec.1.2.1

/-- The strict transform has codimension one. -/
@[simp]
theorem coheight_strictTransform {w : W} (hw : coheight w = 1) :
    coheight (strictTransform h hh hw) = 1 :=
  (existsUnique_strictTransform_mem_isoOpen h hh hw).choose_spec.1.2.2

/-- A point above `w` is the strict transform of `w`. -/
theorem eq_strictTransform {w : W} (hw : coheight w = 1) {y : Y} (hy : h y = w) :
    y = strictTransform h hh hw := by
  subst hy
  exact (existsUnique_apply_eq_of_isIso_restrict h h.isoOpen
    (mem_isoOpen_of_coheight_le_one h hh hw.le)).unique rfl (apply_strictTransform h hh hw)

/-- **Lemma 9.6** (`lem:vanishing-strict`), the local rings.

Source statement: "Moreover, $h$ induces an isomorphism of the local rings at the two generic
points." -/
@[paper Lan26m "lem:vanishing-strict" "(local rings)"]
theorem isIso_stalkMap_strictTransform {w : W} (hw : coheight w = 1) :
    IsIso (h.stalkMap (strictTransform h hh hw)) :=
  isIso_stalkMap_of_isIso_restrict h h.isoOpen (apply_strictTransform_mem_isoOpen h hh hw)

/-- **Lemma 9.6** (`lem:vanishing-strict`), the exceptional prime divisors: a prime divisor of `Y`
is contained in the exceptional locus if and only if it is not a strict transform.

Source statement: "A prime divisor of $Y$ which is not a strict transform is called $h$-exceptional.
An $h$-exceptional prime divisor is contained in $\operatorname{Exc}(h)$."

`AlgebraicGeometry.Scheme.Hom.IsExceptionalPoint` says that the generic point, of codimension one,
lies in $\operatorname{Exc}(h)$; by
`AlgebraicGeometry.Scheme.Hom.IsExceptionalPoint.closure_subset` the divisor then does. -/
@[paper Lan26m "lem:vanishing-strict" "(exceptional divisors)"]
theorem isExceptionalPoint_iff_forall_ne_strictTransform {y : Y} :
    h.IsExceptionalPoint y ↔
      coheight y = 1 ∧ ∀ (w : W) (hw : coheight w = 1), y ≠ strictTransform h hh hw := by
  refine and_congr_right fun hy ↦ ⟨fun hE w hw e ↦ hE ?_, fun hne hU ↦ ?_⟩
  · exact e ▸ apply_strictTransform_mem_isoOpen h hh hw
  · exact hne (h y) ((coheight_apply_of_isIso_restrict h h.isoOpen hU).trans hy)
      (eq_strictTransform h hh _ rfl)

end

variable {R : Type*} [Zero R] (D : AlgebraicCycle W R)

theorem strictTransformCycle_apply_of_mem {y : Y} (hy : h y ∈ h.isoOpen) :
    strictTransformCycle h D y = D (h y) := by
  classical exact ite_eq_left hy

theorem strictTransformCycle_apply_of_notMem {y : Y} (hy : h y ∉ h.isoOpen) :
    strictTransformCycle h D y = 0 := by
  classical exact ite_eq_right hy

/-- The strict transform of a Weil divisor is a Weil divisor. -/
theorem isWeilDivisor_strictTransformCycle (hD : D.IsWeilDivisor) :
    (strictTransformCycle h D).IsWeilDivisor := by
  intro y hy
  by_cases hU : h y ∈ h.isoOpen
  · refine (coheight_apply_of_isIso_restrict h h.isoOpen hU).symm.trans (hD ?_)
    exact fun h0 ↦ hy ((strictTransformCycle_apply_of_mem h D hU).trans h0)
  · exact absurd (strictTransformCycle_apply_of_notMem h D hU) hy

/-- The coefficient of $h^{-1}_*D$ at $h^{-1}_*P$ is the coefficient of `D` at `P`. -/
@[simp]
theorem strictTransformCycle_strictTransform [IsNoetherian W] [IsNormal W] [IsReduced Y]
    [IsProper h] (hh : IsBirational h) {w : W} (hw : coheight w = 1) :
    strictTransformCycle h D (strictTransform h hh hw) = D w := by
  rw [strictTransformCycle_apply_of_mem h D (apply_strictTransform_mem_isoOpen h hh hw),
    apply_strictTransform]

/-- The coefficient of $h^{-1}_*D$ at an exceptional prime divisor is zero. -/
theorem Scheme.Hom.IsExceptionalPoint.strictTransformCycle_eq_zero {h : Y ⟶ W} {y : Y}
    (hy : h.IsExceptionalPoint y) : strictTransformCycle h D y = 0 :=
  strictTransformCycle_apply_of_notMem h D hy.2

end AlgebraicGeometry
