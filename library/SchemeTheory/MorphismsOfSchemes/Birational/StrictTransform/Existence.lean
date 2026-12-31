/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.Birational.Basic
public import SchemeTheory.Varieties.BirationalCodimensionOne

/-!
# Existence of strict transforms along a proper birational morphism

Let `h : Y ⟶ W` be a proper birational morphism from a reduced scheme to a normal Noetherian scheme.
Then `h` is an isomorphism over every point of codimension at most one.  So every prime divisor of
`W` has exactly one strict transform on `Y`.  A prime divisor is given by its generic point.

## Main results

* `AlgebraicGeometry.mem_isoOpen_of_coheight_le_one`: $U_h$ contains every point of codimension at
  most one.
* `AlgebraicGeometry.existsUnique_strictTransform_mem_isoOpen`: existence and uniqueness of the
  strict transform.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.6.
* [Stacks Project, Tag 0BFP](https://stacks.math.columbia.edu/tag/0BFP)
-/

public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {Y W : Scheme.{u}} (h : Y ⟶ W)

variable [IsNoetherian W] [IsNormal W] [IsReduced Y] [IsProper h] (hh : IsBirational h)

include hh in
/-- **Lemma 9.6** (`lem:vanishing-strict`), the first sentence: a proper birational morphism onto a
normal scheme is an isomorphism over every point of codimension at most one.

Source statement: "Let $h\colon Y \to W$ be a proper birational morphism of Noetherian schemes.
Suppose that $W$ is normal and $Y$ is reduced.  Then $U_h$ contains every point of $W$ of
codimension at most one."

Birational is `AlgebraicGeometry.IsBirational` ([Stacks, Tag 01RO]).  A proper morphism of
Noetherian schemes is birational if and only if it is an isomorphism over a dense open subset with
dense inverse image, which is the definition of the print:
`AlgebraicGeometry.isBirational_iff_exists_dense_opens`. -/
@[paper Lan26m "lem:vanishing-strict" "(isomorphism in codimension one)"]
theorem mem_isoOpen_of_coheight_le_one {w : W} (hw : coheight w ≤ 1) : w ∈ h.isoOpen :=
  h.mem_isoOpen_iff.2 (exists_isIso_restrict_of_coheight_le_one h hh hw)

include hh in
/-- **Lemma 9.6** (`lem:vanishing-strict`), the strict transform: every prime divisor `P` of `W` has
exactly one strict transform.  Prime divisors are given by their generic points.

Source statement: "Consequently, for every prime divisor $P$ of $W$, there exists a unique prime
divisor $h^{-1}_\ast P$ of $Y$ whose generic point lies in $|h|^{-1}(U_h)$ and maps to the generic
point of $P$." -/
@[paper Lan26m "lem:vanishing-strict" "(strict transform)"]
theorem existsUnique_strictTransform_mem_isoOpen {w : W} (hw : coheight w = 1) :
    ∃! y : Y, h y ∈ h.isoOpen ∧ h y = w ∧ coheight y = 1 := by
  have hU := mem_isoOpen_of_coheight_le_one h hh hw.le
  obtain ⟨y, rfl, hy⟩ := existsUnique_apply_eq_of_isIso_restrict h h.isoOpen hU
  exact ⟨y, ⟨hU, rfl, (coheight_apply_of_isIso_restrict h h.isoOpen hU).symm.trans hw⟩,
    fun z hz ↦ hy z hz.2.1⟩

end AlgebraicGeometry
