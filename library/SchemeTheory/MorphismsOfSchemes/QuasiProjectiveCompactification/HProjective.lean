/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/HProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.Basic

/-!
# Stacks Tag 07RM at the axiom-clean projectivity predicate, and what it does to Tag 087S

`library/SchemeTheory/MorphismsOfSchemes/QuasiProjectiveCompactification/Basic.lean` proves Stacks
Tag 07RM
with projectivity as a parameter. This file instantiates that parameter at
`DCAG.HProjective.IsHProjective`, discharging both of the parameter's side conditions, and then
measures what remains.

Tag 07RM itself, at Definition 01W8's projectivity `AlgebraicGeometry.IsProjective`, is proved
with no hypothesis beyond the source's:
`DCAG.QuasiProjectiveCompactification.exists_isOpenImmersion_isProjective_of_qcqs` in
`StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/Projective.lean`. Everything below
is about the H-projective reading, which is a different statement: `𝐏(ℰ) ⟶ S` need not be
H-projective over a base carrying no ample invertible module.

## The measurement: Tag 07RM at H-projectivity and part (2) of Tag 087S are the same theorem

`DCAG.HProjective.ProjectiveCompactification` is the hypothesis the sibling file
`library/SchemeTheory/MorphismsOfSchemes/HProjective/QuasiProjective.lean` introduced in order to
prove
part (2) of Tag 087S, and its docstring records it as "Tag 07RM composed with part (1) of Tag
087S". `DCAG.QuasiProjectiveCompactification.projectiveCompactification_iff` shows that
hypothesis is **equivalent** to the conclusion it was introduced to prove:

* forward is the sibling's `DCAG.HProjective.isHQuasiProjective_of_isQuasiProjective`;
* backward is
  `exists_isOpenImmersion_isHProjective_of_isHQuasiProjective`, which is half 2 of Tag 07RM's own
  proof — Mathlib's Tag 01RG applied to the quasi-compact immersion that H-quasi-projectivity
  already supplies, with `ℙⁿ_S` playing the role of `𝐏(E)`.

So naming `DCAG.HProjective.ProjectiveCompactification` bought nothing beyond part (2) itself,
and **one** theorem is missing here rather than two: either Tag 07RM at H-projectivity or part (2)
of Tag 087S, from which the other follows. The one remaining input is
`DCAG.QuasiProjectiveCompactification.ImmersionIntoProjective` at
`DCAG.HProjective.IsHProjective` (at `AlgebraicGeometry.IsProjective` it is the theorem
`DCAG.QuasiProjectiveCompactification.immersionIntoProjective_isProjective`), which
`immersionIntoProjective_isHProjective_of_hQuasiProjectiveOfQuasiProjective`
shows is itself no stronger than part (2).

## Main results

* `exists_isOpenImmersion_isHProjective_of_isHQuasiProjective`: **Tag 07RM's
  conclusion for an H-quasi-projective morphism, with no hypothesis at all.**

## References

* [Stacks Project, Tag 07RM](https://stacks.math.columbia.edu/tag/07RM)
* [Stacks Project, Tag 087S](https://stacks.math.columbia.edu/tag/087S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.QuasiProjectiveCompactification

/-! ### The two side conditions, at `DCAG.HProjective.IsHProjective` -/

/-- A closed immersion into an H-projective `S`-scheme is H-projective over `S`: this is the
hypothesis `hcomp` of `DCAG.QuasiProjectiveCompactification.exists_isOpenImmersion_isProjective`,
i.e. the source's "and `X' ⟶ S` is projective by definition". -/
theorem isHProjective_comp_of_isClosedImmersion {X' Y S : Scheme.{u}} (c : X' ⟶ Y) (q : Y ⟶ S)
    (hc : IsClosedImmersion c) (hq : DCAG.HProjective.IsHProjective q) :
    DCAG.HProjective.IsHProjective (c ≫ q) := by
  have := hc
  exact hq.comp_isClosedImmersion c

/-! ### Half 2 of Tag 07RM, unconditionally -/

/-- **Tag 07RM's conclusion for an H-quasi-projective morphism, with no hypothesis.** An
H-quasi-projective morphism factors as an open immersion followed by an H-projective morphism.

This is exactly half 2 of the source's proof of Tag 07RM: H-quasi-projectivity already supplies
a quasi-compact immersion over the base into `ℙⁿ_S`, which plays the role of `𝐏(E)`, so Tag 01RG
— Mathlib's `AlgebraicGeometry.IsImmersion.isImmersion_iff_exists_of_quasiCompact` — factors it
through a closed subscheme of `ℙⁿ_S`, and that subscheme is H-projective over the base. No
quasi-compactness or quasi-separatedness of the base is needed, and no ample module appears. -/
theorem exists_isOpenImmersion_isHProjective_of_isHQuasiProjective {X S : Scheme.{u}}
    {f : X ⟶ S} (hf : DCAG.HProjective.IsHQuasiProjective f) :
    ∃ (X' : Scheme.{u}) (i : X ⟶ X') (p : X' ⟶ S),
      IsOpenImmersion i ∧ DCAG.HProjective.IsHProjective p ∧ i ≫ p = f := by
  obtain ⟨n, i, hi, hic, hif⟩ := hf
  obtain ⟨X', j, c, hj, hc, hjc⟩ := exists_isOpenImmersion_isClosedImmersion i hi hic
  refine ⟨X', j, c ≫ (projectiveSpaceOver n S ↘ S), hj,
    isHProjective_comp_of_isClosedImmersion c _ hc (DCAG.HProjective.isHProjective_over n S), ?_⟩
  rw [← Category.assoc, hjc, hif]

/-- The converse: a quasi-compact morphism factoring as an open immersion followed by an
H-projective morphism is H-quasi-projective. This is the sibling file's
`DCAG.HProjective.isHQuasiProjective_comp_of_isHProjective` with the factorisation taken out of
an existential. -/
theorem isHQuasiProjective_of_exists_isOpenImmersion_isHProjective {X S : Scheme.{u}}
    {f : X ⟶ S} (hf : QuasiCompact f)
    (h : ∃ (X' : Scheme.{u}) (i : X ⟶ X') (p : X' ⟶ S),
      IsOpenImmersion i ∧ DCAG.HProjective.IsHProjective p ∧ i ≫ p = f) :
    DCAG.HProjective.IsHQuasiProjective f := by
  obtain ⟨X', i, p, hi, hp, rfl⟩ := h
  have := hi
  exact DCAG.HProjective.isHQuasiProjective_comp_of_isHProjective i hp hf

end DCAG.QuasiProjectiveCompactification

end
