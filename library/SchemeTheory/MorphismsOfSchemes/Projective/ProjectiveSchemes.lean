/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Projective/ProjectiveSchemes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.Morphisms.Projective.ProjectiveOverAmpleBase

/-!
# Projective morphisms over a base with an ample invertible sheaf

## Main definitions

* `AlgebraicGeometry.HasAmpleInvertibleSheaf`: a scheme has an ample invertible sheaf.

## Main results

* `AlgebraicGeometry.isProjective_iff_isProper_and_hasAmpleInvertibleSheaf`: a morphism to such a
  base is projective if and only if it is proper and its source has an ample invertible sheaf (Tag
  0B45, (1) ⟺ (5)).
* `AlgebraicGeometry.isProjective_comp_of_hasAmpleInvertibleSheaf`: over such a base a composite of
  projective morphisms is projective (Tag 0B46 (2)).

## References

* [Stacks Project, Tag 0B45](https://stacks.math.columbia.edu/tag/0B45)
* [Stacks Project, Tag 0B46](https://stacks.math.columbia.edu/tag/0B46)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Bases with an ample invertible sheaf -/

/-- A scheme **has an ample invertible sheaf** when some invertible sheaf of modules on it is
ample in the sense of [Stacks, Tag 01PS]. This is the hypothesis on the base throughout
[Stacks, Section 0B44]. -/
def HasAmpleInvertibleSheaf (S : Scheme.{u}) : Prop :=
  ∃ (L : S.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible S.toRingedSpace.presheaf
      (structureSheafRing
        S.toRingedSpace).property L),
    @AlgebraicGeometry.Scheme.Modules.IsAmple S L hL

/-- **Having an ample invertible sheaf, in the spelling Tag 0B45 is stated at.** The two
developments of Tag 01PS in this repository are `AlgebraicGeometry.Scheme.Modules.IsAmple`,
which `AlgebraicGeometry.HasAmpleInvertibleSheaf` is written at, and `DCAG.Ample.IsAmple`,
which `AlgebraicGeometry.isProjective_tfae_seven_of_exists_isAmple` is stated at; they agree
with no hypothesis by `DCAG.AmpleBridge.isAmple_iff_isAmple`, and the two invertibility
classes are one constant with proof-irrelevant sheaf conditions, so the witness transports
unchanged. -/
theorem hasAmpleInvertibleSheaf_iff (S : Scheme.{u}) : HasAmpleInvertibleSheaf.{u} S ↔
    ∃ (M : S.Modules) (hM : DCAG.Ample.IsInvertibleModule S M),
      letI : DCAG.Ample.IsInvertibleModule S M := hM
      DCAG.Ample.IsAmple S M := by
  constructor
  · rintro ⟨L, hL, h⟩
    exact ⟨L, hL, (DCAG.AmpleBridge.isAmple_iff_isAmple S L).mpr h⟩
  · rintro ⟨M, hM, h⟩
    exact ⟨M, hM, (DCAG.AmpleBridge.isAmple_iff_isAmple S M).mp h⟩

/-! ### The criteria of Tag 0B45 that the clauses consume -/

/-- **Stacks Project, Tag 0B45, conditions (1) ⟺ (5).** Over a base carrying an ample invertible
sheaf, a morphism is projective if and only if it is proper and its source carries an ample
invertible sheaf.

This is `AlgebraicGeometry.isProjective_tfae_seven_of_exists_isAmple` read between its first and
fifth entries, with `AlgebraicGeometry.hasAmpleInvertibleSheaf_iff` putting the ample sheaf on
the source into the spelling of this file. -/
@[sga "6 VIII 3.1" "more general"]
theorem isProjective_iff_isProper_and_hasAmpleInvertibleSheaf {X S : Scheme.{u}} (f : X ⟶ S)
    (hS : HasAmpleInvertibleSheaf.{u} S) :
    IsProjective f ↔ IsProper f ∧ HasAmpleInvertibleSheaf.{u} X :=
  ((isProjective_tfae_seven_of_exists_isAmple f
      ((hasAmpleInvertibleSheaf_iff S).mp hS)).out 1 5).trans
    (and_congr_right fun _ => (hasAmpleInvertibleSheaf_iff X).symm)

/-! ### Clause (2): composition -/

/-- **Stacks Project, Tag 0B46, clause (2).** Let `S` carry an ample invertible sheaf. If
`f : X ⟶ S` is projective and `g : Y ⟶ X` is projective, then `g ≫ f : Y ⟶ S` is projective.

This is the source's proof. Condition (5) of Tag 0B45 at the base `S` makes `f` proper with `X`
carrying an ample invertible sheaf; the same condition at the base `X` makes `g` proper with `Y`
carrying an ample invertible sheaf; a composition of proper morphisms is proper (Tag 01W3); and
condition (5) read backwards at the base `S` returns projectivity of `g ≫ f`. Condition (5) is
part of the unconditional cycle of Tag 0B45, so nothing is assumed. -/
@[stacks 0B46 "composition"]
theorem isProjective_comp_of_hasAmpleInvertibleSheaf
    {X Y S : Scheme.{u}} (g : Y ⟶ X) (f : X ⟶ S)
    (hS : HasAmpleInvertibleSheaf S) (hf : IsProjective f) (hg : IsProjective g) :
    IsProjective (g ≫ f) := by
  obtain ⟨hfproper, hX⟩ := (isProjective_iff_isProper_and_hasAmpleInvertibleSheaf f hS).mp hf
  obtain ⟨hgproper, hY⟩ := (isProjective_iff_isProper_and_hasAmpleInvertibleSheaf g hX).mp hg
  exact (isProjective_iff_isProper_and_hasAmpleInvertibleSheaf (g ≫ f) hS).mpr
    ⟨inferInstance, hY⟩

/-! ### Clause (5) over an arbitrary base -/

end AlgebraicGeometry

end
