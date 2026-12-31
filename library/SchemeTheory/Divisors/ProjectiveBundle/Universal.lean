/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/Universal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.InvertibleQuotient.EpiIso
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalBaseChange
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf

/-!
# Universal tautological data: an inhabitant, and the obstruction at rank one

`DCAG.RelativeProj.TautologicalDatum.IsUniversal` is the hypothesis under which
`library/SchemeTheory/Divisors/ProjectiveBundle/Sections.lean` builds Tag 0B3V's bijection
between the sections of `π : 𝐏(F) ⟶ X` and the invertible quotients of `F`. Six declarations
there are quantified over it. This file inhabits it, and measures exactly what inhabiting it
costs for the canonical datum of an invertible module.

**An inhabitant.** Over a scheme with no points every tautological datum is universal, with no
hypothesis on the datum or on the module: the projection `π` is an isomorphism because its
target is empty, so `π` has exactly one section, and sheaves of modules over a scheme with no
points have a single morphism between any two objects, so every invertible quotient is
classified by that section. Specialising to the structure sheaf of the empty scheme gives an
unconditional term, `DCAG.RelativeProj.isUniversal_tautologicalDatumUnit_empty`.

**What that inhabitant does not reach.** It is degenerate on purpose, and the degeneracy is
recorded rather than left for a reader to discover: over an empty scheme the sections of `π`
form a one-element type (`DCAG.RelativeProj.unique_sections_of_isEmpty`) and so do the
isomorphism classes of invertible quotients
(`DCAG.RelativeProj.subsingleton_invertibleQuotientClass_of_isEmpty`), so the bijection is
between two singletons and no projective-space content is exercised.

**The obstruction for a scheme with points.** For the canonical datum of an invertible module,
`DCAG.RelativeProj.TautologicalDatum.ofInvertible`, the universal surjection is the identity,
so the pulled-back tautological map is an isomorphism and the relation *`σ` classifies `Q`* does
not mention `σ` at all: it says exactly that `Q.q` is an isomorphism
(`DCAG.RelativeProj.TautologicalDatum.classifies_ofInvertible_iff`). Hence `IsUniversal` for
that datum is *equivalent* to the conjunction of three statements about `X` and `F` and nothing
else (`DCAG.RelativeProj.TautologicalDatum.isUniversal_ofInvertible_iff`):

1. every invertible quotient of `F` is an isomorphism;
2. `π` has a section;
3. `π` has at most one section.

Both directions are proved, so these are not sufficient conditions chosen for convenience:
nobody can inhabit `IsUniversal` at a canonical rank-one datum without them.

**And item 1 is a theorem**, `DCAG.Divisors.isIso_q_of_isInvertible`, so the obstruction is
items 2 and 3 alone: `DCAG.RelativeProj.TautologicalDatum.isUniversal_ofInvertible_iff_sections`
says that for the canonical datum of an invertible module, `IsUniversal` **is** the statement that
`π : 𝐏(F) ⟶ X` has exactly one section. That is the identification of `𝐏(F)` with `X` on
`X`-points, and it is the single thing a non-degenerate inhabitant needs.

## Main definitions

* `DCAG.Modules.isoOfIsEmpty`: any two sheaves of modules over a scheme with no points are
  isomorphic.

## Main results

* `DCAG.Modules.subsingleton_sections_of_isEmpty`: the sections of a sheaf of modules over a
  scheme with no points form a subsingleton, the ring of sections of the structure sheaf over
  the only open being the zero ring.
* `DCAG.Modules.subsingleton_hom_of_isEmpty`: there is at most one morphism between two
  sheaves of modules over a scheme with no points.
* `DCAG.RelativeProj.TautologicalDatum.isUniversal_of_isEmpty`: **every tautological datum
  over a scheme with no points is universal.** No hypothesis on the datum or the module.

## Implementation notes

**Why the empty scheme and not an invertible module over a scheme with points.** Items 2 and 3
of `isUniversal_ofInvertible_iff` together say that `π : 𝐏(F) ⟶ X` is a bijection on `X`-points,
which for invertible `F` is the identification of `𝐏(F)` with `X`. Nothing in this repository
constructs that identification or any consequence of it: of the occurrences of
`DCAG.RelativeProj.Situation.relativeProjToBase` in the two Lean trees, none asserts it to be
an isomorphism, a monomorphism or an epimorphism. Over a scheme with no points `π` is an
isomorphism because its target has no points, and that is the whole reason the inhabitant is
there.

**The degeneracy of the empty-scheme witness, and the two subsingleton statements.**
`subsingleton_invertibleQuotientClass_of_isEmpty` is for an *arbitrary* module over a scheme with
no points; `DCAG.Divisors.subsingleton_invertibleQuotientClass_of_isInvertible` is for an
*invertible* module over an arbitrary scheme. Neither implies the other, so they are not
duplicates, and the empty-scheme one is what records how little the witness reaches.

**The one wall crossed, and the shape of the cure.** `(ofInvertible X F hF).twist` and
`(Scheme.Modules.pullback π).obj F` are equal only by unfolding the structure instance, the
wall `TautologicalBaseChange.lean` records at three sites. So `rw [ofInvertible_univ]` inside
`IsIso ((ofInvertible X F hF).pullbackQuotientMap σ hσ)` fails — *"not type-correct under the
`implicit` transparency level"*, with the real error an application type mismatch between the
two spellings of the twist. The cure is the declared type: `isIso_univ_ofInvertible` is
`inferInstanceAs (IsIso (𝟙 _))` at the written-out spelling, and with it in context
`unfold pullbackQuotientMap; infer_instance` goes through, exactly as
`epi_pullbackQuotientMap` does in `Sections.lean`.

**Morphisms are compared on sections, not on stalks.** `Subsingleton Γ(X, ⊥)` is Mathlib's, the
structure sheaf of any scheme having the zero ring as its sections over the empty open; a scheme
with no points has `⊥` as its only open, and `Module.subsingleton` carries the triviality to the
sections of any module. `AlgebraicGeometry.Scheme.Modules.hom_ext` then compares two morphisms
open by open. No stalk, no sheaf condition and no local triviality enters.

**No `@[stacks 0B3V]` attribute is attached.** The tag's bijection is registered on
`DCAG.RelativeProj.projectiveBundleSectionsEquiv` of
`StacksFrontier/AlgebraicGeometry/ProjectiveBundle/ClassifiesDescent.lean`, the unconditional
bijection at the bundle's own tautological datum; what is proved here is a *degenerate*
inhabitant of `IsUniversal` for an arbitrary datum over a scheme with no points, and a
characterisation of that hypothesis at rank one. Both carry hypotheses the tag does not.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace DCAG.Modules

/-- **The sections of a sheaf of modules over a scheme with no points are trivial.** The only
open of such a scheme is `⊥`, over which the structure sheaf has the zero ring as its sections,
and a module over the zero ring is trivial. -/
theorem subsingleton_sections_of_isEmpty (X : Scheme.{u}) [IsEmpty X] (M : X.Modules)
    (U : X.Opens) : Subsingleton Γ(M, U) := by
  obtain rfl : U = ⊥ := le_bot_iff.mp fun x _ => isEmptyElim (α := X) x
  exact Module.subsingleton Γ(X, ⊥) _

/-- **There is at most one morphism between two sheaves of modules over a scheme with no
points**, two morphisms agreeing on the sections over every open. -/
theorem subsingleton_hom_of_isEmpty (X : Scheme.{u}) [IsEmpty X] (M N : X.Modules) :
    Subsingleton (M ⟶ N) := by
  refine ⟨fun f g => Scheme.Modules.hom_ext f g fun U => ?_⟩
  ext x
  exact (subsingleton_sections_of_isEmpty X N U).elim _ _

/-- **Any two sheaves of modules over a scheme with no points are isomorphic**, the zero
morphisms being mutually inverse because there is no other morphism to be. -/
def isoOfIsEmpty (X : Scheme.{u}) [IsEmpty X] (M N : X.Modules) : M ≅ N :=
  letI := subsingleton_hom_of_isEmpty X M M
  letI := subsingleton_hom_of_isEmpty X N N
  { hom := 0
    inv := 0
    hom_inv_id := Subsingleton.elim _ _
    inv_hom_id := Subsingleton.elim _ _ }

end DCAG.Modules

namespace DCAG.RelativeProj

open DCAG.Divisors

variable {X : Scheme.{u}} {F : X.Modules} [F.IsQuasicoherent]

/-- **Every tautological datum over a scheme with no points is universal.** The projection
`π : 𝐏(F) ⟶ X` is an isomorphism, its target having no points, so it has exactly one section;
and any two sheaves of modules on such a scheme are isomorphic by a unique morphism, so that
section classifies every invertible quotient. -/
instance TautologicalDatum.isUniversal_of_isEmpty [IsEmpty X] (D : TautologicalDatum X F) :
    D.IsUniversal where
  exists_classifies Q := by
    refine ⟨inv (projectiveBundleToBase X F), IsIso.inv_hom_id _, ?_⟩
    refine (D.classifies_iff _ _ Q).mpr ⟨DCAG.Modules.isoOfIsEmpty X _ _, ?_⟩
    exact (DCAG.Modules.subsingleton_hom_of_isEmpty X F Q.L).elim _ _
  eq_of_classifies σ σ' hσ hσ' _ _ _ :=
    (cancel_mono (projectiveBundleToBase X F)).mp (by rw [hσ, hσ'])

end DCAG.RelativeProj

end
