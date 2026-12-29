/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Slice/RestrictionOfDerivedHoms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation

/-!
# Restricting a morphism of derived categories along an arrow of a ringed site

Let `(C, O)` be a ringed site and let `g : W ⟶ V` be an arrow of `C`.  Restriction of sheaves of
modules to a slice is transitive on the nose: restricting to the slice over `V` and then along
`g` *is* restricting to the slice over `W`, as functors.  So the same holds for the functors
induced on unbounded derived categories, and a morphism `K|_V ⟶ L|_V` can be restricted to a
morphism `K|_W ⟶ L|_W`.

This file records that restriction operation.  It is the map that must appear on the
derived-category side of any statement that an identification of the sections of a complex with
a group of morphisms is compatible with restriction — for instance the naturality in the object
of the site of [Stacks, Tag 0A94].  That naturality **is** carried, in
`Preliminaries.CohomologyOnSites.InternalHom.SectionsIsoOpenNaturalityDerived`, as
`AlgebraicGeometry.RingedSite.sheafHomSectionHomologyEquivDerivedCategoryHom_restrict`, with its
chain-level input in
`StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.SectionsIsoOpenNaturality`.  The
restriction map appearing there is stated at the derived-category objects of the *degreewise*
restrictions of two complexes, as
`AlgebraicGeometry.RingedSite.restrictDerivedSectionHom`, because that is the spelling
`AlgebraicGeometry.RingedSite.sheafHomSectionHomologyEquivDerivedCategoryHom` lands in.  The
comparison of that spelling with `AlgebraicGeometry.RingedSite.restrictDerivedHom` below — a
conjugation by `CategoryTheory.Functor.mapDerivedCategoryFactors` of the restriction functors
themselves — is
`AlgebraicGeometry.RingedSite.restrictDerivedHom_restrictDerivedSectionHom`, in the file named
above.

## Implementation notes

The composite `overFunctor V ⋙ overMap g` is definitionally `overFunctor W`, including the
additivity and exactness instances that `CategoryTheory.Functor.mapDerivedCategory` consumes.
That defeq is nevertheless **not** what
`AlgebraicGeometry.RingedSite.overMapDerivedCategoryRestrictIso` is built on: the comparison
`DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso` is composed with the derived action
of Mathlib's `SheafOfModules.overFunctorMap`, which is an honest natural isomorphism
`overFunctor V ⋙ overMap g ≅ overFunctor W`.

The reason is the same one recorded in the implementation notes of
`library/Preliminaries/ModulesOnSites/Sheaf/IteratedSlice.lean`. The defeq
is affordable where both sides are *functors* — `overFunctor V ⋙ overMap g = overFunctor W` and
`(overFunctor V ⋙ overMap g).mapDerivedCategory = (overFunctor W).mapDerivedCategory` each hold
by `rfl` inside the default heartbeat budget. It is **not** affordable at any statement that
compares the two spellings at an *object* of the derived category, or compares two morphisms
between such objects: `eqToHom`-against-`𝟙` at that level costs upwards of half a million
heartbeats (a million unfoldings of `CategoryTheory.Functor.obj` through `sheafCompose` and
`PresheafOfModules.pushforward₀`) against a budget of two hundred thousand. So a definition that
leaves the identification implicit cannot be *computed with* afterwards: every consumer that
needs the value of `(overMapDerivedCategoryRestrictIso X g).inv.app (DerivedCategory.Q.obj K)`
would have to pay that defeq.

Composing with `mapDerivedCategoryIsoOfNatIso` of `SheafOfModules.overFunctorMap` moves the
identification into a term, where it is a morphism of complexes applied degreewise — and there,
being a morphism of sheaves of modules, it is cheap. The two values of the comparison at the
image of a complex are then computed, without any crossing, by
`AlgebraicGeometry.RingedSite.overMapDerivedCategoryRestrictIso_inv_app_Q` and
`AlgebraicGeometry.RingedSite.overMapDerivedCategoryRestrictIso_hom_app_Q` of
`Preliminaries.CohomologyOnSites.InternalHom.SectionsIsoOpenNaturalityDerived`.
Do not "simplify" the definition back to a bare
`DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso`, and do not raise `maxHeartbeats`.

## References

* [Stacks Project, Tag 0A94](https://stacks.math.columbia.edu/tag/0A94)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard
  CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

variable (X : RingedSite.{u, u, u})

/-- Abelian sheaves on a slice of the site have a sheafification, which is what makes the derived
category of modules on that slice available. -/
local instance hasSheafifyOver (V : X.C) : HasSheafify (X.J.over V) AddCommGrpCat.{u} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat (X.J.over V)

/-- On a slice of the site the weak equivalences of abelian sheaves are the locally bijective
maps. -/
local instance wEqualsLocallyBijectiveOver (V : X.C) :
    (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{u, u, u} (X.J.over V)

/-- Restriction of modules along an arrow of the site is additive, being a pushforward. -/
local instance additiveOverMap {V W : X.C} (g : W ⟶ V) :
    (SheafOfModules.overMap.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g).Additive :=
  inferInstanceAs (SheafOfModules.pushforward.{u}
    ((Sheaf.pushforwardOverMapIso (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g).inv)).Additive

/-- Restriction of modules along an arrow of the site preserves finite limits. -/
local instance preservesFiniteLimitsOverMap {V W : X.C} (g : W ⟶ V) :
    PreservesFiniteLimits
      (SheafOfModules.overMap.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g) :=
  DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteLimits g

/-- Restriction of modules along an arrow of the site preserves finite colimits. -/
local instance preservesFiniteColimitsOverMap {V W : X.C} (g : W ⟶ V) :
    PreservesFiniteColimits
      (SheafOfModules.overMap.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) g) :=
  DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteColimits g

end AlgebraicGeometry.RingedSite

end
