/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleCohomologyBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import SchemeTheory.EtaleCohomology.FppfEtaleComparison.ModuleHigherVanishing

/-!
# From abelian sheaf cohomology to module-valued derived sections on a space's small étale site

Let `F` be an algebraic space over a scheme `S` contained in a big fppf site `B`.  Cohomology on
its small étale site is `CategoryTheory.Sheaf.H'`, and every criterion in this tree that produces
a vanishing of it — the Čech criterion of [Stacks, Tag 03F9] among them — needs the category of
abelian sheaves on the site to have enough injectives, and needs `Ext` groups to exist there.
Both are proved, at the coefficient universe `u` of the schemes, in
`CohomologyOfAlgebraicSpaces/Spaces/AffineChartCohomologyVanishing.lean`:
`AlgebraicGeometry.Space.enoughInjectives_sheaf_smallEtale` and
`AlgebraicGeometry.Space.hasExt_sheaf_smallEtale`, with their projection-spelling companions
`AlgebraicGeometry.Space.enoughInjectives_sheaf_smallEtaleRingedSite` and
`AlgebraicGeometry.Space.hasExt_sheaf_smallEtaleRingedSite`, and the module pair
`AlgebraicGeometry.Space.enoughInjectives_modules` and `AlgebraicGeometry.Space.hasExt_modules`.
They are declared there as `local` instances, so they are instances nowhere else; files that
need them arm them with `attribute [local instance]`.

This file crosses from abelian sheaf cohomology to the module-valued derived sections over an
object, which is the shape every quasi-coherent consumer in this tree asks for.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.isZero_rightDerived_moduleEvaluation_of_isZero_H'_chgUniv`:
  the same from a vanishing measured at any other `Ext` universe, which is the form the
  Čech-theoretic results supply.

## Implementation notes

The general comparison is
`DCAG.Cohomology.ModuleDirectImageOnACover.isZero_rightDerived_evaluation_of_isZero_H'`
(`library/SchemeTheory/EtaleCohomology/FppfEtaleComparison/ModuleHigherVanishing.lean`),
which takes its topology and sheaf of rings as *explicit* arguments and so needs no restating.
Three things have to be right for it to apply at the small étale site of an algebraic space,
whose objects lie in `Type (u + 1)` while its morphisms, structure rings and modules all lie
in `Type u`.

* The `Ext` universe must be written `u + 1`, **not** `max (u + 1) u`.  The two are the same
  universe, but instance search matches a carried `HasExt` only against the normalised form;
  given the `max` form it ignores the hypothesis and re-derives `HasExt` from scratch until the
  `synthInstance` heartbeat limit, reporting `failed to synthesize … HasSmallLocalizedHom`.
* The carried `HasExt` and `EnoughInjectives` must sit at the **projection** spelling
  `(smallEtaleRingedSite … ).J`, which is the topology the sheaf
  `(SheafOfModules.toSheaf (RingedSite.ringSheaf …)).obj M` of the hypothesis actually lives on.
  `enoughInjectives_sheaf_smallEtale` and `hasExt_sheaf_smallEtale` are stated at the reduced
  spelling `SmallEtale.topology`, so they must be introduced through a type *ascription* at the
  projection spelling: instance search unfolds neither the projection nor the `def`
  `AlgebraicGeometry.Space.smallEtaleRingedSite`, while the ascription is checked at default
  transparency and goes through.
* `attribute [local instance 5000] SheafOfModules.instAbelian` is required, and is the whole of
  what used to be recorded here as an irreducible universe clash on the module side.  No
  universe constraint has to be relaxed.  The tree's own global instance
  `DCAG.Cohomology.SiteModules.moduleSheavesAbelian`
  (`library/Preliminaries/CohomologyOnSites/Modules/CohomologyOfModules.lean`) states
  `Abelian (SheafOfModules.{max u v r w} O)` for a site with objects in `Type u` and morphisms
  in `Type v`; being declared after Mathlib's `SheafOfModules.instAbelian` at the same priority
  it is tried first, and it pins the module universe to `max (u + 1) u ?w`, which is at least
  `u + 1` and so can never be the `u` this site's modules live in.  Instance search then
  reports `stuck at solving universe constraint  max (u + 1) ?w =?= u`, and the same instance
  blocks `EnoughInjectives`, `HasInjectiveResolutions` and `IsGrothendieckAbelian` downstream of
  it.  Raising `SheafOfModules.instAbelian` above it is what nineteen other modules of this tree
  do, among them
  `library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModulesGlobalSections.lean` and
  `CohomologyOfAlgebraicSpaces/Spaces/AffineHigherPushforwardVanishing.lean`, and with it in
  force the module universe stays pinned at `u` *and* the abelian-sheaf `Ext` datum may sit in
  the same statement.

The two sheafification instances at the unsliced projection spelling that this file used to
restate are `AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify` and
`AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective` of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModulesAbelian.lean`, imported
here; the copies carried
here were verbatim duplicates of those, down to the `change`-then-`infer_instance` proof, and
are gone.

No `@[stacks]` attribute is claimed.  Nothing here proves a vanishing: every result below turns
a vanishing of abelian sheaf cohomology into a vanishing of module-valued cohomology.

## References

* [Stacks Project, Tag 03F9](https://stacks.math.columbia.edu/tag/03F9)
* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

attribute [local instance 5000] SheafOfModules.instAbelian

universe u w

namespace AlgebraicGeometry.Space.SmallEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### From abelian sheaf cohomology to the module-valued derived sections -/

section Bridge

open DCAG.Cohomology.ModuleDirectImageOnACover

variable (hF : IsAlgebraicSpace B S hS F)

/-- **The same bridge from a vanishing measured at any other `Ext` universe.**  This is the form
the Čech-theoretic vanishing results of this tree supply, their `Ext` universe being the
morphism universe of the site rather than the one enlarged by its objects; the choice is
immaterial by `DCAG.Cohomology.ModuleDirectImageOnACover.isZero_sheafCohomology_chgUniv`. -/
theorem isZero_rightDerived_moduleEvaluation_of_isZero_H'_chgUniv
    [HasExt.{w} (Sheaf (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{u})]
    (U : SmallEtale B S hS F) (p : ℕ) (M : Modules.{u, u} B S hS F hF) :
    have := enoughInjectives_modules B S hS F hF
    IsZero (Sheaf.H'.{w} ((SheafOfModules.toSheaf.{u}
        (ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj M) (p + 1) U) →
      IsZero (((SheafOfModules.evaluation
        (ringSheaf (smallEtaleRingedSite B S hS F hF).O)
        (op U)).rightDerived (p + 1)).obj M) := by
  intro _ h
  have : HasExt.{u + 1} (Sheaf (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{u}) :=
    hasExt_sheaf_smallEtale B S hS F
  have : EnoughInjectives (Sheaf (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{u}) :=
    enoughInjectives_sheaf_smallEtale B S hS F
  have := enoughInjectives_modules B S hS F hF
  have := hasExt_modules B S hS F hF
  exact isZero_rightDerived_evaluation_of_isZero_H'_chgUniv.{u + 1, u, w}
    (smallEtaleRingedSite B S hS F hF).J
    (ringSheaf (smallEtaleRingedSite B S hS F hF).O) U p M h

end Bridge

end AlgebraicGeometry.Space.SmallEtale

end
