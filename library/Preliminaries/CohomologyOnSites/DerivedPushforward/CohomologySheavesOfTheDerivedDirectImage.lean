/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/CohomologySheavesOfTheDerivedDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPushforward.LerayForUnboundedSections
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.ModulesOnSites.Sites.Cohomology.Localization.DerivedDirectImageAndRestriction
import Preliminaries.Tags.StacksAttribute

/-!
# Cohomology sheaves of the unbounded derived direct image on a site

Let `f : (C, O_C) ⟶ (D, O_D)` be a morphism of ringed sites given by the continuous functor
`u : D ⥤ C` and let `K` be an object of the unbounded derived category `D(O_C)`. Then the `i`-th
cohomology sheaf of `Rf_* K` is the sheaf associated to the presheaf

`V ↦ H^i(u(V), K) = H^i(V, Rf_* K)`,

which is [Stacks, Tag 0D6I]. The presheaf is `derivedPushforwardCohomologyPresheaf`: it is the
degree-`i` cohomology of derived sections of `Rf_* K` taken over all objects of `D` at once, so
its restriction maps are part of the construction and not only its values on objects.

## Main results

* `higherDirectImageIsoSheafifyCohomologyPresheaf` (associated sheaf): the `i`-th cohomology
  sheaf of `Rf_* K` is the sheafification of that presheaf, naturally in `K`.
* `derivedPushforwardCohomologyPresheafEvaluationIso` (values on objects of the target site): the
  value of that presheaf on `V` is `H^i(V, Rf_* K)`.
* `cohomologyOverObjectPushforwardIso` (the displayed equality): the identification
  `H^i(u(V), K) = H^i(V, Rf_* K)`.
* `derivedPushforwardCohomologyPresheafSourceValueIso` (values on objects of the target site read
  on the source site): the value of that presheaf on `V` is `H^i(u(V), K)`, which is the
  description of the presheaf the source displays.

None of the four carries the `@[stacks 0D6I]` attribute. Each is one clause of the tag, and the
last two carry a hypothesis the source does not have; the tag is stated whole and without that
hypothesis in the sibling module
`CohomologySheavesOfTheDerivedDirectImageUnconditional.lean`, as
`cohomologySheavesOfTheDerivedDirectImage`, which is assembled from the first two of these and
from the hypothesis-free replacements for the last two.

## Implementation notes

All statements are natural isomorphisms of functors on `D(O_C)` rather than families of
isomorphisms indexed by `K`, so they retain the naturality the source leaves implicit.

The two halves of the source's proof are already available and are not redone. The sheafification
half and the identification of the values of the cohomology presheaf with hypercohomology over an
object are [Stacks, Tag 0BKV] on the target site,
`DCAG.Cohomology.SiteCohomologyPresheaf.sheafificationCohomologyPresheafIso` and
`cohomologyPresheafEvaluationIso`; the only work there is composing them with `Rf_*`, and those
two clauses are therefore unconditional. The displayed equality `H^i(u(V), K) = H^i(V, Rf_* K)` is
`H^i` of [Stacks, Tag 0D6I]'s input [Stacks, Tag 0D6H], available as
`DCAG.Cohomology.LerayUnbounded.derivedSectionsOverObjectPushforwardIso`.

**The two clauses below that use that input carry a hypothesis, and they no longer have to.**
The version of Tag 0D6H available when this module was written was proved from [Stacks, Tag 093Y]
— degreewise `f_*` carries K-injective complexes to K-injective complexes — which is not a
hypothesis of the source, so `cohomologyOverObjectPushforwardIso` and
`derivedPushforwardCohomologyPresheafSourceValueIso` take it as the named hypothesis `h093Y`,
exactly as that Tag 0D6H does, and `…OfFlat` discharges it for a flat morphism of ringed sites by
`DCAG.Cohomology.LerayUnbounded.isKInjective_pushforwardTopos_of_flat`.

The clause of Tag 0D6H on sections over an object is now available for an arbitrary morphism of
ringed sites, as
`DCAG.Cohomology.LerayUnbounded.derivedSectionsOverObjectPushforwardIsoGeneral` — not by
proving Tag 093Y, but by corepresenting `Γ(V, -)` by `j_{V!} O_V` and testing on a K-injective
resolution, which needs no preservation of K-injectivity at all. The hypothesis-free forms of
the two clauses, and the statement of the whole tag, are therefore in the sibling module
`CohomologySheavesOfTheDerivedDirectImageUnconditional.lean`; the declarations here are kept
because they are what the existing consumers apply, `derivedPushforwardCohomologyPresheaf` and
the two unconditional clauses being shared between the two modules.

The three universes of the ringed sites are collapsed, as they are in
`AlgebraicGeometry.RingedSite.Hom` and throughout the unbounded derived development on sites.

## References

* [Stacks Project, Tag 0D6I](https://stacks.math.columbia.edu/tag/0D6I)
* [Stacks Project, Tag 0D6H](https://stacks.math.columbia.edu/tag/0D6H)
* [Stacks Project, Tag 0BKV](https://stacks.math.columbia.edu/tag/0BKV)
* [Stacks Project, Tag 093Y](https://stacks.math.columbia.edu/tag/093Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (derivedPushforward)
open DCAG.Cohomology.Localization (derivedSectionsOverObject)
open DCAG.Cohomology.SiteCohomologyPresheaf
  (derivedSectionsPresheaf sheafificationCohomologyPresheafIso cohomologyPresheafEvaluationIso)

namespace DCAG.Cohomology.UnboundedHigherDirectImageOnSites

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat

variable {X Y : RingedSite.{u, u, u}} (f : RingedSite.Hom X Y)

attribute [local instance] AlgebraicGeometry.RingedSite.Hom.pushforwardTopos_additive

/-- **The associated-sheaf clause of Stacks 0D6I.** The `i`-th cohomology sheaf of `Rf_* K` is the
sheaf associated to the presheaf `V ↦ H^i(V, Rf_* K)`, naturally in `K`.

This is Tag 0BKV on the target site — the cohomology sheaf of an object of `D(O_D)` is the
sheafification of its cohomology presheaf — composed with `Rf_*`. One clause of the tag, so it
carries no attribute: the tag is stated whole as
`cohomologySheavesOfTheDerivedDirectImage`, which has this as its first component. -/
def higherDirectImageIsoSheafifyCohomologyPresheaf (i : ℤ) :
    derivedPushforward.{u} f.toRingedToposSiteHom ⋙
        DerivedCategory.homologyFunctor
          (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) i ≅
      derivedPushforward.{u} f.toRingedToposSiteHom ⋙ derivedSectionsPresheaf Y ⋙
        DerivedCategory.homologyFunctor
          (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj) i ⋙
        PresheafOfModules.sheafification (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj) :=
  (Functor.isoWhiskerLeft (derivedPushforward.{u} f.toRingedToposSiteHom)
    (sheafificationCohomologyPresheafIso Y i)).symm

/-- **The clause of Stacks 0D6I on values on objects of the target site.** The value on `V ∈ D` of
the presheaf `derivedPushforwardCohomologyPresheaf` is the hypercohomology `H^i(V, Rf_* K)`,
naturally in `K`.

This is Tag 0BKV on the target site, composed with `Rf_*`. One clause of the tag, so it carries
no attribute: the tag is stated whole as `cohomologySheavesOfTheDerivedDirectImage`, which has
this as its third component. -/
def derivedPushforwardCohomologyPresheafEvaluationIso (V : Y.C) (i : ℤ) :
    derivedPushforward.{u} f.toRingedToposSiteHom ⋙ derivedSectionsPresheaf Y ⋙
        DerivedCategory.homologyFunctor
          (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj) i ⋙
        PresheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj
          (Opposite.op V) ⋙
        forget₂
          (ModuleCat.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj.obj (Opposite.op V)))
          AddCommGrpCat.{u} ≅
      derivedPushforward.{u} f.toRingedToposSiteHom ⋙ derivedSectionsOverObject Y V ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} i :=
  Functor.isoWhiskerLeft (derivedPushforward.{u} f.toRingedToposSiteHom)
    (cohomologyPresheafEvaluationIso Y V i)

/-- **The displayed equality of Stacks 0D6I, over a carried hypothesis.** Cohomology over `u(V)`
on the source site agrees with cohomology over `V` after the unbounded derived direct image:
`H^i(u(V), K) = H^i(V, Rf_* K)`, naturally in `K`. This is `H^i` applied to the isomorphism of
Tag 0D6H.

The hypothesis `h093Y` is Tag 093Y for `f` — degreewise direct image carries K-injective complexes
of `O_C`-modules to K-injective complexes of `O_D`-modules. It is not a hypothesis of the source:
it is the input the first proof of Tag 0D6H in this library rested on. No attribute, for that
reason and because this is one clause of the tag; the hypothesis-free form is
`cohomologyOverObjectPushforwardIsoGeneral`, and the tag is stated whole as
`cohomologySheavesOfTheDerivedDirectImage`. See `cohomologyOverObjectPushforwardIsoOfFlat` for
the flat case, in which `h093Y` is discharged from flatness instead. -/
def cohomologyOverObjectPushforwardIso (V : Y.C) (i : ℤ)
    (h093Y : ∀ (I : CochainComplex
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ), I.IsKInjective →
      CochainComplex.IsKInjective
        ((f.toRingedToposSiteHom.pushforwardTopos.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)) :
    derivedSectionsOverObject X (f.u.obj V) ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} i ≅
      derivedPushforward.{u} f.toRingedToposSiteHom ⋙ derivedSectionsOverObject Y V ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} i :=
  Functor.isoWhiskerRight
    (DCAG.Cohomology.LerayUnbounded.derivedSectionsOverObjectPushforwardIsoOfKInjective
      f V h093Y).symm
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} i)

/-- **The clause of Stacks 0D6I on values read on the source site, over a carried hypothesis.**
The value on `V ∈ D` of the presheaf `derivedPushforwardCohomologyPresheaf` is the hypercohomology
`H^i(u(V), K)` over `u(V)` on the source site, naturally in `K`. This is the description of the
presheaf that the source displays.

It is `H^i(V, Rf_* K)` by Tag 0BKV on the target site, and that is `H^i(u(V), K)` by
`cohomologyOverObjectPushforwardIso`; the hypothesis `h093Y` is the one of that lemma, and is not
a hypothesis of the source. No attribute, for that reason and because this is one clause of the
tag; the hypothesis-free form is
`derivedPushforwardCohomologyPresheafSourceValueIsoGeneral`, and the tag is stated whole as
`cohomologySheavesOfTheDerivedDirectImage`. -/
def derivedPushforwardCohomologyPresheafSourceValueIso (V : Y.C) (i : ℤ)
    (h093Y : ∀ (I : CochainComplex
        (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ), I.IsKInjective →
      CochainComplex.IsKInjective
        ((f.toRingedToposSiteHom.pushforwardTopos.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj I)) :
    derivedPushforward.{u} f.toRingedToposSiteHom ⋙ derivedSectionsPresheaf Y ⋙
        DerivedCategory.homologyFunctor
          (PresheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj) i ⋙
        PresheafOfModules.evaluation (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj
          (Opposite.op V) ⋙
        forget₂
          (ModuleCat.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj.obj (Opposite.op V)))
          AddCommGrpCat.{u} ≅
      derivedSectionsOverObject X (f.u.obj V) ⋙
        DerivedCategory.homologyFunctor AddCommGrpCat.{u} i :=
  derivedPushforwardCohomologyPresheafEvaluationIso f V i ≪≫
    (cohomologyOverObjectPushforwardIso f V i h093Y).symm

end DCAG.Cohomology.UnboundedHigherDirectImageOnSites

end
