/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedSheafHomSliceModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedRestrictionToOpens
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion

/-!
# Restriction of the derived internal Hom to an open subscheme, in Mathlib's idiom

Let `X` be a scheme and `U ⊆ X` an open subscheme. [Stacks, Tag 08DL] says that the derived
internal Hom commutes with restriction to `U`, and the library carries that statement for the
*slice site* `Opens X / U`: `DCAG.SheafOfModules.derivedSheafHomRestrictionIso` identifies

`RSheafHom_{𝒪_X}(K, L)|_U ≅ RSheafHom_{𝒪_U}(K|_U, L|_U)`

where `(-)|_U` is `DCAG.SheafOfModules.derivedRestrict`, the functor induced on derived
categories by `SheafOfModules.overFunctor`, and `𝒪_U`-modules are modelled as modules over
`X.ringCatSheaf.over U`.

A consumer who wants to pass from `X` to the *open subscheme* `U.toScheme` — to recognize `U` as
`Spec Γ(X, U)` when `U` is affine, say — works instead with Mathlib's
`AlgebraicGeometry.Scheme.Modules.restrictFunctor U.ι`, whose target is `U.toScheme.Modules`.
This file supplies the missing comparison between the two models on derived categories, and
rereads the slice-site comparison of Stacks 08DL through it.

At the level of abelian categories the comparison is Mathlib's
`AlgebraicGeometry.Scheme.Modules.overFunctorEquiv`: restriction to the slice site followed by
the equivalence `AlgebraicGeometry.Scheme.Modules.overEquiv` between the slice-site model and
the open-subscheme model is restriction along `U.ι`. All three functors are exact, so that
isomorphism is carried to derived categories by
`CategoryTheory.Functor.mapDerivedCategoryCompIsoOfCompIso`.

## Main definitions

* `DCAG.SheafOfModules.derivedOverFunctorEquiv`: **the model comparison on derived
  categories.** Derived restriction to the slice site over `U`, followed by the equivalence
  between the slice-site and open-subscheme models of `𝒪_U`-modules, is the derived restriction
  along the open immersion `U.ι`.
* `DCAG.SheafOfModules.derivedSheafHomSchemeRestriction`: the comparison of Stacks 08DL with
  its left-hand side read in the open-subscheme model, i.e. the restriction along `U.ι` of
  `RSheafHom_{𝒪_X}(K, L)`.

## What is not proved

This is a change of model for the *restriction functor*, not for the derived internal Hom. The
right-hand side of `derivedSheafHomSchemeRestriction` is still the derived internal Hom of the
slice site `Opens X / U`, carried into the open-subscheme model by the equivalence `overEquiv`;
it is *not* `DCAG.SheafOfModules.derivedSheafHom U.toScheme.sheaf` applied to the restricted
arguments. Identifying the two needs the derived internal Hom to be invariant under the
equivalence of ringed sites underlying `overEquiv`.

**The abelian-level half of that is available.** It is a transport of
`AlgebraicGeometry.RingedSite.internalHomSheaf` along an arbitrary equivalence of ringed sites,
generalizing `DCAG.SheafOfModules.InternalHom.internalHomOverIso` ([Stacks, Tag 0E8H]) from
restriction to a slice site; it is
`DCAG.SheafOfModules.InternalHom.siteEquivInternalHomIso`, whose hypotheses are exactly the
data of `SheafOfModules.pushforwardPushforwardEquivalence` — which `overEquiv` is — with
`DCAG.SheafOfModules.InternalHom.siteEquivInternalHomIsoOfIso` the form taking only an
invertible structure map, and `DCAG.SheafOfModules.InternalHom.siteEquivInternalHomIso_hom_app`
pinning it on sections. What is still missing is the derived-level statement, which would follow
the pattern of `AlgebraicGeometry.RingedSite.derivedHomRestriction`. Until that exists, nothing
here states Stacks 08DL for the derived internal Hom of the scheme `U.toScheme`, and nothing
here carries a `@[stacks]` attribute.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules` is a `def`, not an `abbrev`, while
`DCAG.SheafOfModules.StructureSheafModules Rc` and `SheafOfModules X.ringCatSheaf` are
`abbrev`s. The three spellings of the category of `𝒪_X`-modules are therefore definitionally but
not reducibly equal, so instance synthesis for a functor written in one spelling fails while the
other is in force. Every exactness instance of `derivedOverFunctorEquiv` is consequently
supplied as a term, as in
`AlgebraicGeometry.RingedSpace.derivedRestrictModulesIsoRestrictFunctor`.

`X.ringCatSheaf` and `DCAG.SheafOfModules.structureSheaf X.sheaf` are the same term — both are
`(sheafCompose _ (forget₂ CommRingCat RingCat)).obj X.sheaf` — so the statements of
`library/Preliminaries/CohomologyOfSheaves/InternalHom/DerivedRestrictionToOpens.lean` apply to a
scheme's structure sheaf with no comparison layer.

## References

* [Stacks Project, Tag 08DL](https://stacks.math.columbia.edu/tag/08DL)
* [Stacks Project, Tag 0E8H](https://stacks.math.columbia.edu/tag/0E8H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} (U : X.Opens)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [HasSheafify ((Opens.grothendieckTopology X).over U) AddCommGrpCat.{u}]
  [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} X.ringCatSheaf U)]
  [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} X.ringCatSheaf U)]

/-- Passing from the slice-site model of `𝒪_U`-modules to the open-subscheme model is additive:
it is a pushforward of sheaves of modules, so it is the identity on the underlying maps of
sheaves.

Named rather than synthesized because `AlgebraicGeometry.Scheme.Modules` is a semireducible
`def`: the instance for `TopologicalSpace.Opens.sheafOfModulesEquivOver` is stated at the
`SheafOfModules` spelling of the target category, which synthesis will not unfold to. -/
instance overEquivFunctorAdditive : ((Scheme.Modules.overEquiv U).functor).Additive :=
  inferInstanceAs (U.sheafOfModulesEquivOver X.ringCatSheaf).functor.Additive

/-- **The two models of derived restriction to an open subscheme agree.** Restriction of
`𝒪_X`-modules to the slice site `Opens X / U`, induced on derived categories and read through
the equivalence `AlgebraicGeometry.Scheme.Modules.overEquiv` between the slice-site model of
`𝒪_U`-modules and the open-subscheme model, is the functor induced on derived categories by
Mathlib's restriction along the open immersion `U.ι`.

Restriction to the slice site and the equivalence are both exact, so each of the three functors
induces a functor on unbounded derived categories, and
`AlgebraicGeometry.Scheme.Modules.overFunctorEquiv` — the same statement for the underlying
abelian categories — is carried across by the universal property of the localization. -/
def derivedOverFunctorEquiv :
    (SheafOfModules.overFunctor.{u} X.ringCatSheaf U).mapDerivedCategory ⋙
        ((Scheme.Modules.overEquiv U).functor).mapDerivedCategory ≅
      (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory :=
  @Functor.mapDerivedCategoryCompIsoOfCompIso _ _ _ _ _ _ _ _ _ _ _ _ _
    (SheafOfModules.overFunctor_additive.{u, u, u, u} X.ringCatSheaf U)
    (inferInstanceAs
      (PreservesFiniteLimits (SheafOfModules.overFunctor.{u} X.ringCatSheaf U)))
    (inferInstanceAs
      (PreservesFiniteColimits (SheafOfModules.overFunctor.{u} X.ringCatSheaf U)))
    _ (overEquivFunctorAdditive U)
    (inferInstanceAs (PreservesFiniteLimits (Scheme.Modules.overEquiv U).functor))
    (inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.overEquiv U).functor))
    _ (Scheme.Modules.restrictFunctor_additive U.ι)
    (inferInstanceAs (PreservesFiniteLimits (Scheme.Modules.restrictFunctor U.ι)))
    (inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.restrictFunctor U.ι)))
    (Scheme.Modules.overFunctorEquiv U)

/-- The comparison of [Stacks, Tag 08DL] with its left-hand side in the open-subscheme model:
the restriction along the open immersion `U.ι` of `RSheafHom_{𝒪_X}(K, L)` is the derived
internal Hom of the slice site over `U` of the restrictions, read in the open-subscheme model.

It is the composite of the model comparison `derivedOverFunctorEquiv` with the slice-site
comparison `DCAG.SheafOfModules.derivedSheafHomRestrictionIso`, so it is canonical; its
naturality in each variable is `derivedSheafHomSchemeRestriction_natural_left` and
`derivedSheafHomSchemeRestriction_natural_right`.

The right-hand side is *not* the derived internal Hom of the scheme `U.toScheme`: see the
module documentation. -/
def derivedSheafHomSchemeRestriction
    (K L : DerivedCategory (StructureSheafModules X.sheaf)) :
    (Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj
        (((RingedSite.derivedSheafHomBifunctor (ringedSite X.sheaf)).obj (op K)).obj L) ≅
      ((Scheme.Modules.overEquiv U).functor).mapDerivedCategory.obj
        (((RingedSite.derivedSheafHomBifunctor ((ringedSite X.sheaf).over U)).obj
            (op ((derivedRestrict X.sheaf U).obj K))).obj
          ((derivedRestrict X.sheaf U).obj L)) :=
  ((derivedOverFunctorEquiv U).app _).symm ≪≫
    ((Scheme.Modules.overEquiv U).functor).mapDerivedCategory.mapIso
      (derivedSheafHomRestrictionIso X.sheaf U K L)

end DCAG.SheafOfModules

end
