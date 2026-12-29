/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/ExtensionByZero/SupportFromRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedRestrictionToOpens
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation

/-!
# Cohomological support read off a vanishing restriction

Let `(X, 𝒪)` be a ringed space, `V ⊆ X` an open and `E` an object of the unbounded derived
category `D(𝒪)`. Restriction to `V` is exact, so it commutes with the cohomology sheaves, and
restriction of modules to an open subspace leaves the stalks at the points of that subspace
alone. Consequently

```
E|_V = 0   ⟹   every cohomology sheaf of E has vanishing stalks on V,
```

that is, `E` has its cohomology supported on the complement of `V`. This is the converse of
`DCAG.Cohomology.PushforwardRestriction.isZero_derived_restrict_compl_of_supported`, which goes
from a closed support to the vanishing of the restriction to the complement.

The statement is used across *two* models of restriction to an open, and the second half of this
file identifies them. `ExtensionByZeroModules.jStar` restricts to the open *subspace* `V`, that
is to `SheafOfModules (resRing V 𝒪)`; `DCAG.SheafOfModules.derivedRestrict`, the restriction
that [Stacks, Tag 08DL] is stated with, restricts to the *slice site* of the opens contained in
`V`, that is to `SheafOfModules ((structureSheaf Rc).over V)`. The two are reconciled by
`DCAG.SheafOfModules.overFunctor_comp_sliceToSubspaceFunctor`, an equality of functors holding
on the nose, together with the faithfulness of the comparison of the two models; so an object
vanishes after one restriction exactly when it vanishes after the other, degree by degree on
cohomology.

With that in hand, [Stacks, Tag 08DL] gives the support of a derived internal Hom: for `K` with
cohomology supported on a closed `T` and *arbitrary* `L`, the derived internal Hom
`R𝓗om_𝒪(K, L)` again has its cohomology supported on `T`. The derived dual of a complex
supported at a closed point is the case `T = {x}`; the case `L = 𝒪_X` of that is the derived
dual proper.

## Main results

* `DCAG.Cohomology.RestrictionSupport.isZero_derivedSheafHom_of_isZero`: a derived internal
  Hom out of a zero object is zero.

## Implementation notes

The stalk comparison is assembled from
`CategoryTheory.Functor.mapDerivedCategoryHomologyIso` in the spelling
`DCAG.Cohomology.SupportedComplexes.exactFunctorDerivedHomologyIso` — restriction is exact, so
it commutes with the cohomology of the derived category — and from
`TopCat.Presheaf.stalkRestrictIso`, the statement that the naive restriction of a presheaf to an
open has the same stalks at the points of that open. These are the two halves the scheme-level
argument of
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/SupportedDerivedModules.lean`
uses in its
private `stalkDerivedRestrictIso`; the content here is the same, stated for a bare sheaf of
rings on a space and for the two restriction models of the internal-Hom development, where it is
needed.

Reflecting the zero object across the two models is done at the level of *modules*, not of
derived categories: `DCAG.SheafOfModules.sliceToSubspaceFunctor` is half of an equivalence,
hence faithful, and a faithful additive functor reflects zero objects
(`DCAG.Cohomology.RestrictionSupport.isZero_of_isZero_map`). Lifting that to derived
categories directly would need the faithfulness of the induced functor on derived categories,
which is not available; going through cohomology avoids the question, since an object of a
derived category with no cohomology is zero.

## References

* [Stacks Project, Tag 08DA](https://stacks.math.columbia.edu/tag/08DA)
* [Stacks Project, Tag 08DL](https://stacks.math.columbia.edu/tag/08DL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ExtensionByZeroModules
open DCAG.Cohomology.SupportedComplexes (exactFunctorDerivedHomologyIso)
open DCAG.Cohomology.PushforwardRestriction (isZero_derived_of_homology_isZero
  isZero_jStar_obj_of_stalk_isZero)

universe u

namespace DCAG.Cohomology.RestrictionSupport

attribute [local instance] HasDerivedCategory.standard

-- Restriction of modules to the opens contained in an open is exact: left exactness and right
-- exactness are lemmas in
-- `library/Preliminaries/ModulesOnSites/Sheaf/CokernelFinitePresentation.lean`, registered as
-- instances here so that `DCAG.SheafOfModules.derivedRestrict` elaborates without the
-- exactness of the restriction being carried as a hypothesis.
attribute [local instance] DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits

attribute [local instance] DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits

/-! ### The two models of restriction to an open -/

section TwoModels

open DCAG.SheafOfModules

attribute [local implicit_reducible]
  CategoryTheory.sheafCompose
  CategoryTheory.Functor.sheafPushforwardContinuous
  ModuleCat.restrictScalars
  ModuleCat.RestrictScalars.obj'
  PresheafOfModules.pushforward
  PresheafOfModules.pushforward₀
  PresheafOfModules.pushforward₀Obj
  PresheafOfModules.presheaf
  PresheafOfModules.toPresheaf
  PresheafOfModules.restrictScalars
  PresheafOfModules.restrictScalarsObj
  SheafOfModules.pushforward
  SheafOfModules.overFunctor
  SheafOfModules.toSheaf
  SheafOfModules.forget

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X) (V : Opens X)

/-- The comparison of the slice-site and the open-subspace model of `𝒪_V`-modules is faithful,
being one half of an equivalence of categories. -/
instance sliceToSubspaceFunctor_faithful : (sliceToSubspaceFunctor Rc V).Faithful :=
  inferInstanceAs (V.sheafOfModulesEquivOver (structureSheaf Rc)).functor.Faithful

end TwoModels

/-! ### The support of a derived internal Hom -/

section InternalHom

open DCAG.SheafOfModules

attribute [local implicit_reducible]
  CategoryTheory.sheafCompose
  CategoryTheory.Functor.sheafPushforwardContinuous
  ModuleCat.restrictScalars
  ModuleCat.RestrictScalars.obj'
  PresheafOfModules.pushforward
  PresheafOfModules.pushforward₀
  PresheafOfModules.pushforward₀Obj
  PresheafOfModules.presheaf
  PresheafOfModules.toPresheaf
  PresheafOfModules.restrictScalars
  PresheafOfModules.restrictScalarsObj
  SheafOfModules.pushforward
  SheafOfModules.overFunctor
  SheafOfModules.toSheaf
  SheafOfModules.forget

/-- **A derived internal Hom out of a zero object is zero.** `R𝓗om_𝒪(-, L)` is an additive
functor, and an additive functor carries a zero object to a zero object.

The modules are named `SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf S.O)`, which is the
spelling `AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor` declares its domain at.  A
ringed site has fields `C`, `J` and `O` only -- there is no `ringSheaf` getter, and
`library/Preliminaries/ModulesOnSites/RingedSite.lean` records that none is wanted: "No
ringed-site getter or alternative underlying-ring construction is needed." -/
theorem isZero_derivedSheafHom_of_isZero (S : RingedSite.{u, u, u})
    {K : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf S.O))}
    (L : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf S.O))) (hK : IsZero K) :
    IsZero (((RingedSite.derivedSheafHomBifunctor S).obj (op K)).obj L) :=
  Functor.map_isZero ((RingedSite.derivedSheafHomBifunctor S).flip.obj L) hK.op

end InternalHom

end DCAG.Cohomology.RestrictionSupport

end
