/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomComplexHomologySliceRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation

/-!
# The cohomology sheaves of an internal Hom complex commute with restriction to a slice site

Let `X` be a ringed site, `U` an object of its underlying category and `K`, `M` complexes of
`O`-modules.  Restriction to the slice site over `U` is exact, and it carries the internal Hom
complex to that of the restrictions.  So `Hⁿ(SheafHom(K, M))|_U ≅ Hⁿ(SheafHom(K|_U, M|_U))`.

## Main definitions

* `AlgebraicGeometry.RingedSite.sheafHomHomologyOverIso`: this isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.sheafHomHomologyOverIso_hom`: it is the composite of the two
  comparisons.
* `AlgebraicGeometry.RingedSite.sheafHomHomologyOverIso_natural`: it is natural in `K` and `M`.

## References

* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
* [Stacks Project, Tag 0A8X](https://stacks.math.columbia.edu/tag/0A8X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local implicit_reducible]
  HomologicalComplex.homologyFunctor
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

variable (X : RingedSite.{u, u, u}) (U : X.C)
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (X.J.over U) AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

-- Restriction to a slice site is additive by the global instance
-- `AlgebraicGeometry.RingedSite.overFunctor_additive`
-- (library/Preliminaries/CohomologyOnSites/Slice/RestrictionOfComplexes.lean:47); left and
-- right exactness are the named theorems of Stacks 04IX, made local instances here.
attribute [local instance] DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits

/-- **The cohomology sheaves of an internal Hom complex commute with restriction to a slice
site.** For complexes `K`, `M` of `O`-modules and an integer `n`, restricting the cohomology
sheaf `Hⁿ(SheafHom(K, M))` to the site over `U` gives the cohomology sheaf
`Hⁿ(SheafHom(K|_U, M|_U))` of the internal Hom complex of the restrictions.

It is the comparison of Stacks 08JB at the level of complexes, under the degree-`n` cohomology
functor, preceded by the comparison which identifies the restriction of a cohomology sheaf with
the cohomology sheaf of the restriction, restriction being exact. -/
def sheafHomHomologyOverIso (K M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (n : ℤ) :
    (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).obj
        ((sheafHomComplex X K M).obj.homology n) ≅
      (sheafHomComplex (X.over U)
        (restrictComplex X K U) (restrictComplex X M U)).obj.homology n :=
  ((DCAG.Homology.exactHomologyIso
        (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U) n).app
      (sheafHomComplex X K M).obj).symm ≪≫
    (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) n).mapIso
      (sheafHomRestrictionComplexIso X U K M)

/-- The comparison, spelled out: the inverse of the exactness comparison for the restriction
functor, followed by the degree-`n` cohomology of the chain-level comparison of Stacks 08JB. -/
theorem sheafHomHomologyOverIso_hom
    (K M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) (n : ℤ) :
    (sheafHomHomologyOverIso X U K M n).hom =
      (DCAG.Homology.exactHomologyIso
            (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U) n).inv.app
          (sheafHomComplex X K M).obj ≫
        HomologicalComplex.homologyMap (sheafHomRestrictionComplexIso X U K M).hom n :=
  rfl

/-- **The comparison is natural in both variables.** Restricting the map of cohomology sheaves
induced by `f : K' ⟶ K` and `g : M ⟶ M'` gives the map induced by the restrictions of `f` and
`g`. -/
theorem sheafHomHomologyOverIso_natural
    {K K' M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} (f : K' ⟶ K) (g : M ⟶ M')
    (n : ℤ) :
    (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).map
          (HomologicalComplex.homologyMap (homMap X f g) n) ≫
        (sheafHomHomologyOverIso X U K' M' n).hom =
      (sheafHomHomologyOverIso X U K M n).hom ≫
        HomologicalComplex.homologyMap
          (homMap (X.over U)
            (((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapHomologicalComplex
              (ComplexShape.up ℤ)).map f)
            (((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapHomologicalComplex
              (ComplexShape.up ℤ)).map g)) n := by
  have hnat : (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).map
          (HomologicalComplex.homologyMap (homMap X f g) n) ≫
        (DCAG.Homology.exactHomologyIso
          (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U) n).inv.app
            (sheafHomComplex X K' M').obj =
      (DCAG.Homology.exactHomologyIso
          (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U) n).inv.app
            (sheafHomComplex X K M).obj ≫
        HomologicalComplex.homologyMap
          (((SheafOfModules.overFunctor.{u} (ringSheaf X.O) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (homMap X f g)) n :=
    (DCAG.Homology.exactHomologyIso
      (SheafOfModules.overFunctor.{u} (ringSheaf X.O) U) n).inv.naturality (homMap X f g)
  refine (congrArg (_ ≫ ·) (sheafHomHomologyOverIso_hom X U K' M' n)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) hnat).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ n).symm).trans ?_
  refine (congrArg (_ ≫ HomologicalComplex.homologyMap · n)
    (sheafHomRestrictionComplexIso_natural X U f g)).trans ?_
  refine (congrArg (_ ≫ ·) (HomologicalComplex.homologyMap_comp _ _ n)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (sheafHomHomologyOverIso_hom X U K M n).symm)

end AlgebraicGeometry.RingedSite

end
