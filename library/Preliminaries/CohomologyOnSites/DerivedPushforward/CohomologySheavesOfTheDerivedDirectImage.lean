/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/CohomologySheavesOfTheDerivedDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPushforward.LerayForUnboundedSections
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf

/-!
# Cohomology sheaves of the unbounded derived direct image on a site

Let `f : (C, O_C) ⟶ (D, O_D)` be a morphism of ringed sites given by the functor `u : D ⥤ C`, and
let `K` be an object of `D(O_C)`. The `i`-th cohomology sheaf of `Rf_* K` is the sheafification of
the presheaf `V ↦ H^i(V, Rf_* K)`. If `f_*` preserves K-injective complexes, then
`H^i(V, Rf_* K) = H^i(u(V), K)`.

## Main definitions

* `higherDirectImageIsoSheafifyCohomologyPresheaf`: the cohomology sheaf as a sheafification.
* `derivedPushforwardCohomologyPresheafEvaluationIso`: the value of the presheaf on `V` is
  `H^i(V, Rf_* K)`.
* `cohomologyOverObjectPushforwardIso`: `H^i(u(V), K) = H^i(V, Rf_* K)`.
* `derivedPushforwardCohomologyPresheafSourceValueIso`: the value of the presheaf on `V` is
  `H^i(u(V), K)`.

## References

* [Stacks Project, Tag 0D6I](https://stacks.math.columbia.edu/tag/0D6I)
* [Stacks Project, Tag 0D6H](https://stacks.math.columbia.edu/tag/0D6H)
* [Stacks Project, Tag 0BKV](https://stacks.math.columbia.edu/tag/0BKV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (derivedPushforward)
open DCAG.Cohomology.Localization (derivedSectionsOverObject)
open DCAG.Cohomology.SiteCohomologyPresheaf
  (derivedSectionsPresheaf sheafificationCohomologyPresheafIso cohomologyPresheafEvaluationIso)

namespace DCAG.Cohomology.UnboundedHigherDirectImageOnSites

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat

variable {X Y : RingedSite.{u, u, u}} (f : RingedSite.Hom X Y)

attribute [local instance] AlgebraicGeometry.RingedSite.Hom.pushforwardTopos_additive

/-- The `i`-th cohomology sheaf of `Rf_* K` is the sheafification of the presheaf
`V ↦ H^i(V, Rf_* K)`, naturally in `K`. Source: [Stacks Project, Tag 0D6I]. -/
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

/-- The value on `V` of the `i`-th cohomology presheaf of the derived sections of `Rf_* K` is
`H^i(V, Rf_* K)`, naturally in `K`. Source: [Stacks Project, Tag 0BKV]. -/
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

/-- If `f_*` preserves K-injective complexes, then `H^i(u(V), K) = H^i(V, Rf_* K)`, naturally in
`K`. Source: [Stacks Project, Tag 0D6I], where `f` is arbitrary. -/
def cohomologyOverObjectPushforwardIso (V : Y.C) (i : ℤ)
    (hf : ∀ (I : CochainComplex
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
      f V hf).symm
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} i)

/-- If `f_*` preserves K-injective complexes, then the value on `V` of the `i`-th cohomology
presheaf of the derived sections of `Rf_* K` is `H^i(u(V), K)`, naturally in `K`. Source: [Stacks
Project, Tag 0D6I], where `f` is arbitrary. -/
def derivedPushforwardCohomologyPresheafSourceValueIso (V : Y.C) (i : ℤ)
    (hf : ∀ (I : CochainComplex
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
    (cohomologyOverObjectPushforwardIso f V i hf).symm

end DCAG.Cohomology.UnboundedHigherDirectImageOnSites

end
