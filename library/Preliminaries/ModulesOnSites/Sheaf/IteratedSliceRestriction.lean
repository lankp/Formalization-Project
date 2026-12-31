/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/IteratedSliceFiniteFreeSummands.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statements on the iterated
slice; docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits

/-!
# The iterated slices of a site and the restriction along a morphism

Let `C` be a site, `U` an object of `C` and `V ⟶ U` an object of `C/U`. The site `(C/U)/V` is
equivalent to `C/V`. So sheafification exists on `(C/U)/V` if it exists on `C/V`, and the
restriction of a module on `C/U` to `(C/U)/V` corresponds to its restriction along `V ⟶ U`.

## Main definitions

* `CategoryTheory.Over.iteratedSliceForwardCompMap`: the composite `(C/U)/V ⥤ C/V ⥤ C/U` is the
  forgetful functor.
* `DCAG.SheafOfModules.sliceEquivOverMapFunctorIso`: the two restrictions.

## Main results

* `DCAG.SheafOfModules.iteratedSliceHasSheafify`,
  `DCAG.SheafOfModules.iteratedSliceWEqualsLocallyBijective`: sheafification on `(C/U)/V`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {U : C}

/-- The composite of `(C/U)/V ⥤ C/V` with the functor `C/V ⥤ C/U` along `V ⟶ U` is the forgetful
functor. -/
def CategoryTheory.Over.iteratedSliceForwardCompMap (V : Over U) :
    V.iteratedSliceForward ⋙ Over.map V.hom ≅ Over.forget V :=
  NatIso.ofComponents
    (fun W ↦ Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (Over.w W.hom).symm))
    (fun f ↦ Over.OverMorphism.ext
      ((Category.comp_id (Over.Hom.left (Over.Hom.left f))).trans (Category.id_comp _).symm))

namespace DCAG.SheafOfModules

/-- Sheafification exists on `(C/U)/V` if it exists on `C/V`. -/
theorem iteratedSliceHasSheafify (A : Type*) [Category* A] (V : Over U)
    [HasSheafify (J.over V.left) A] : HasSheafify ((J.over U).over V) A :=
  V.iteratedSliceEquiv.hasSheafify ((J.over U).over V) (J.over V.left) A

/-- The morphisms of presheaves on `(C/U)/V` that the sheafification inverts are the locally
bijective ones if this holds on `C/V`. -/
theorem iteratedSliceWEqualsLocallyBijective (A : Type*) [Category* A]
    {FA : A → A → Type*} {CA : A → Type*} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
    [ConcreteCategory A FA] (V : Over U) [(J.over V.left).WEqualsLocallyBijective A] :
    ((J.over U).over V).WEqualsLocallyBijective A :=
  have : (V.iteratedSliceEquiv.inverse.sheafPushforwardContinuous A
      (J.over V.left) ((J.over U).over V)).EssSurj :=
    inferInstanceAs ((V.iteratedSliceEquiv.sheafCongr ((J.over U).over V)
      (J.over V.left) A).functor.EssSurj)
  GrothendieckTopology.WEqualsLocallyBijective.transport ((J.over U).over V) (J.over V.left)
    V.iteratedSliceEquiv.inverse (Functor.IsDenseSubsite.coverPreserving _ _ _)

/-- The restriction of a module on `C/U` along `V ⟶ U`, read on `(C/U)/V`, is its restriction to
this slice. -/
noncomputable def sliceEquivOverMapFunctorIso (R : Sheaf J RingCat.{w}) (U : C) (V : Over U) :
    SheafOfModules.overMap.{w} R V.hom ⋙ (sliceEquiv R U V).functor ≅
      SheafOfModules.overFunctor.{w} (R.over U) V := by
  have : (V.iteratedSliceForward ⋙ Over.map V.hom).IsContinuous ((J.over U).over V) (J.over U) :=
    Functor.isContinuous_comp _ _ _ (J.over V.left) _
  refine SheafOfModules.pushforwardComp (𝟙 _) (Sheaf.pushforwardOverMapIso R V.hom).inv ≪≫
    (SheafOfModules.pushforwardCongr₂ (𝟙 _) (Over.iteratedSliceForwardCompMap V) ?_).symm
  ext W : 3
  exact (R.obj.map_id _).trans (Category.id_comp _).symm

end DCAG.SheafOfModules

end
