/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/CompositionOfToposHom.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/
PullbackModulesIsoDerivedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; two files in one; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.KFlatPullbackOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PullbackInvertsQuasiIsoOfToposHom
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
import Preliminaries.Tags.StacksAttribute

/-!
# The derived pull-back along a composite

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed topoi. Then `Lf^* Lg^* ≅ L(gf)^*`. For
`Lf^* Lg^* K` and `(gf)^* K` agree for a K-flat complex `K` of flat modules, because `g^* K` is a
K-flat complex of flat modules.

## Main definitions

* `DCAG.Cohomology.DerivedPullbackCompositionOfToposHom.derivedPullbackCompIso`: the isomorphism.
* `DCAG.Cohomology.DerivedPullbackCompositionOfToposHom.derivedPullbackIsoOfPullbackModulesIso`: the
  isomorphism of derived pull-backs that an isomorphism of pull-backs gives.

## Main results

* `DCAG.Cohomology.DerivedPullbackCompositionOfToposHom.isIso_derivedPullbackCompComparison`

## References

* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (IsKFlat hasResolutions_isKFlat)
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe v u w v' u' w' v'' u'' w''

namespace DCAG.Cohomology.DerivedPullbackCompositionOfToposHom

attribute [local instance] HasDerivedCategory.standard

section Comparison

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify Z.J AddCommGrpCat.{w''}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{w''}]
  (f : RingedToposHom X Y) (g : RingedToposHom Y Z)

/-- The isomorphism `f^* g^* ≅ (gf)^*` on homotopy categories. -/
def pullbackMapHomotopyCompIso :
    DerivedPushforward.pullbackMapHomotopy g ⋙ DerivedPushforward.pullbackMapHomotopy f ≅
      DerivedPushforward.pullbackMapHomotopy (g.comp f) :=
  Functor.mapHomotopyCategoryCompIso (RingedToposHom.pullbackModulesCompIso f g).symm
    (ComplexShape.up ℤ)

/-- An isomorphism of the functors `φ^*` and `ψ^*` on modules gives one of `Lφ^*` and `Lψ^*`. -/
def derivedPullbackIsoOfPullbackModulesIso {φ ψ : RingedToposHom X Y}
    [(pullbackOnHomotopy φ).HasLeftDerivedFunctor (quasiIsoTarget (Y := Y))]
    [(pullbackOnHomotopy ψ).HasLeftDerivedFunctor (quasiIsoTarget (Y := Y))]
    (e : φ.toModulesHom.pullbackModules ≅ ψ.toModulesHom.pullbackModules) :
    derivedPullback φ ≅ derivedPullback ψ :=
  Functor.leftDerivedNatIso (derivedPullback φ) (derivedPullback ψ)
    (derivedPullbackComparison φ) (derivedPullbackComparison ψ) (quasiIsoTarget (Y := Y))
    (Functor.isoWhiskerRight (DCAG.Homology.mapHomotopyCategoryIso e (ComplexShape.up ℤ))
      DerivedCategory.Qh)

/-- The isomorphism `Lφ^* ≅ Lψ^*` is compatible with the comparisons `Lφ^* ⟶ φ^*` and `Lψ^* ⟶ ψ^*`.
-/
theorem derivedPullbackIsoOfPullbackModulesIso_hom_app {φ ψ : RingedToposHom X Y}
    [(pullbackOnHomotopy φ).HasLeftDerivedFunctor (quasiIsoTarget (Y := Y))]
    [(pullbackOnHomotopy ψ).HasLeftDerivedFunctor (quasiIsoTarget (Y := Y))]
    (e : φ.toModulesHom.pullbackModules ≅ ψ.toModulesHom.pullbackModules)
    (K : HomotopyCategory
      (SheafOfModules.{w'} (ringSheaf Y.O))
      (ComplexShape.up ℤ)) :
    (derivedPullbackIsoOfPullbackModulesIso e).hom.app (DerivedCategory.Qh.obj K) ≫
        (derivedPullbackComparison ψ).app K =
      (derivedPullbackComparison φ).app K ≫
        DerivedCategory.Qh.map
          ((DCAG.Homology.mapHomotopyCategoryIso e (ComplexShape.up ℤ)).hom.app K) :=
  Functor.leftDerivedNatTrans_app (derivedPullback φ) (derivedPullback ψ)
    (derivedPullbackComparison φ) (derivedPullbackComparison ψ) (quasiIsoTarget (Y := Y)) _ K

section Counit

variable [(pullbackOnHomotopy f).HasLeftDerivedFunctor (quasiIsoTarget (Y := Y))]
  [(pullbackOnHomotopy g).HasLeftDerivedFunctor (quasiIsoTarget (Y := Z))]

/-- The natural transformation `Lf^* Lg^* ⟶ (gf)^*`. -/
def derivedPullbackCompCounit :
    DerivedCategory.Qh ⋙ (derivedPullback g ⋙ derivedPullback f) ⟶
      pullbackOnHomotopy (g.comp f) :=
  Functor.whiskerRight (derivedPullbackComparison g) (derivedPullback f) ≫
    Functor.whiskerLeft (DerivedPushforward.pullbackMapHomotopy g) (derivedPullbackComparison f) ≫
    Functor.whiskerRight (pullbackMapHomotopyCompIso f g).hom DerivedCategory.Qh

/-- The natural transformation `Lf^* Lg^* ⟶ (gf)^*` on a complex. -/
theorem derivedPullbackCompCounit_app
    (K : HomotopyCategory
      (SheafOfModules.{w''} (ringSheaf Z.O))
      (ComplexShape.up ℤ)) :
    (derivedPullbackCompCounit f g).app K =
      (derivedPullback f).map ((derivedPullbackComparison g).app K) ≫
        (derivedPullbackComparison f).app ((DerivedPushforward.pullbackMapHomotopy g).obj K) ≫
        DerivedCategory.Qh.map ((pullbackMapHomotopyCompIso f g).hom.app K) :=
  rfl

section Lift

variable [(pullbackOnHomotopy (g.comp f)).HasLeftDerivedFunctor (quasiIsoTarget (Y := Z))]

/-- The natural transformation `Lf^* Lg^* ⟶ L(gf)^*`. -/
def derivedPullbackCompComparison :
    derivedPullback g ⋙ derivedPullback f ⟶ derivedPullback (g.comp f) :=
  (derivedPullback (g.comp f)).leftDerivedLift (derivedPullbackComparison (g.comp f))
    (quasiIsoTarget (Y := Z)) _ (derivedPullbackCompCounit f g)

/-- The transformations `Lf^* Lg^* ⟶ L(gf)^*` and `L(gf)^* ⟶ (gf)^*` compose to
`Lf^* Lg^* ⟶ (gf)^*`. -/
theorem derivedPullbackCompComparison_comp_derivedPullbackComparison :
    Functor.whiskerLeft DerivedCategory.Qh (derivedPullbackCompComparison f g) ≫
        derivedPullbackComparison (g.comp f) =
      derivedPullbackCompCounit f g :=
  (derivedPullback (g.comp f)).leftDerived_fac (derivedPullbackComparison (g.comp f))
    (quasiIsoTarget (Y := Z)) _ (derivedPullbackCompCounit f g)

/-- The transformations `Lf^* Lg^* ⟶ L(gf)^*` and `L(gf)^* ⟶ (gf)^*` compose to
`Lf^* Lg^* ⟶ (gf)^*`, on a complex. -/
theorem derivedPullbackCompComparison_app_comp_derivedPullbackComparison_app
    (K : HomotopyCategory
      (SheafOfModules.{w''} (ringSheaf Z.O))
      (ComplexShape.up ℤ)) :
    (derivedPullbackCompComparison f g).app (DerivedCategory.Qh.obj K) ≫
        (derivedPullbackComparison (g.comp f)).app K =
      (derivedPullback f).map ((derivedPullbackComparison g).app K) ≫
        (derivedPullbackComparison f).app ((DerivedPushforward.pullbackMapHomotopy g).obj K) ≫
        DerivedCategory.Qh.map ((pullbackMapHomotopyCompIso f g).hom.app K) :=
  ((derivedPullback (g.comp f)).leftDerived_fac_app (derivedPullbackComparison (g.comp f))
      (quasiIsoTarget (Y := Z)) _ (derivedPullbackCompCounit f g) K).trans
    (derivedPullbackCompCounit_app f g K)

/-- The same statement for a morphism `h` with an isomorphism `(gf)^* ≅ h^*`. -/
theorem derivedPullbackCompComparison_app_comp_isoOfPullbackModulesIso_comparison_app
    {h : RingedToposHom X Z}
    [(pullbackOnHomotopy h).HasLeftDerivedFunctor (quasiIsoTarget (Y := Z))]
    (e : (g.comp f).toModulesHom.pullbackModules ≅ h.toModulesHom.pullbackModules)
    (K : HomotopyCategory
      (SheafOfModules.{w''} (ringSheaf Z.O))
      (ComplexShape.up ℤ)) :
    (derivedPullbackCompComparison f g).app (DerivedCategory.Qh.obj K) ≫
        (derivedPullbackIsoOfPullbackModulesIso e).hom.app (DerivedCategory.Qh.obj K) ≫
        (derivedPullbackComparison h).app K =
      (derivedPullback f).map ((derivedPullbackComparison g).app K) ≫
        (derivedPullbackComparison f).app ((DerivedPushforward.pullbackMapHomotopy g).obj K) ≫
        DerivedCategory.Qh.map ((pullbackMapHomotopyCompIso f g ≪≫
          DCAG.Homology.mapHomotopyCategoryIso e (ComplexShape.up ℤ)).hom.app K) := by
  rw [derivedPullbackIsoOfPullbackModulesIso_hom_app, ← Category.assoc,
    derivedPullbackCompComparison_app_comp_derivedPullbackComparison_app]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]

end Lift

end Counit

end Comparison

section Main

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  {Z : RingedTopos.{v'', u'', w''}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [Z.J.HasSheafCompose (forget RingCat.{w''})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w''} RingCat.{w''})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w''})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify Z.J AddCommGrpCat.{w''}] [Z.J.WEqualsLocallyBijective AddCommGrpCat.{w''}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')] [HasSheafify Z.J (Type w'')]
  (f : RingedToposHom X Y) (g : RingedToposHom Y Z)

attribute [local instance]
  DCAG.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy

/-- Let `M` be a K-flat complex of flat modules. Then `Lf^* M ⟶ f^* M` is an isomorphism. -/
theorem isIso_derivedPullbackComparison_app_isKFlat
    (M : HomotopyCategory
      (SheafOfModules.{w'} (ringSheaf Y.O))
      (ComplexShape.up ℤ))
    (hM : IsKFlat (Y := Y) M) :
    IsIso ((derivedPullbackComparison f).app M) :=
  isIso_derivedPullbackComparison_app f (IsKFlat (Y := Y)) hasResolutions_isKFlat
    (pullbackInvertsQuasiIso_isKFlat f) M hM

/-- Let `K` be a K-flat complex of flat modules. Then `Lf^* Lg^* K ⟶ (gf)^* K` is an isomorphism,
because `g^* K` is a K-flat complex of flat modules. -/
theorem isIso_derivedPullbackCompCounit_app
    (K : HomotopyCategory
      (SheafOfModules.{w''} (ringSheaf Z.O))
      (ComplexShape.up ℤ))
    (hK : IsKFlat (Y := Z) K) :
    IsIso ((derivedPullbackCompCounit f g).app K) := by
  rw [derivedPullbackCompCounit_app]
  have h₁ := isIso_derivedPullbackComparison_app_isKFlat g K hK
  have h₂ := isIso_derivedPullbackComparison_app_isKFlat f _
    (DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom.isKFlat_pullbackMapHomotopy g K hK)
  infer_instance

/-- The functor `Lf^* Lg^*` is the left derived functor of `(gf)^*`. -/
theorem isLeftDerivedFunctor_derivedPullbackComp :
    (derivedPullback g ⋙ derivedPullback f).IsLeftDerivedFunctor
      (derivedPullbackCompCounit f g) (quasiIsoTarget (Y := Z)) :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions
    (quasiIsoTarget (Y := Z)) (IsKFlat (Y := Z)) hasResolutions_isKFlat
    (pullbackOnHomotopy (g.comp f)) (pullbackInvertsQuasiIso_isKFlat (g.comp f))
    DerivedCategory.Qh (derivedPullback g ⋙ derivedPullback f)
    (derivedPullbackCompCounit f g)
    (fun K hK ↦ isIso_derivedPullbackCompCounit_app f g K hK)

/-- **Tag 0D6D.** The transformation `Lf^* Lg^* ⟶ L(gf)^*` is an isomorphism. -/
@[stacks 0D6D "for morphisms of ringed topoi"]
theorem isIso_derivedPullbackCompComparison :
    IsIso (derivedPullbackCompComparison f g) :=
  ((derivedPullback (g.comp f)).isLeftDerivedFunctor_iff_isIso_leftDerivedLift
      (derivedPullbackComparison (g.comp f)) (quasiIsoTarget (Y := Z))
      (derivedPullback g ⋙ derivedPullback f) (derivedPullbackCompCounit f g)).1
    (isLeftDerivedFunctor_derivedPullbackComp f g)

/-- **Tag 0D6D.** The isomorphism `Lf^* Lg^* ≅ L(gf)^*`. -/
@[stacks 0D6D "as a natural isomorphism, for morphisms of ringed topoi"]
def derivedPullbackCompIso :
    derivedPullback g ⋙ derivedPullback f ≅ derivedPullback (g.comp f) :=
  have := isIso_derivedPullbackCompComparison f g
  asIso (derivedPullbackCompComparison f g)

/-- The isomorphism `Lf^* Lg^* ≅ L(gf)^*` is the comparison. -/
@[simp]
theorem derivedPullbackCompIso_hom :
    (derivedPullbackCompIso f g).hom = derivedPullbackCompComparison f g :=
  rfl

end Main

end DCAG.Cohomology.DerivedPullbackCompositionOfToposHom

end
