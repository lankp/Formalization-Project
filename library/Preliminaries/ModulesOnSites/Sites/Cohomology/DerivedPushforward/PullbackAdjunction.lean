/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/PullbackAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.Categories.Localization.AbsoluteLeftDerivedAdjunction
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
public import Preliminaries.CohomologyOnSites.DerivedPushforward.Existence
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.Tags.StacksAttribute

/-!
# The adjunction of `Lf^*` and `Rf_*` for a morphism of ringed topoi

## References

* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry

namespace DCAG.Cohomology.DerivedPushforward

universe w w' v u v' u'

open AlgebraicGeometry.RingedToposHom
open DCAG.SheafOfModules

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [HasSheafify Y.J AddCommGrpCat.{w'}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]

attribute [local instance] HasDerivedCategory.standard

/-- The quasi-isomorphisms of complexes of `O_D`-modules up to homotopy. -/
abbrev targetQuasiIso (Y : RingedTopos.{v', u', w'})
    [Y.J.HasSheafCompose (forget RingCat.{w'})]
    [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
    [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] [HasSheafify Y.J AddCommGrpCat.{w'}]
    [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] :
    MorphismProperty
      (HomotopyCategory (SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) (ComplexShape.up ℤ)) :=
  HomotopyCategory.quasiIso (SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
    (ComplexShape.up ℤ)

/-- The quasi-isomorphisms of complexes of `O_C`-modules up to homotopy. -/
abbrev sourceQuasiIso (X : RingedTopos.{v, u, w}) [X.J.HasSheafCompose (forget RingCat.{w})]
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] [HasSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] :
    MorphismProperty
      (HomotopyCategory (SheafOfModules.{w} (Tensor.ringSheaf X.O)) (ComplexShape.up ℤ)) :=
  HomotopyCategory.quasiIso (SheafOfModules.{w} (Tensor.ringSheaf X.O)) (ComplexShape.up ℤ)

/-- The functor `f^*` on complexes up to homotopy. -/
abbrev pullbackMapHomotopy (f : RingedToposHom X Y) :
    HomotopyCategory (SheafOfModules.{w'} (SheafOfModules.Tensor.ringSheaf Y.O))
        (ComplexShape.up ℤ) ⥤
      HomotopyCategory (SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O))
        (ComplexShape.up ℤ) :=
  (f.toModulesHom.pullbackModules).mapHomotopyCategory (ComplexShape.up ℤ)

/-- The functor `f^*` from complexes up to homotopy to the derived category. -/
abbrev pullbackOnHomotopy (f : RingedToposHom X Y) :
    HomotopyCategory (SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) (ComplexShape.up ℤ) ⥤
      DerivedCategory (SheafOfModules.{w} (Tensor.ringSheaf X.O)) :=
  pullbackMapHomotopy f ⋙ DerivedCategory.Qh

/-- The functor `f_*` on complexes up to homotopy. -/
abbrev pushforwardMapHomotopy (f : RingedToposHom X Y) :
    HomotopyCategory (SheafOfModules.{w} (Tensor.ringSheaf X.O)) (ComplexShape.up ℤ) ⥤
      HomotopyCategory (SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) (ComplexShape.up ℤ) :=
  (pushforwardModules f).mapHomotopyCategory (ComplexShape.up ℤ)

/-- The functor `f^*` is left adjoint to `f_*` on complexes up to homotopy. -/
@[stacks 03D7 "on unbounded homotopy categories"]
def pullbackAdjPushforwardMapHomotopy (f : RingedToposHom X Y) :
    pullbackMapHomotopy f ⊣ pushforwardMapHomotopy f :=
  letI := (pullbackAdjPushforwardModules f).right_adjoint_additive
  (pullbackAdjPushforwardModules f).mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)

/-- A functor `Lf^*` that is computed by `f^*` on a class of complexes that resolve all others. -/
structure LeftDerivedPullback (f : RingedToposHom X Y) where
  /-- The complexes on which `Lf^*` is `f^*`. -/
  resolving : ObjectProperty
    (HomotopyCategory (SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) (ComplexShape.up ℤ))
  /-- Every complex of `O_D`-modules receives a quasi-isomorphism from one in the resolving
  class. -/
  exists_resolution (M : HomotopyCategory (SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ)) :
    ∃ (N : HomotopyCategory (SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ)) (_ : resolving N) (s : N ⟶ M), targetQuasiIso Y s
  /-- Degreewise pullback takes a quasi-isomorphism between complexes in the resolving class to
  a quasi-isomorphism. -/
  isIso_map {M N : HomotopyCategory (SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ)} (s : M ⟶ N) :
    targetQuasiIso Y s → resolving M → resolving N → IsIso ((pullbackOnHomotopy f).map s)
  /-- The total left derived pullback `Lf^*`. -/
  functor : DerivedCategory (SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) ⥤
    DerivedCategory (SheafOfModules.{w} (Tensor.ringSheaf X.O))
  /-- Its canonical comparison map, from the localization of degreewise pullback. -/
  comparison : DerivedCategory.Qh ⋙ functor ⟶ pullbackOnHomotopy f
  /-- The comparison map is invertible on the resolving class. -/
  isIso_comparison (M : HomotopyCategory (SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ)) : resolving M → IsIso (comparison.app M)

namespace LeftDerivedPullback

variable {f : RingedToposHom X Y}

/-- The functor `Lf^*` of a resolving class on which `f^*` inverts quasi-isomorphisms. -/
def ofResolving (f : RingedToposHom X Y)
    (P : ObjectProperty
      (HomotopyCategory (SheafOfModules.{w'} (Tensor.ringSheaf Y.O)) (ComplexShape.up ℤ)))
    (hP : ∀ M, ∃ (N : _) (_ : P N) (s : N ⟶ M), targetQuasiIso Y s)
    (hF : ∀ {M N} (s : M ⟶ N), targetQuasiIso Y s → P M → P N →
      IsIso ((pullbackOnHomotopy f).map s)) :
    LeftDerivedPullback f :=
  letI : (pullbackOnHomotopy f).HasPointwiseLeftDerivedFunctor (targetQuasiIso Y) :=
    LeftDerivedByResolutions.hasPointwiseLeftDerivedFunctor_of_resolutions _ P hP _
      (fun s hs hM hN ↦ hF s hs hM hN)
  { resolving := P
    exists_resolution := hP
    isIso_map := fun s hs hM hN ↦ hF s hs hM hN
    functor := (pullbackOnHomotopy f).totalLeftDerived DerivedCategory.Qh (targetQuasiIso Y)
    comparison :=
      (pullbackOnHomotopy f).totalLeftDerivedCounit DerivedCategory.Qh (targetQuasiIso Y)
    isIso_comparison := fun M hM ↦
      LeftDerivedByResolutions.isIso_app_of_resolutions _ P hP _
        (fun s hs hM' hN' ↦ hF s hs hM' hN') DerivedCategory.Qh _ _ M hM }

/-- `Lf^*` is the left derived functor of `f^*`. -/
theorem isLeftDerivedFunctor (d : LeftDerivedPullback f) :
    d.functor.IsLeftDerivedFunctor d.comparison (targetQuasiIso Y) :=
  LeftDerivedByResolutions.isLeftDerivedFunctor_of_isIso_on_resolutions _ d.resolving
    d.exists_resolution _ (fun s hs hM hN ↦ d.isIso_map s hs hM hN) DerivedCategory.Qh
    d.functor d.comparison d.isIso_comparison

variable [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (Tensor.ringSheaf X.O))]

/-- `Rf_* ∘ Lf^*` is the left derived functor of `Rf_* ∘ f^*`. -/
theorem isLeftDerivedFunctor_comp (d : LeftDerivedPullback f) :
    (d.functor ⋙ derivedPushforward (X := X) (Y := Y) f).IsLeftDerivedFunctor
      ((DerivedCategory.Qh.associator d.functor (derivedPushforward (X := X) (Y := Y) f)).inv ≫
        Functor.whiskerRight d.comparison (derivedPushforward (X := X) (Y := Y) f))
      (targetQuasiIso Y) :=
  letI := d.isLeftDerivedFunctor
  LeftDerivedByResolutions.isLeftDerivedFunctor_postcomp_of_resolutions _ d.resolving
    d.exists_resolution _
    (fun s hs hM hN ↦ d.isIso_map s hs hM hN) DerivedCategory.Qh d.functor d.comparison
    (derivedPushforward (X := X) (Y := Y) f)

end LeftDerivedPullback

variable [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (Tensor.ringSheaf X.O))]

/-- `Lf^*` is left adjoint to `Rf_*`. -/
def derivedPullbackPushforwardAdjunction (f : RingedToposHom X Y)
    (d : LeftDerivedPullback f) : d.functor ⊣ derivedPushforward (X := X) (Y := Y) f :=
  letI := d.isLeftDerivedFunctor
  letI := d.isLeftDerivedFunctor_comp
  UnboundedComplexes.derivedAdjunction (pullbackAdjPushforwardMapHomotopy f) (targetQuasiIso Y)
    d.comparison
    ((pushforwardOnHomotopy (X := X) (Y := Y) f).totalRightDerivedUnit DerivedCategory.Qh
      (sourceQuasiIso X))

/-- The unit of `Lf^* ⊣ Rf_*` is induced by that of `f^* ⊣ f_*`. -/
theorem derivedPullbackPushforwardAdjunction_unit_fac (f : RingedToposHom X Y)
    (d : LeftDerivedPullback f)
    (M : HomotopyCategory (SheafOfModules.{w'} (Tensor.ringSheaf Y.O))
      (ComplexShape.up ℤ)) :
    (derivedPullbackPushforwardAdjunction f d).unit.app (DerivedCategory.Qh.obj M) ≫
        (derivedPushforward (X := X) (Y := Y) f).map (d.comparison.app M) =
      DerivedCategory.Qh.map ((pullbackAdjPushforwardMapHomotopy f).unit.app M) ≫
        ((pushforwardOnHomotopy (X := X) (Y := Y) f).totalRightDerivedUnit DerivedCategory.Qh
          (sourceQuasiIso X)).app ((pullbackMapHomotopy f).obj M) :=
  letI := d.isLeftDerivedFunctor
  letI := d.isLeftDerivedFunctor_comp
  UnboundedComplexes.derivedAdjunction_unit_app (pullbackAdjPushforwardMapHomotopy f)
    (targetQuasiIso Y) d.comparison
    ((pushforwardOnHomotopy (X := X) (Y := Y) f).totalRightDerivedUnit DerivedCategory.Qh
      (sourceQuasiIso X)) M

/-- The counit of `Lf^* ⊣ Rf_*` is induced by that of `f^* ⊣ f_*`. -/
theorem derivedPullbackPushforwardAdjunction_counit_fac (f : RingedToposHom X Y)
    (d : LeftDerivedPullback f)
    (K : HomotopyCategory (SheafOfModules.{w} (Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ)) :
    d.functor.map
        (((pushforwardOnHomotopy (X := X) (Y := Y) f).totalRightDerivedUnit DerivedCategory.Qh
          (sourceQuasiIso X)).app K) ≫
        (derivedPullbackPushforwardAdjunction f d).counit.app (DerivedCategory.Qh.obj K) =
      d.comparison.app ((pushforwardMapHomotopy f).obj K) ≫
        DerivedCategory.Qh.map ((pullbackAdjPushforwardMapHomotopy f).counit.app K) :=
  letI := d.isLeftDerivedFunctor
  letI := d.isLeftDerivedFunctor_comp
  UnboundedComplexes.derivedAdjunction_counit_app (pullbackAdjPushforwardMapHomotopy f)
    (targetQuasiIso Y) d.comparison
    ((pushforwardOnHomotopy (X := X) (Y := Y) f).totalRightDerivedUnit DerivedCategory.Qh
      (sourceQuasiIso X)) K

end DCAG.Cohomology.DerivedPushforward
