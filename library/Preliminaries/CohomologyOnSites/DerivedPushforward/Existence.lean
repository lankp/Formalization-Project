/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/Existence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianEnlargement
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.GeneratingFamily
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.WeakBrownRepresentability
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.ModulesOnSites.GrothendieckAbelianSmall
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction

/-!
# The unbounded derived direct image of a morphism of ringed topoi

A functor on the homotopy category `K(A)` of a Grothendieck abelian category has a right derived
functor on `D(A)`, and K-injective complexes compute it. For a morphism of ringed topoi
`f : (Sh(C), O_C) ⟶ (Sh(D), O_D)` this gives the derived direct image `Rf_* : D(O_C) ⥤ D(O_D)`.

## Main definitions

* `DCAG.Cohomology.UnboundedComplexes.derivedAdjunction`: the adjunction of the derived functors of
  adjoint functors.
* `DCAG.Cohomology.DerivedPushforward.derivedPushforward`: the functor `Rf_*`.
* `DCAG.Cohomology.DerivedPushforward.derivedPushforwardUnit`: the comparison `f_* ⟶ Rf_*`.

## Main results

* `DCAG.Cohomology.UnboundedComplexes.hasPointwiseRightDerivedFunctor`: the existence of right
  derived functors.
* `DCAG.Cohomology.UnboundedComplexes.isIso_app_of_isKInjective`: K-injective complexes compute
  them.
* `DCAG.Cohomology.UnboundedComplexes.isRightDerivedFunctor_comp`: they stay right derived functors
  after composition with any functor.

## Implementation notes

The modules of a ringed topos are assumed to form a Grothendieck abelian category, instead of a
small site: this also holds for the small étale site of an algebraic space, which is only
essentially small.

## References

* [Stacks Project, Tag 07A5](https://stacks.math.columbia.edu/tag/07A5)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DCAG.Cohomology.UnboundedComplexes

universe w v u v₂ u₂ v₃ u₃ v₄ u₄

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]

/-- Every functor on the unbounded homotopy category of a Grothendieck abelian category has a
pointwise right derived functor for the quasi-isomorphisms. Source: [Stacks Project, Tag 07A5]. -/
@[sga "4 XVII 4.1.2" "partial"]
theorem hasPointwiseRightDerivedFunctor {H : Type u₂} [Category.{v₂} H]
    (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ H) :
    F.HasPointwiseRightDerivedFunctor (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{v, v₂,
    v₂, u, u₂, u₂} F (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _)).1

/-- The unit of a right derived functor on the derived category of a Grothendieck abelian category
is an isomorphism at every K-injective complex. Source: [Stacks Project, Tag 07A5]. -/
theorem isIso_app_of_isKInjective {H : Type u₂} [Category.{v₂} H]
    (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ H) {D : Type u₃} [Category.{v₃} D]
    (L : HomotopyCategory A (ComplexShape.up ℤ) ⥤ D)
    [L.IsLocalization (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] (RF : D ⥤ H)
    (α : F ⟶ L ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (I : CochainComplex A ℤ) (hI : I.IsKInjective) :
    IsIso (α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{v, v₂,
    v₃, u, u₂, u₃} F (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _)).2 L
      RF α I hI

/-- Every object of the unbounded derived category of a Grothendieck abelian category is
isomorphic to the image of a K-injective complex. -/
theorem exists_isKInjective_iso {D : Type u₃} [Category.{v₃} D]
    (L : HomotopyCategory A (ComplexShape.up ℤ) ⥤ D)
    [L.IsLocalization (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] (Z : D) :
    ∃ I : CochainComplex A ℤ, I.IsKInjective ∧
      Nonempty (L.obj ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I) ≅ Z) := by
  have := Localization.essSurj L (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
  obtain ⟨K, hK⟩ := HomotopyCategory.quotient_obj_surjective (L.objPreimage Z)
  obtain ⟨I, i, hI, hi⟩ := DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _ K
  have hmem : HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map i) := by
    rwa [HomotopyCategory.quotient_map_mem_quasiIso_iff]
  exact ⟨I, hI, ⟨(Localization.isoOfHom L _ _ hmem).symm ≪≫
    eqToIso (congrArg L.obj hK) ≪≫ L.objObjPreimageIso Z⟩⟩

/-- Let `RΦ` be the right derived functor of a functor `Φ` on the unbounded homotopy category of a
Grothendieck abelian category. For every functor `G`, the functor `RΦ ⋙ G` is the right derived
functor of `Φ ⋙ G`. -/
theorem isRightDerivedFunctor_comp {H : Type u₂} [Category.{v₂} H] {H' : Type u₄}
    [Category.{v₄} H'] (Φ : HomotopyCategory A (ComplexShape.up ℤ) ⥤ H) {D : Type u₃}
    [Category.{v₃} D] (L : HomotopyCategory A (ComplexShape.up ℤ) ⥤ D)
    [L.IsLocalization (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] (RΦ : D ⥤ H)
    (β : Φ ⟶ L ⋙ RΦ)
    [RΦ.IsRightDerivedFunctor β (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (G : H ⥤ H') :
    (RΦ ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight β G ≫ (Functor.associator L RΦ G).hom)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  have hpt : (Φ ⋙ G).HasPointwiseRightDerivedFunctor
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := hasPointwiseRightDerivedFunctor _
  rw [Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    ((Φ ⋙ G).totalRightDerived L (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    ((Φ ⋙ G).totalRightDerivedUnit L (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)), NatTrans.isIso_iff_isIso_app]
  intro Z
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_isKInjective_iso L Z
  rw [NatTrans.isIso_app_iff_of_iso _ e.symm]
  have h₁ := isIso_app_of_isKInjective (Φ ⋙ G) L _
    ((Φ ⋙ G).totalRightDerivedUnit L (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))) I hI
  have h₂ := isIso_app_of_isKInjective Φ L RΦ β I hI
  have : IsIso ((Functor.whiskerRight β G ≫ (Functor.associator L RΦ G).hom).app
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) := by
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Category.comp_id]
    infer_instance
  exact IsIso.of_isIso_fac_left (Functor.rightDerived_fac_app _ _ _ _ _ _)

section Adjunction

variable {C : Type u₂} [Category.{v₂} C] {G : C ⥤ HomotopyCategory A (ComplexShape.up ℤ)}
  {F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ C} (adj : G ⊣ F) (W : MorphismProperty C)
  {D : Type u₃} [Category.{v₃} D] {L : C ⥤ D} [L.IsLocalization W]
  {E : Type u₄} [Category.{v₄} E] {M : HomotopyCategory A (ComplexShape.up ℤ) ⥤ E}
  [M.IsLocalization (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
  {LG : D ⥤ E} {RF : E ⥤ D} (α : L ⋙ LG ⟶ G ⋙ M) (β : F ⋙ L ⟶ M ⋙ RF)
  [LG.IsLeftDerivedFunctor α W]
  [RF.IsRightDerivedFunctor β (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
  [(LG ⋙ RF).IsLeftDerivedFunctor
    ((Functor.associator L LG RF).inv ≫ Functor.whiskerRight α RF) W]

/-- Let `G ⊣ F` be an adjunction, with `F` defined on the unbounded homotopy category of a
Grothendieck abelian category. Let `LG` be a left derived functor of `G` for a class `W` of
morphisms, and `RF` a right derived functor of `F` for the quasi-isomorphisms. If `LG ⋙ RF` is a
left derived functor of `G ⋙ M ⋙ RF`, then `LG` is left adjoint to `RF`. Source: [Stacks Project,
Tag 09T5]. -/
@[sga "4 XVIII 3.1.5" "more general"]
def derivedAdjunction : LG ⊣ RF :=
  letI := isRightDerivedFunctor_comp (F ⋙ L) M RF β LG
  adj.derived W (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) α β

/-- The unit of `derivedAdjunction` is the one induced by the unit of `adj`. -/
theorem derivedAdjunction_unit_app (Z : C) :
    (derivedAdjunction adj W α β).unit.app (L.obj Z) ≫ RF.map (α.app Z) =
      L.map (adj.unit.app Z) ≫ β.app (G.obj Z) :=
  adj.derivedη_fac_app W α β Z

/-- The counit of `derivedAdjunction` is the one induced by the counit of `adj`. -/
theorem derivedAdjunction_counit_app (K : HomotopyCategory A (ComplexShape.up ℤ)) :
    LG.map (β.app K) ≫ (derivedAdjunction adj W α β).counit.app (M.obj K) =
      α.app (F.obj K) ≫ M.map (adj.counit.app K) :=
  have := isRightDerivedFunctor_comp (F ⋙ L) M RF β LG
  adj.derivedε_fac_app (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) α β K

end Adjunction

end DCAG.Cohomology.UnboundedComplexes

namespace DCAG.Cohomology.DerivedPushforward

universe w w' v u v' u'

open AlgebraicGeometry.RingedToposHom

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

/-- The degreewise direct image of complexes of sheaves of modules along a morphism of ringed topoi,
as a functor from the homotopy category to the derived category. -/
abbrev pushforwardOnHomotopy (f : RingedToposHom X Y) :
    HomotopyCategory (SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O))
        (ComplexShape.up ℤ) ⥤
      DerivedCategory (SheafOfModules.{w'} (SheafOfModules.Tensor.ringSheaf Y.O)) :=
  (pushforwardModules f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

variable [IsGrothendieckAbelian.{w} (SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O))]

/-- The degreewise direct image has a pointwise right derived functor on the unbounded derived
category. Source: [Stacks Project, Tag 07A5]. -/
instance pushforwardOnHomotopy_hasRightDerivedFunctor (f : RingedToposHom X Y) :
    (pushforwardOnHomotopy f).HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O))
        (ComplexShape.up ℤ)) :=
  UnboundedComplexes.hasPointwiseRightDerivedFunctor _

/-- The unbounded derived direct image `Rf_*` of a morphism of ringed topoi `f`. -/
abbrev derivedPushforward (f : RingedToposHom X Y) :
    DerivedCategory (SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O)) ⥤
      DerivedCategory (SheafOfModules.{w'} (SheafOfModules.Tensor.ringSheaf Y.O)) :=
  (pushforwardOnHomotopy f).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ))

/-- The comparison `f_* ⟶ Rf_*` of the degreewise direct image with the derived one. -/
abbrev derivedPushforwardUnit (f : RingedToposHom X Y) :
    pushforwardOnHomotopy f ⟶ DerivedCategory.Qh ⋙ derivedPushforward f :=
  (pushforwardOnHomotopy f).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (SheafOfModules.Tensor.ringSheaf X.O))
      (ComplexShape.up ℤ))

end DCAG.Cohomology.DerivedPushforward

end
