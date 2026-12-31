/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechAndResolutions/KInjectiveRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.OpenImmersionPullback
import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
import Preliminaries.Tags.StacksAttribute

/-!
# Restricting a derived direct image to an open subspace

Consider a Cartesian square of ringed spaces
```
U ----g---> V
|           |
i           j
|           |
v           v
X ----f---> Y
```
in which `i` and `j` are open immersions.  Then `(Rf_* E)|_V ≅ Rg_* (E|_U)`, naturally in `E`.

## Main definitions

* `pushforwardRestrictMap f i j g w`: the base change map `j^* f_* ⟶ g_* i^*`.
* `derivedPushforwardRestrictIso`: the isomorphism `(Rf_* E)|_V ≅ Rg_* (E|_U)` ([Stacks, Tag 08FE]).

## Main results

* `openImmersionModulePullback_preservesHomology`,
  `openImmersionModulePullback_preservesKInjective`: pullback along an open immersion is exact and
  preserves K-injective complexes.
* `derivedRestrictionUnit_isIso`: a right derived functor of this pullback is the pullback itself.
* `pushforwardRestrictMap_isIso`: the base change map is an isomorphism for a Cartesian square.

## References

* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
* [Stacks Project, Tag 08BS](https://stacks.math.columbia.edu/tag/08BS)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.HigherDirectImage DCAG.Cohomology.RelativeMayerVietoris
open DCAG.Injectives.KInjectiveResolution

namespace DCAG.Cohomology

universe u

-- Sections of a sheaf pushforward along a continuous functor are sections over the image.  Maps
-- between the two sides are composed below, so the definition has to reduce at implicit
-- transparency.
attribute [local implicit_reducible] CategoryTheory.Functor.sheafPushforwardContinuous

/-- For a commutative square, `f_* i_* ≅ j_* g_*`. -/
noncomputable def pushforwardSquareIso {X Y U V : RingedSpace.{u, u}} (f : X ⟶ Y) (i : U ⟶ X)
    (j : V ⟶ Y) (g : U ⟶ V) (w : i ≫ f = g ≫ j) :
    modulePushforward i ⋙ modulePushforward f ≅ modulePushforward g ⋙ modulePushforward j :=
  modulePushforwardComp i f ≪≫ eqToIso (congrArg modulePushforward w) ≪≫
    (modulePushforwardComp g j).symm

/-- The base change map `j^* f_* ⟶ g_* i^*` of a commutative square of ringed spaces.  It
corresponds to `f_* ⟶ f_* i_* i^* ≅ j_* g_* i^*` under the adjunction of `j^*` and `j_*`. -/
noncomputable def pushforwardRestrictMap
    {X Y U V : RingedSpace.{u, u}}
    (f : X ⟶ Y) (i : U ⟶ X) (j : V ⟶ Y) (g : U ⟶ V)
    (w : i ≫ f = g ≫ j) :
    modulePushforward f ⋙ modulePullback j ⟶ modulePullback i ⋙ modulePushforward g :=
  ((modulePullbackPushforwardAdjunction j).whiskerRight
    (SheafOfModules.{u} (structureSheafRing X))).homEquiv _ _ |>.symm <|
      (Functor.leftUnitor (modulePushforward f)).inv ≫
        Functor.whiskerRight (modulePullbackPushforwardAdjunction i).unit
          (modulePushforward f) ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (modulePullback i) (pushforwardSquareIso f i j g w).hom ≫
        (Functor.associator _ _ _).inv

/-- In a Cartesian square of ringed spaces whose verticals are open immersions, the image of the
left vertical is the inverse image of the image of the right vertical. -/
theorem openImmersion_range_eq_preimage
    {X Y U V : RingedSpace.{u, u}}
    (f : X ⟶ Y) (i : U ⟶ X) (j : V ⟶ Y) (g : U ⟶ V)
    [SheafedSpace.IsOpenImmersion j]
    (h : IsPullback i g f j) :
    Set.range i.hom.base = f.hom.base ⁻¹' Set.range j.hom.base := by
  refine Set.Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨u, rfl⟩
    exact ⟨g.hom.base u, (congrArg (fun q : U ⟶ Y ↦ q.hom.base u) h.w).symm⟩
  · have hj : (openImmersionImageIso j).inv ≫ j = openSubspaceInclusion Y (immImage j) :=
      (Iso.inv_comp_eq _).2 (openImmersionImageIso_hom_comp j).symm
    have hw : openSubspaceInclusion X (preimageOpen f (immImage j)) ≫ f =
        (restrictedMorphism f (immImage j) ≫ (openImmersionImageIso j).inv) ≫ j := by
      rw [restrictedMorphism_comp_openSubspaceInclusion, Category.assoc, hj]
    exact ⟨(h.lift _ _ hw).hom.base ⟨x, hx⟩,
      congrArg (fun q : restrictToOpen X (preimageOpen f (immImage j)) ⟶ X ↦ q.hom.base ⟨x, hx⟩)
        (h.lift_fst _ _ hw)⟩

/-- An equivalence carries K-injective complexes to K-injective complexes. -/
private theorem isKInjective_mapHomologicalComplex_of_isEquivalence {C D : Type*} [Category* C]
    [Category* D] [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] [F.IsEquivalence]
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  have : F.inv.Additive := Functor.additive_of_preserves_binary_products _
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact F F.inv
    F.asEquivalence.symm.toAdjunction I

/-- Pullback of sheaves of modules along an open immersion of ringed spaces preserves
homology. -/
theorem openImmersionModulePullback_preservesHomology
    {X U : RingedSpace.{u, u}} (i : U ⟶ X) [SheafedSpace.IsOpenImmersion i] :
    (modulePullback i).PreservesHomology :=
  have : (modulePullback i).IsLeftAdjoint := (modulePullbackPushforwardAdjunction i).isLeftAdjoint
  Functor.preservesHomologyOfExact _

/-- Pullback of sheaves of modules along an open immersion of ringed spaces carries K-injective
complexes to K-injective complexes. -/
theorem openImmersionModulePullback_preservesKInjective
    {X U : RingedSpace.{u, u}} (i : U ⟶ X) [SheafedSpace.IsOpenImmersion i]
    (I : CochainComplex (SheafOfModules.{u} (structureSheafRing X)) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((modulePullback i).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) := by
  let e := openImmersionImageIso i
  have := modulePullbackIso_isEquivalence e
  have : (modulePullback e.hom).Additive := modulePullback_additive e.hom
  have : CochainComplex.IsKInjective (((moduleRestriction X (immImage i)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I) :=
    ExtensionByZeroModules.isKInjective_jStar (immImage i) (structureSheafRing X) I
  have : CochainComplex.IsKInjective (((moduleRestriction X (immImage i) ⋙
      modulePullback e.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    isKInjective_mapHomologicalComplex_of_isEquivalence (modulePullback e.hom)
      (((moduleRestriction X (immImage i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  let ε : moduleRestriction X (immImage i) ⋙ modulePullback e.hom ≅ modulePullback i :=
    Functor.isoWhiskerRight (modulePullbackOpenInclusionIso X (immImage i)) _ ≪≫
      (modulePullbackOpenImmersionIso i).symm
  exact CochainComplex.isKInjective_of_iso
    ((NatIso.mapHomologicalComplex ε (ComplexShape.up ℤ)).app I)

/-- The unit of a chosen right derived functor of an exact functor is an isomorphism. -/
theorem chosenRightDerivedUnit_isIso_of_preservesHomology
    {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [F.PreservesHomology]
    (R : DerivedCategory A ⥤ DerivedCategory B)
    (alpha : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor alpha (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))] :
    IsIso alpha := by
  let : PreservesFiniteLimits F := Functor.preservesFiniteLimits_of_preservesHomology F
  let : PreservesFiniteColimits F := Functor.preservesFiniteColimits_of_preservesHomology F
  let e := F.mapDerivedCategoryFactorsh
  have hstd : F.mapDerivedCategory.IsRightDerivedFunctor e.inv
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts _ F.mapDerivedCategory e
  let e' := Functor.rightDerivedUnique R F.mapDerivedCategory alpha e.inv
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
  have h : alpha ≫ Functor.whiskerLeft DerivedCategory.Qh e'.hom = e.inv := by
    simp [e', Functor.rightDerivedNatIso, Functor.rightDerivedNatTrans]
  have : IsIso (alpha ≫ Functor.whiskerLeft DerivedCategory.Qh e'.hom) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right alpha (Functor.whiskerLeft DerivedCategory.Qh e'.hom)

/-- The unit of a right derived functor of pullback along an open immersion is an isomorphism. -/
theorem derivedRestrictionUnit_isIso
    {X U : RingedSpace.{u, u}} (i : U ⟶ X) [SheafedSpace.IsOpenImmersion i]
    [HasDerivedCategory (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory (SheafOfModules.{u} (structureSheafRing U))]
    (Ri : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing U)))
    (alpha : (modulePullback i).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Ri)
    [Ri.IsRightDerivedFunctor alpha
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :
    IsIso alpha := by
  let : (modulePullback i).PreservesHomology :=
    openImmersionModulePullback_preservesHomology i
  exact chosenRightDerivedUnit_isIso_of_preservesHomology
    (modulePullback i) Ri alpha

/-- The counit of the restriction adjunction along an open immersion is an isomorphism. -/
private theorem openImmersionRestriction_counit_isIso
    {X U : RingedSpace.{u, u}} (i : U ⟶ X) [hi : SheafedSpace.IsOpenImmersion i]
    (M : SheafOfModules.{u} (structureSheafRing U)) :
    IsIso ((immRestrictAdjunction i).counit.app M) := by
  have : Mono i.hom.base := (TopCat.mono_iff_injective _).2 hi.base_open.injective
  have : IsIso hi.base_open.isOpenMap.adjunction.unit := inferInstance
  let T := SheafOfModules.forget (structureSheafRing U) ⋙ PresheafOfModules.toPresheaf _
  have : IsIso (T.map ((immRestrictAdjunction i).counit.app M)) := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro W
    change IsIso (M.val.presheaf.map
      (hi.base_open.isOpenMap.adjunction.unit.app W.unop).op)
    infer_instance
  exact isIso_of_reflects_iso _ T

/-- The counit of `i^* ⊣ i_*` is an isomorphism for an open immersion `i`. -/
theorem openImmersionPullback_counit_isIso
    {X U : RingedSpace.{u, u}} (i : U ⟶ X) [SheafedSpace.IsOpenImmersion i]
    (M : SheafOfModules.{u} (structureSheafRing U)) :
    IsIso ((modulePullbackPushforwardAdjunction i).counit.app M) := by
  let a := immRestrictAdjunction i
  let b := modulePullbackPushforwardAdjunction i
  have : IsIso (a.counit.app M) := openImmersionRestriction_counit_isIso i M
  have h := Adjunction.leftAdjointUniq_hom_app_counit a b M
  have : IsIso ((Adjunction.leftAdjointUniq a b).hom.app _ ≫ b.counit.app M) := by
    rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left ((Adjunction.leftAdjointUniq a b).hom.app _) (b.counit.app M)

/-- Over an open contained in the image of an open immersion `i`, the unit of `i^* ⊣ i_*` is an
isomorphism on sections. -/
theorem openImmersion_unit_app_isIso
    {X U : RingedSpace.{u, u}} (i : U ⟶ X) [hi : SheafedSpace.IsOpenImmersion i]
    (M : SheafOfModules.{u} (structureSheafRing X)) (W : Opens X)
    (hW : (W : Set X) ⊆ Set.range i.hom.base) :
    IsIso (((modulePullbackPushforwardAdjunction i).unit.app M).val.app (Opposite.op W)) := by
  let a := hi.base_open.isOpenMap.adjunction
  have : IsIso (a.counit.app W) := by
    refine ⟨⟨homOfLE fun x hx ↦ ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
    obtain ⟨z, rfl⟩ := hW hx
    exact ⟨z, hx, rfl⟩
  let a₁ := immRestrictAdjunction i
  let a₂ := modulePullbackPushforwardAdjunction i
  have : IsIso ((a₁.unit.app M).val.app (Opposite.op W)) := by
    let T := forget₂ (ModuleCat ((structureSheafRing X).obj.obj (Opposite.op W))) AddCommGrpCat
    have : IsIso (T.map ((a₁.unit.app M).val.app (Opposite.op W))) := by
      change IsIso (M.val.presheaf.map (a.counit.app W).op)
      infer_instance
    exact isIso_of_reflects_iso _ T
  have h := Adjunction.unit_leftAdjointUniq_hom_app a₁ a₂ M
  rw [← h]
  change IsIso ((SheafOfModules.evaluation _ (Opposite.op W)).map
    (a₁.unit.app M ≫ (modulePushforward i).map
      ((Adjunction.leftAdjointUniq a₁ a₂).hom.app M)))
  rw [Functor.map_comp]
  have : IsIso ((SheafOfModules.evaluation _ (Opposite.op W)).map (a₁.unit.app M)) :=
    ‹IsIso ((a₁.unit.app M).val.app (Opposite.op W))›
  infer_instance

/-- A map of sheaves of modules whose sections over every open in the image of an open
immersion `i` are isomorphisms becomes an isomorphism after pullback along `i`. -/
theorem openImmersionPullback_map_isIso
    {X U : RingedSpace.{u, u}} (i : U ⟶ X) [hi : SheafedSpace.IsOpenImmersion i]
    {M N : SheafOfModules.{u} (structureSheafRing X)} (t : M ⟶ N)
    (ht : ∀ W : Opens U, IsIso (t.val.app (Opposite.op (hi.base_open.functor.obj W)))) :
    IsIso ((modulePullback i).map t) := by
  let F := immRestrict i
  have : IsIso (F.map t) := by
    let T := SheafOfModules.forget (structureSheafRing U) ⋙ PresheafOfModules.toPresheaf _
    have : IsIso (T.map (F.map t)) := by
      apply (NatTrans.isIso_iff_isIso_app _).2
      intro W
      have := ht W.unop
      change IsIso ((forget₂ (ModuleCat _) AddCommGrpCat).map
        (t.val.app (Opposite.op (hi.base_open.functor.obj W.unop))))
      infer_instance
    exact isIso_of_reflects_iso _ T
  let e := Adjunction.leftAdjointUniq (immRestrictAdjunction i)
    (modulePullbackPushforwardAdjunction i)
  have he : (modulePullback i).map t = e.inv.app M ≫ F.map t ≫ e.hom.app N := by
    simp
  rw [he]
  infer_instance

/-- The base change map on a sheaf of modules `M`: the image under `j^*` of `f_* M ⟶ f_* i_* i^* M`
and of `f_* i_* ≅ j_* g_*`, followed by the counit. -/
private theorem pushforwardRestrictMap_app {X Y U V : RingedSpace.{u, u}} (f : X ⟶ Y) (i : U ⟶ X)
    (j : V ⟶ Y) (g : U ⟶ V) (w : i ≫ f = g ≫ j) (M : SheafOfModules.{u} (structureSheafRing X)) :
    (pushforwardRestrictMap f i j g w).app M =
      (modulePullback j).map
        ((modulePushforward f).map ((modulePullbackPushforwardAdjunction i).unit.app M)) ≫
      (modulePullback j).map
        ((pushforwardSquareIso f i j g w).hom.app ((modulePullback i).obj M)) ≫
      (modulePullbackPushforwardAdjunction j).counit.app
        ((modulePushforward g).obj ((modulePullback i).obj M)) := by
  dsimp only [pushforwardRestrictMap]
  rw [Adjunction.homEquiv_symm_apply]
  change (modulePullback j).map
    (𝟙 _ ≫ (modulePushforward f).map ((modulePullbackPushforwardAdjunction i).unit.app M) ≫ 𝟙 _ ≫
      (pushforwardSquareIso f i j g w).hom.app ((modulePullback i).obj M) ≫ 𝟙 _) ≫
    (𝟙 _ ≫ (modulePullbackPushforwardAdjunction j).counit.app
      ((modulePushforward g).obj ((modulePullback i).obj M)) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]

/-- For a Cartesian square whose verticals are open immersions, the base change map is an
isomorphism. -/
theorem pushforwardRestrictMap_isIso
    {X Y U V : RingedSpace.{u, u}}
    (f : X ⟶ Y) (i : U ⟶ X) (j : V ⟶ Y) (g : U ⟶ V)
    [SheafedSpace.IsOpenImmersion i] [hj : SheafedSpace.IsOpenImmersion j]
    (h : IsPullback i g f j) : IsIso (pushforwardRestrictMap f i j g h.w) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun M ↦ ?_
  have : IsIso ((modulePullback j).map
      ((modulePushforward f).map ((modulePullbackPushforwardAdjunction i).unit.app M))) := by
    refine openImmersionPullback_map_isIso j _ fun W ↦ ?_
    have := openImmersion_unit_app_isIso i M
      ((Opens.map f.hom.base).obj (hj.base_open.functor.obj W)) (by
        rw [openImmersion_range_eq_preimage f i j g h]
        rintro x ⟨z, hz, he⟩
        exact ⟨z, he⟩)
    exact (ModuleCat.restrictScalars ((structureSheafHom f).hom.app
      (Opposite.op (hj.base_open.functor.obj W))).hom).map_isIso
        (((modulePullbackPushforwardAdjunction i).unit.app M).val.app
          (Opposite.op ((Opens.map f.hom.base).obj (hj.base_open.functor.obj W))))
  have := openImmersionPullback_counit_isIso j
    ((modulePushforward g).obj ((modulePullback i).obj M))
  rw [pushforwardRestrictMap_app]
  infer_instance

/-- The composite of two right derived functors is a right derived functor of the composite,
provided the second unit is an isomorphism at the image of every K-injective complex. -/
theorem composite_isRightDerivedFunctor
    {A B C : Type*} [Category A] [Category B] [Category C]
    [Abelian A] [Abelian B] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    (hA : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f)
    (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]
    (RF : DerivedCategory A ⥤ DerivedCategory B)
    (RG : DerivedCategory B ⥤ DerivedCategory C)
    (αF : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RF)
    (αG : G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ RG)
    [RF.IsRightDerivedFunctor αF (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hG : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      IsIso (αG.app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj
        ((HomotopyCategory.quotient _ _).obj I)))) :
    (RF ⋙ RG).IsRightDerivedFunctor
      (Functor.whiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℤ)) αG ≫
        Functor.whiskerRight αF RG)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  refine isRightDerivedFunctor_of_isIso_app_quotient_isKInjective hA _ _ _ fun I hI ↦ ?_
  have := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hA).2
      DerivedCategory.Qh RF αF I hI
  have := hG I hI
  change IsIso (αG.app _ ≫ RG.map (αF.app _))
  infer_instance

/-- Restriction along an open immersion `i`, followed by direct image along `g`: the composite of
the right derived functors is a right derived functor of the composite. -/
theorem openImmersion_comp_isRightDerivedFunctor {X U V : RingedSpace.{u, u}} (i : U ⟶ X)
    [SheafedSpace.IsOpenImmersion i] (g : U ⟶ V)
    [HasDerivedCategory (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory (SheafOfModules.{u} (structureSheafRing U))]
    [HasDerivedCategory (SheafOfModules.{u} (structureSheafRing V))]
    (Ri : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing U)))
    (Rg : DerivedCategory (SheafOfModules.{u} (structureSheafRing U)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing V)))
    (αi : (modulePullback i).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Ri)
    (αg : (modulePushforward g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rg)
    [Ri.IsRightDerivedFunctor αi (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [Rg.IsRightDerivedFunctor αg (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :
    (Ri ⋙ Rg).IsRightDerivedFunctor
      (Functor.whiskerLeft ((modulePullback i).mapHomotopyCategory (ComplexShape.up ℤ)) αg ≫
        Functor.whiskerRight αi Rg)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
  composite_isRightDerivedFunctor (DerivedAdjunctionOnRingedSpaces.exists_quasiIso_isKInjective X)
    (modulePullback i) (modulePushforward g) Ri Rg αi αg fun K _ ↦
      (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
        ((modulePushforward g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
        (DerivedAdjunctionOnRingedSpaces.exists_quasiIso_isKInjective U)).2 DerivedCategory.Qh Rg αg
        (((modulePullback i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
        (openImmersionModulePullback_preservesKInjective i K)

/-- For a Cartesian square whose vertical maps are open immersions, restriction commutes with
pushforward on homotopy categories: `(f_* I)|_V ≅ g_* (I|_U)`. -/
noncomputable def pushforwardRestrictHomotopyIso
    {X Y U V : RingedSpace.{u, u}}
    (f : X ⟶ Y) (i : U ⟶ X) (j : V ⟶ Y) (g : U ⟶ V)
    [SheafedSpace.IsOpenImmersion i] [SheafedSpace.IsOpenImmersion j]
    (h : IsPullback i g f j) :
    (modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (modulePullback j).mapHomotopyCategory (ComplexShape.up ℤ) ≅
      (modulePullback i).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (modulePushforward g).mapHomotopyCategory (ComplexShape.up ℤ) := by
  have : IsIso (pushforwardRestrictMap f i j g h.w) := pushforwardRestrictMap_isIso f i j g h
  let e : (modulePushforward f ⋙ modulePullback j).mapHomotopyCategory (ComplexShape.up ℤ) ≅
      (modulePullback i ⋙ modulePushforward g).mapHomotopyCategory (ComplexShape.up ℤ) :=
    { hom := (pushforwardRestrictMap f i j g h.w).mapHomotopyCategory (ComplexShape.up ℤ)
      inv := (inv (pushforwardRestrictMap f i j g h.w)).mapHomotopyCategory (ComplexShape.up ℤ)
      hom_inv_id := by rw [← NatTrans.mapHomotopyCategory_comp]; simp
      inv_hom_id := by rw [← NatTrans.mapHomotopyCategory_comp]; simp }
  exact (Functor.mapHomotopyCategoryCompIso
    (Iso.refl (modulePushforward f ⋙ modulePullback j)) (ComplexShape.up ℤ)) ≪≫ e ≪≫
    (Functor.mapHomotopyCategoryCompIso
      (Iso.refl (modulePullback i ⋙ modulePushforward g)) (ComplexShape.up ℤ)).symm

/-- **Restriction of a derived direct image to an open subspace.** In a Cartesian square of ringed
spaces
```
U ----g---> V
|           |
i           j
|           |
v           v
X ----f---> Y
```
in which `i` and `j` are open immersions, restricting the derived direct image along `j` is
naturally isomorphic to the derived direct image along `g` of the restriction along `i`.  The four
derived functors are arbitrary. -/
@[stacks 08FE]
noncomputable def derivedPushforwardRestrictIso
    {X Y U V : RingedSpace.{u, u}}
    (f : X ⟶ Y) (i : U ⟶ X) (j : V ⟶ Y) (g : U ⟶ V)
    [SheafedSpace.IsOpenImmersion i] [SheafedSpace.IsOpenImmersion j]
    (h : IsPullback i g f j)
    [HasDerivedCategory (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory (SheafOfModules.{u} (structureSheafRing Y))]
    [HasDerivedCategory (SheafOfModules.{u} (structureSheafRing U))]
    [HasDerivedCategory (SheafOfModules.{u} (structureSheafRing V))]
    (Rf : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
    (Rg : DerivedCategory (SheafOfModules.{u} (structureSheafRing U)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing V)))
    (Ri : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing U)))
    (Rj : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing V)))
    (αf : (modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
    (αg : (modulePushforward g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rg)
    (αi : (modulePullback i).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Ri)
    (αj : (modulePullback j).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rj)
    [Rf.IsRightDerivedFunctor αf
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [Rg.IsRightDerivedFunctor αg
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [Ri.IsRightDerivedFunctor αi
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [Rj.IsRightDerivedFunctor αj
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :
    Rf ⋙ Rj ≅ Ri ⋙ Rg := by
  let F := (modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ)
  let G := (modulePushforward g).mapHomotopyCategory (ComplexShape.up ℤ)
  let I := (modulePullback i).mapHomotopyCategory (ComplexShape.up ℤ)
  let J := (modulePullback j).mapHomotopyCategory (ComplexShape.up ℤ)
  let βf : (F ⋙ J) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ (Rf ⋙ Rj) :=
    Functor.whiskerLeft F αj ≫ Functor.whiskerRight αf Rj
  let βg : (I ⋙ G) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ (Ri ⋙ Rg) :=
    Functor.whiskerLeft I αg ≫ Functor.whiskerRight αi Rg
  let W := HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)
  have : (Rf ⋙ Rj).IsRightDerivedFunctor βf W :=
    have := derivedRestrictionUnit_isIso j Rj αj
    composite_isRightDerivedFunctor
      (DerivedAdjunctionOnRingedSpaces.exists_quasiIso_isKInjective X)
      (modulePushforward f) (modulePullback j) Rf Rj αf αj fun _ _ ↦ inferInstance
  have : (Ri ⋙ Rg).IsRightDerivedFunctor βg W :=
    openImmersion_comp_isRightDerivedFunctor i g Ri Rg αi αg
  exact Functor.rightDerivedNatIso (Rf ⋙ Rj) (Ri ⋙ Rg) βf βg W
    (Functor.isoWhiskerRight (pushforwardRestrictHomotopyIso f i j g h) DerivedCategory.Qh)

end DCAG.Cohomology

end
