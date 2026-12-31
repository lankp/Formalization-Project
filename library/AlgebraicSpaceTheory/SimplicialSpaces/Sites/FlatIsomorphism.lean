/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/SemiRepresentable/Family/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Sheaf.DirectImage
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Isomorphisms of sheaves of commutative rings are flat

## Main results

* `AlgebraicGeometry.SheafOfModules.isFlatMap_of_isIso`: an isomorphism of sheaves of
  commutative rings is flat.

## Implementation notes

`DCAG.SheafOfModules.Tensor.ringSheaf O` is not an image of `sheafCompose`, so some instances are
given by hand.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 03ER
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SheafOfModules

universe v u w

/-- The target of `α : R ⟶ R'` as a module over `R`. -/
private noncomputable abbrev restrictUnit {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} {R R' : Sheaf J RingCat.{w}} (α : R ⟶ R') :
    _root_.SheafOfModules R :=
  (_root_.SheafOfModules.restrictScalars α).obj (_root_.SheafOfModules.unit R')

/-- The map `R ⟶ R'` as a morphism of modules over `R`. -/
private noncomputable def unitToRestrictUnit {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} {R R' : Sheaf J RingCat.{w}} (α : R ⟶ R') :
    _root_.SheafOfModules.unit R ⟶ restrictUnit α :=
  (restrictUnit α).unitHomEquiv.symm
    (_root_.PresheafOfModules.sectionsMk (fun V ↦ (1 : R'.obj.obj V))
      (fun _ _ a ↦ (R'.obj.map a).hom.map_one))

private theorem unitToRestrictUnit_val_app {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} {R R' : Sheaf J RingCat.{w}} (α : R ⟶ R') (V : Cᵒᵖ)
    (r : R.obj.obj V) :
    ((unitToRestrictUnit α).val.app V) r = ((α.hom.app V) r : (restrictUnit α).val.obj V) := by
  let F := restrictUnit α
  let s : F.sections := _root_.PresheafOfModules.sectionsMk (fun V ↦ (1 : R'.obj.obj V))
    (fun _ _ a ↦ (R'.obj.map a).hom.map_one)
  let e := unitToRestrictUnit α
  let : Module (R.obj.obj V) (F.val.obj V) := (F.val.obj V).isModule
  have h1 : (e.val.app V) (1 : R.obj.obj V) = s.eval V :=
    (_root_.SheafOfModules.unitHomEquiv_apply_coe F e V).symm.trans
      (congrArg (fun t : F.sections ↦ t.val V) (by simp [e, unitToRestrictUnit, s, F]))
  have hlin : (e.val.app V) r = r • s.eval V := by
    calc
      (e.val.app V) r = (e.val.app V) (r • (1 : R.obj.obj V)) := by simp
      _ = r • (e.val.app V) (1 : R.obj.obj V) :=
        (e.val.app V).hom.map_smul r (1 : R.obj.obj V)
      _ = r • s.eval V := by rw [h1]
  exact hlin.trans (mul_one (α.hom.app V r))

private theorem isIso_unitToRestrictUnit_of_isIso {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} {R R' : Sheaf J RingCat.{w}} (α : R ⟶ R') [IsIso α] :
    IsIso (unitToRestrictUnit α) := by
  let e := unitToRestrictUnit α
  have hpre : IsIso ((_root_.PresheafOfModules.toPresheaf R.obj).map
      ((_root_.SheafOfModules.forget R).map e)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro V
    have heq : (forget₂ RingCat AddCommGrpCat).map (α.hom.app V) =
        ((_root_.PresheafOfModules.toPresheaf R.obj).map
          ((_root_.SheafOfModules.forget R).map e)).app V := by
      ext r
      exact (unitToRestrictUnit_val_app α V r).symm
    rw [← heq]
    exact Functor.map_isIso (forget₂ RingCat AddCommGrpCat) (α.hom.app V)
  have : IsIso ((_root_.SheafOfModules.forget R).map e) :=
    isIso_of_reflects_iso ((_root_.SheafOfModules.forget R).map e)
      (_root_.PresheafOfModules.toPresheaf R.obj)
  have : (_root_.SheafOfModules.forget R).ReflectsIsomorphisms :=
    (_root_.SheafOfModules.fullyFaithfulForget R).reflectsIsomorphisms
  exact isIso_of_reflects_iso e (_root_.SheafOfModules.forget R)

/-- Sheafification after a functor isomorphic to the identity is the identity on sheaves of
modules. -/
private noncomputable def forgetCompSheafificationIso {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C} [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J AddCommGrpCat.{w}] {R : Sheaf J RingCat.{w}}
    {T : _root_.PresheafOfModules.{w} R.obj ⥤ _root_.PresheafOfModules.{w} R.obj} (hT : T ≅ 𝟭 _) :
    _root_.SheafOfModules.forget R ⋙ T ⋙ _root_.PresheafOfModules.sheafification (𝟙 R.obj) ≅
      𝟭 _ :=
  let adj := _root_.PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  have : IsIso adj.counit := NatIso.isIso_of_isIso_app _
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
    (hT ≪≫ (_root_.PresheafOfModules.restrictScalarsId R.obj).symm) _) ≪≫ asIso adj.counit

/-- Tensoring with an object isomorphic to the unit is the identity functor. -/
private def tensorRightIsoId {D : Type*} [Category* D] [MonoidalCategory D] {X : D}
    (e : MonoidalCategoryStruct.tensorUnit D ≅ X) : MonoidalCategory.tensorRight X ≅ 𝟭 D :=
  let i : MonoidalCategory.tensorRight X ≅ MonoidalCategory.tensorUnitRight D :=
    NatIso.ofComponents (fun M ↦ (MonoidalCategory.tensorLeft M).mapIso e.symm)
      fun a ↦ (MonoidalCategory.whisker_exchange a e.inv).symm
  i ≪≫ MonoidalCategory.rightUnitorNatIso D

/-- An isomorphism of sheaves of commutative rings is flat: its target is flat as a module over its
source ([Stacks, Tag 03ER]). -/
theorem isFlatMap_of_isIso {C : Type u} [Category.{v, u} C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    {O O' : Sheaf J CommRingCat.{w}} (g : O ⟶ O') [IsIso g] :
    IsFlatMap.{v, u, w} g := by
  let R := DCAG.SheafOfModules.Tensor.ringSheaf O
  let R' := DCAG.SheafOfModules.Tensor.ringSheaf O'
  let α : R ⟶ R' := (sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})).map g
  have : IsIso α := Functor.map_isIso (sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})) g
  have : IsIso (unitToRestrictUnit α) := isIso_unitToRestrictUnit_of_isIso α
  let _ : MonoidalCategory (_root_.PresheafOfModules R.obj) :=
    inferInstanceAs (MonoidalCategory (_root_.PresheafOfModules (ringPresheaf O.obj)))
  let e : _root_.PresheafOfModules.unit R.obj ≅ (restrictUnit α).val :=
    (_root_.SheafOfModules.forget R).mapIso (asIso (unitToRestrictUnit α))
  have hid : _root_.SheafOfModules.forget R ⋙ MonoidalCategory.tensorRight (restrictUnit α).val ⋙
      DCAG.SheafOfModules.Tensor.sheafification O ≅ 𝟭 _ :=
    (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (DCAG.SheafOfModules.Tensor.sheafificationIso O))).symm ≪≫
      forgetCompSheafificationIso (tensorRightIsoId e)
  exact (exactFunctor_iff _).mpr ⟨preservesFiniteLimits_of_natIso hid.symm,
    preservesFiniteColimits_of_natIso hid.symm⟩

end AlgebraicGeometry.SheafOfModules

end
