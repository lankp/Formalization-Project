/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/RingedLocalization/FlatPullbackExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Types.Coequalizers
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Subterminal
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Topology.Sheaves.Sheaf
public import Preliminaries.ModulesOnSites.Colimits
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.SitesAndSheaves.Density
public import Preliminaries.SitesAndSheaves.RingedLocalization.RingedToposHomModules
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.UniverseLiftColimits
public import Preliminaries.Tags.StacksAttribute

/-!
# Pullback along a flat morphism of ringed topoi is exact

## References

* [Stacks Project, Tag 04JC](https://stacks.math.columbia.edu/tag/04JC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules
open AlgebraicGeometry.SheafOfModules (sheafULift IsFlatMapULift)

universe v u v' u' w z

namespace DCAG.Sheaves.RingedToposModules

attribute [local implicit_reducible]
  AlgebraicGeometry.SheafOfModules.sheafULift
  AlgebraicGeometry.SheafOfModules.commRingCatULift
  CategoryTheory.sheafCompose
  DCAG.PresheafOfModules.ChangeOfRings.changeOfRings
  DCAG.PresheafOfModules.ChangeOfRings.changeOfRingsObj
  DCAG.PresheafOfModules.ChangeOfRings.cofObj

/-- The composition of two functors that preserve finite limits preserves them. -/
lemma preservesFiniteLimits_comp_of {C D E : Type*}
    [Category* C] [Category* D] [Category* E] (F : C ⥤ D) (G : D ⥤ E)
    (hF : PreservesFiniteLimits F) (hG : PreservesFiniteLimits G) :
    PreservesFiniteLimits (F ⋙ G) :=
  have := hF
  have := hG
  comp_preservesFiniteLimits F G

/-- Composition with a left exact functor is left exact on sheaves. -/
private lemma sheafCompose_preservesFiniteLimits
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    [HasFiniteLimits A] [J.HasSheafCompose F] [PreservesFiniteLimits F]
    [PreservesFiniteLimits (sheafToPresheaf J A)] :
    PreservesFiniteLimits (sheafCompose J F) := by
  have : PreservesFiniteLimits ((Functor.whiskeringRight Cᵒᵖ A B).obj F) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  have : PreservesFiniteLimits (sheafCompose J F ⋙ sheafToPresheaf J B) := by
    change PreservesFiniteLimits (sheafToPresheaf J A ⋙ (Functor.whiskeringRight _ _ _).obj F)
    exact comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_reflects_of_preserves _ (sheafToPresheaf J B)

section ULift

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The lift of sheaves of modules to a larger universe. -/
private noncomputable def moduleULift (O : Sheaf J CommRingCat.{w}) :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O) ⥤
      SheafOfModules.{max w u v}
        (DCAG.SheafOfModules.Tensor.ringSheaf ((sheafULift.{w, u, v} J).obj O)) where
  obj M := {
    val := {
      obj U := ModuleCat.of
        (ULift.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj U))
        (ULift.{max u v} (M.val.obj U))
      map {U V} f := ModuleCat.ofHom
        (R := ULift.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj U))
        (Y := (ModuleCat.restrictScalars
          (ULift.ringEquiv.symm.toRingHom.comp
            (((DCAG.SheafOfModules.Tensor.ringSheaf O).obj.map f).hom.comp
              ULift.ringEquiv.toRingHom))).obj
            (ModuleCat.of
              (ULift.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj V))
              (ULift.{max u v} (M.val.obj V)))) {
          toFun x := ULift.up (M.val.map f x.down)
          map_add' x y := congrArg ULift.up (map_add (M.val.map f).hom x.down y.down)
          map_smul' a x := congrArg ULift.up (M.val.map_smul f a.down x.down) }
      map_id U := by ext x; apply congrArg ULift.up; rw [M.val.map_id]; rfl
      map_comp f g := by ext x; exact congrArg ULift.up (M.val.map_comp_apply f g x.down) }
    isSheaf := Presheaf.isSheaf_comp_of_isSheaf J M.val.presheaf
      AddCommGrpCat.uliftFunctor M.isSheaf }
  map {M N} φ := ⟨{
    app U := ModuleCat.ofHom
      (R := ULift.{max u v} ((DCAG.SheafOfModules.Tensor.ringSheaf O).obj.obj U)) {
      toFun x := ULift.up (φ.val.app U x.down)
      map_add' x y := congrArg ULift.up (map_add (φ.val.app U).hom x.down y.down)
      map_smul' a x := congrArg ULift.up (map_smul (φ.val.app U).hom a.down x.down) }
    naturality {U V} f := ModuleCat.hom_ext <| DFunLike.ext _ _ fun x ↦
      congrArg ULift.up (PresheafOfModules.naturality_apply φ.val f x.down) }⟩

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The lift to a larger universe preserves finite limits. -/
private lemma moduleULift_preservesFiniteLimits (O : Sheaf J CommRingCat.{w}) :
    PreservesFiniteLimits (moduleULift O) := by
  let V := SheafOfModules.toSheaf.{max w u v}
    (DCAG.SheafOfModules.Tensor.ringSheaf ((sheafULift.{w, u, v} J).obj O))
  have : PreservesFiniteLimits (sheafCompose J AddCommGrpCat.uliftFunctor.{max u v, w}) :=
    sheafCompose_preservesFiniteLimits _ _
  have : PreservesFiniteLimits (moduleULift O ⋙ V) := by
    change PreservesFiniteLimits
      (SheafOfModules.toSheaf.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O) ⋙
        sheafCompose J AddCommGrpCat.uliftFunctor.{max u v, w})
    exact comp_preservesFiniteLimits _ _
  have : V.ReflectsIsomorphisms := by dsimp [V]; infer_instance
  have : PreservesFiniteLimits V := by dsimp [V]; infer_instance
  have : ReflectsFiniteLimits V := reflectsFiniteLimits_of_reflectsIsomorphisms V
  exact preservesFiniteLimits_of_reflects_of_preserves _ V

end ULift

section TensorComparison

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {O₁ O₂ : Sheaf J CommRingCat.{w}} (θ : O₁ ⟶ O₂)

/-- The lift of `O₂` as a module over that of `O₁`. -/
private noncomputable abbrev liftedRingModule :=
  (SheafOfModules.restrictScalars
    ((sheafCompose J (forget₂ CommRingCat.{max w u v} RingCat.{max w u v})).map
      ((sheafULift.{w, u, v} J).map θ))).obj
        (SheafOfModules.unit
          (DCAG.SheafOfModules.Tensor.ringSheaf ((sheafULift.{w, u, v} J).obj O₂)))

/-- The lift of `U ↦ O₂(U) ⊗ M(U)`. -/
private noncomputable abbrev tensorPresheafLeft :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₁) ⥤
      Cᵒᵖ ⥤ AddCommGrpCat.{max w u v} :=
  SheafOfModules.forget _ ⋙ DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ.hom ⋙
    PresheafOfModules.toPresheaf _ ⋙
      (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max u v, w}

/-- The tensor product of the lifts of `O₂` and `M`. -/
private noncomputable abbrev tensorPresheafRight :
    SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₁) ⥤
      Cᵒᵖ ⥤ AddCommGrpCat.{max w u v} :=
  moduleULift O₁ ⋙ SheafOfModules.forget _ ⋙
    (PresheafOfModules.tensorBifunctor ((sheafULift.{w, u, v} J).obj O₁).obj).flip.obj
        (liftedRingModule θ).val ⋙
      PresheafOfModules.toPresheaf _

/-- The lift of the tensor product is the tensor product of the lifts, over an object. -/
private noncomputable def tensorULiftIso
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₁)) (U : Cᵒᵖ) :
    ((tensorPresheafLeft θ).obj M).obj U ≅ ((tensorPresheafRight θ).obj M).obj U := by
  letI : Algebra (O₁.obj.obj U) (O₂.obj.obj U) := (θ.hom.app U).hom.toAlgebra
  exact AddEquiv.toAddCommGrpIso
    ((TensorProduct.AlgebraTensorModule.uliftEquiv (O₁.obj.obj U) (O₁.obj.obj U)
      (O₂.obj.obj U) (M.val.obj U)).toAddEquiv.trans
      (TensorProduct.comm (ULift.{max u v} (O₁.obj.obj U))
        (ULift.{max u v} (O₂.obj.obj U)) (ULift.{max u v} (M.val.obj U))).toAddEquiv)

/-- The lift of the tensor product is the tensor product of the lifts. -/
private noncomputable def tensorPresheafIso :
    tensorPresheafLeft θ ≅ tensorPresheafRight θ := by
  refine NatIso.ofComponents (fun M ↦ NatIso.ofComponents (tensorULiftIso θ M) ?_) ?_
  · rename_i M
    intro U V f
    ext x
    obtain ⟨x⟩ := x
    let : Algebra (O₁.obj.obj U) (O₂.obj.obj U) := (θ.hom.app U).hom.toAlgebra
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact ((map_add _ (ULift.up x) (ULift.up y)).trans (congrArg₂ (· + ·) hx hy)).trans
        (map_add _ _ _).symm
    | tmul a m =>
      change (tensorULiftIso θ M V).hom
        (ULift.up ((DCAG.PresheafOfModules.ChangeOfRings.cofMap θ.hom M.val f)
          (a ⊗ₜ[O₁.obj.obj U] m))) = _
      exact congrArg (fun z ↦ (ConcreteCategory.hom (tensorULiftIso θ M V).hom) (ULift.up z))
        (DCAG.PresheafOfModules.ChangeOfRings.cofMap_tmul θ.hom M.val f a m)
  · intro M N φ
    ext U x
    obtain ⟨x⟩ := x
    let : Algebra (O₁.obj.obj U) (O₂.obj.obj U) := (θ.hom.app U).hom.toAlgebra
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact ((map_add _ (ULift.up x) (ULift.up y)).trans (congrArg₂ (· + ·) hx hy)).trans
        (map_add _ _ _).symm
    | tmul a m =>
      change (tensorULiftIso θ N U).hom
        (ULift.up ((DCAG.PresheafOfModules.ChangeOfRings.cofHomApp θ.hom φ.val U)
          (a ⊗ₜ[O₁.obj.obj U] m))) = _
      exact congrArg (fun z ↦ (ConcreteCategory.hom (tensorULiftIso θ N U).hom) (ULift.up z))
        (DCAG.PresheafOfModules.ChangeOfRings.cofHomApp_tmul θ.hom φ.val U a m)

end TensorComparison

section SealedSheafification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}] [HasWeakSheafify J AddCommGrpCat.{z}]

/-- The sheaf of groups of the sheafification of a presheaf of modules is that of its presheaf of
groups. -/
private noncomputable def sheafificationCompToSheaf :
    DCAG.SheafOfModules.Tensor.sheafification R ⋙
        SheafOfModules.toSheaf.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R) ≅
      PresheafOfModules.toPresheaf.{z} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj ⋙
        presheafToSheaf J AddCommGrpCat.{z} :=
  Functor.isoWhiskerRight (eqToIso (DCAG.SheafOfModules.Tensor.sheafification_def R)) _ ≪≫
    PresheafOfModules.sheafificationCompToSheaf (𝟙 _)

end SealedSheafification

section ChangeOfRings

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The extension of scalars along `θ`, as a tensor product in a larger universe. -/
private noncomputable def extendScalarsULiftIso
    [HasSheafify J AddCommGrpCat.{max w u v}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{max w u v}]
    [J.PreservesSheafification AddCommGrpCat.uliftFunctor.{max u v, w}]
    {O₁ O₂ : Sheaf J CommRingCat.{w}} (θ : O₁ ⟶ O₂) :
    extendScalars.{w, v, u} J θ.hom (DCAG.SheafOfModules.Tensor.ringSheaf O₁).property
      (DCAG.SheafOfModules.Tensor.ringSheaf O₂).property ⋙
      SheafOfModules.toSheaf.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₂) ⋙
      sheafCompose J AddCommGrpCat.uliftFunctor.{max u v, w} ≅
    moduleULift O₁ ⋙ (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, max w u v, max w u v, max w u v}
      ((sheafULift.{w, u, v} J).obj O₁)).flip.obj (liftedRingModule θ) ⋙
      SheafOfModules.toSheaf.{max w u v}
        (DCAG.SheafOfModules.Tensor.ringSheaf ((sheafULift.{w, u, v} J).obj O₁)) :=
  let O₁' := (sheafULift.{w, u, v} J).obj O₁
  let T := (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, max w u v, max w u v, max w u v}
    O₁').flip.obj (liftedRingModule θ)
  let L := SheafOfModules.forget.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₁) ⋙
    DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ.hom
  let U₂ := SheafOfModules.toSheaf.{max w u v} (DCAG.SheafOfModules.Tensor.ringSheaf O₁')
  let P₁ := PresheafOfModules.toPresheaf (DCAG.SheafOfModules.Tensor.ringSheaf O₂).obj
  let Ul := sheafCompose J AddCommGrpCat.uliftFunctor.{max u v, w}
  let V := SheafOfModules.toSheaf.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₂) ⋙ Ul
  calc
    extendScalars.{w, v, u} J θ.hom (DCAG.SheafOfModules.Tensor.ringSheaf O₁).property
          (DCAG.SheafOfModules.Tensor.ringSheaf O₂).property ⋙ V ≅
        (L ⋙ P₁) ⋙ (presheafToSheaf J AddCommGrpCat.{w} ⋙ Ul) := Iso.refl _
    _ ≅ (L ⋙ P₁) ⋙ ((Functor.whiskeringRight Cᵒᵖ AddCommGrpCat.{w}
            AddCommGrpCat.{max w u v}).obj AddCommGrpCat.uliftFunctor.{max u v, w} ⋙
          presheafToSheaf J AddCommGrpCat.{max w u v}) :=
      Functor.isoWhiskerLeft (L ⋙ P₁)
        (sheafComposeNatIso J AddCommGrpCat.uliftFunctor.{max u v, w}
          (sheafificationAdjunction J AddCommGrpCat.{w})
          (sheafificationAdjunction J AddCommGrpCat.{max w u v})).symm
    _ ≅ tensorPresheafLeft θ ⋙ presheafToSheaf J AddCommGrpCat.{max w u v} := Iso.refl _
    _ ≅ tensorPresheafRight θ ⋙ presheafToSheaf J AddCommGrpCat.{max w u v} :=
      Functor.isoWhiskerRight (tensorPresheafIso θ) _
    _ ≅ (moduleULift O₁ ⋙ SheafOfModules.forget _ ⋙
            (PresheafOfModules.tensorBifunctor O₁'.obj).flip.obj (liftedRingModule θ).val) ⋙
          DCAG.SheafOfModules.Tensor.sheafification O₁' ⋙ SheafOfModules.toSheaf _ :=
      Functor.isoWhiskerLeft (moduleULift O₁ ⋙ SheafOfModules.forget _ ⋙
          (PresheafOfModules.tensorBifunctor O₁'.obj).flip.obj (liftedRingModule θ).val)
        (sheafificationCompToSheaf O₁').symm
    _ ≅ moduleULift O₁ ⋙ T ⋙ U₂ := Iso.refl _

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Extension of scalars along a flat morphism of sheaves of rings is left exact. -/
@[sga "4 IV 13.7" "special case", sga "4 V 1.7.2" "(i) ⇒ (ii)"]
lemma extendScalars_preservesFiniteLimits
    {O₁ O₂ : Sheaf J CommRingCat.{w}} (θ : O₁ ⟶ O₂)
    (hθ : IsFlatMapULift.{w, u, v} θ) :
    PreservesFiniteLimits (extendScalars.{w, v, u} J θ.hom
      (DCAG.SheafOfModules.Tensor.ringSheaf O₁).property
      (DCAG.SheafOfModules.Tensor.ringSheaf O₂).property) := by
  let : HasSheafify J AddCommGrpCat.{max w u v} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{max w u v, v, u} J
  let : J.WEqualsLocallyBijective AddCommGrpCat.{max w u v} :=
    AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max w u v, u, v} J
  let : J.PreservesSheafification AddCommGrpCat.uliftFunctor.{max u v, w} :=
    inferInstance
  let O₁' := (sheafULift.{w, u, v} J).obj O₁
  let T := (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, max w u v, max w u v, max w u v}
    O₁').flip.obj (liftedRingModule θ)
  have : PreservesFiniteLimits T := hθ.1
  let V := SheafOfModules.toSheaf.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O₂) ⋙
    sheafCompose J AddCommGrpCat.uliftFunctor.{max u v, w}
  have : PreservesFiniteLimits (sheafCompose J AddCommGrpCat.uliftFunctor.{max u v, w}) :=
    sheafCompose_preservesFiniteLimits _ _
  have : PreservesFiniteLimits V := comp_preservesFiniteLimits _ _
  have : V.ReflectsIsomorphisms := by dsimp [V]; infer_instance
  have hV : ReflectsFiniteLimits V := reflectsFiniteLimits_of_reflectsIsomorphisms V
  have : PreservesFiniteLimits (moduleULift O₁) := moduleULift_preservesFiniteLimits O₁
  let U₂ := SheafOfModules.toSheaf.{max w u v} (DCAG.SheafOfModules.Tensor.ringSheaf O₁')
  have : PreservesFiniteLimits (T ⋙ U₂) := comp_preservesFiniteLimits _ _
  have hR : PreservesFiniteLimits (moduleULift O₁ ⋙ T ⋙ U₂) := comp_preservesFiniteLimits _ _
  have hE : PreservesFiniteLimits (extendScalars.{w, v, u} J θ.hom
      (DCAG.SheafOfModules.Tensor.ringSheaf O₁).property
      (DCAG.SheafOfModules.Tensor.ringSheaf O₂).property ⋙ V) :=
    @preservesFiniteLimits_of_natIso _ _ _ _ _ _ (extendScalarsULiftIso J θ).symm hR
  exact @preservesFiniteLimits_of_reflects_of_preserves _ _ _ _ _ _ _ V hE hV

end ChangeOfRings

section FlatPullback

open AlgebraicGeometry

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]

variable [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The pullback of modules along a flat morphism of ringed topoi is exact. -/
@[stacks 04JC "flat_pullback_exact"]
theorem pullbackModules_exact_of_isFlatMap (f : AlgebraicGeometry.RingedToposHom X Y)
    (hf : AlgebraicGeometry.SheafOfModules.IsFlatMapULift.{w, u, v} f.fSharpInverseImage) :
    exactFunctor (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
      (f.toRingedToposModulesHom.pullbackModules) := by
  let := (pullbackAdjPushforwardModules f.toRingedToposModulesHom).isLeftAdjoint
  rw [exactFunctor_iff]
  exact ⟨preservesFiniteLimits_comp_of _ _ (inverseImageModules_preservesFiniteLimits _ _)
    (extendScalars_preservesFiniteLimits X.J f.fSharpInverseImage hf), inferInstance⟩

end FlatPullback

end DCAG.Sheaves.RingedToposModules
