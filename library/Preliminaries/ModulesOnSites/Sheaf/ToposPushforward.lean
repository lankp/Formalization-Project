/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullback.InverseImage

/-!
# Direct images of sheaves of modules

Let `f` be a morphism of topoi and `O` a sheaf of rings on its source.

## Main definitions

* `DCAG.Sheaves.ToposPushforward.pushforwardRingSheaf`: the sheaf of rings `f_*O`.
* `DCAG.Sheaves.ToposPushforward.pushforwardModuleFunctor`: the direct image from sheaves of
  `O`-modules to sheaves of `f_*O`-modules.
* `DCAG.Sheaves.ToposPushforward.pushforwardModulesAlong`: its composition with restriction of
  scalars along `O' ⟶ f_*O`.
* `DCAG.forgetCommRingSheaf`: the functor from sheaves of commutative rings to sheaves of rings.

## References

* [Stacks Project, Tag 03D1](https://stacks.math.columbia.edu/tag/03D1), the direct image of a sheaf
  of modules along a morphism of topoi, whose scalar action is obtained from preservation of binary
  products.
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2), the inverse image, whose
  engine is reused here.
* [Stacks Project, Tag 00YV](https://stacks.math.columbia.edu/tag/00YV), that a morphism of topoi
  transports algebraic structure. Not used: see the module introduction.

Tags covered: 03D1.
-/

@[expose] public section

universe v u v' u' w w'

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Compatibility of an internal action with multiplication, written with the whiskerings of
the cartesian monoidal structure rather than with the notation of a general monoidal action. -/
lemma ModObj.mul_smul' (R M : C) [MonObj R] [ModObj R M] :
    μ ▷ M ≫ γ[R, M] = (α_ R R M).hom ≫ R ◁ γ[R, M] ≫ γ[R, M] :=
  ModObj.mul_smul (M := R) (X := M)

variable [BraidedCategory C]

namespace Functor

variable {D : Type u'} [Category.{v'} D] [CartesianMonoidalCategory D] [BraidedCategory D]
  (F : C ⥤ D) [F.Braided]

open scoped Obj RingObj
/-- The image of an internal action under a finite-product-preserving functor. -/
noncomputable abbrev modObjObj (R M : C) [MonObj R] [ModObj R M] :
    ModObj (F.obj R) (F.obj M) where
  smul := LaxMonoidal.μ F R M ≫ F.map γ[R, M]
  one_smul := by
    change (η : _ ⟶ F.obj R) ▷ F.obj M ≫ LaxMonoidal.μ F R M ≫ F.map γ[R, M] = (λ_ _).hom
    simp [← F.map_comp]
  mul_smul := by
    change μ ▷ F.obj M ≫ LaxMonoidal.μ F R M ≫ F.map γ[R, M] =
      (α_ _ _ _).hom ≫ F.obj R ◁ (LaxMonoidal.μ F R M ≫ F.map γ[R, M]) ≫
        LaxMonoidal.μ F R M ≫ F.map γ[R, M]
    rw [Functor.obj.μ_def]
    simp_rw [comp_whiskerRight, Category.assoc, LaxMonoidal.μ_natural_left_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, LaxMonoidal.μ_natural_right_assoc]
    slice_lhs 3 4 => rw [← F.map_comp, ModObj.mul_smul']
    simp

/-- The image of a ring object under a finite-product-preserving functor. -/
noncomputable abbrev ringObjObj (R : C) [RingObj R] : RingObj (F.obj R) where
  __ := F.addGrpObjObj
  __ := F.monObjObj R
  toIsCommAddMonObj := {
    add_comm := by
      dsimp
      rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
        IsCommAddMonObj.add_comm] }
  mul_add := by
    rw [mul_add_iff]
    intro X a b c
    let k := lift a (lift b c ≫ Functor.LaxMonoidal.μ F R R) ≫
      Functor.LaxMonoidal.μ F R (R ⊗ R)
    have h := congrArg (fun t => k ≫ F.map t)
      (_root_.mul_add (fst R (R ⊗ R)) (snd R (R ⊗ R) ≫ fst R R)
        (snd R (R ⊗ R) ≫ snd R R))
    simpa [Functor.map_mul, Functor.map_add', MonObj.comp_mul, AddMonObj.comp_add,
      k, Functor.map_comp] using h
  add_mul := by
    rw [add_mul_iff]
    intro X a b c
    let k := lift a (lift b c ≫ Functor.LaxMonoidal.μ F R R) ≫
      Functor.LaxMonoidal.μ F R (R ⊗ R)
    have h := congrArg (fun t => k ≫ F.map t)
      (_root_.add_mul (fst R (R ⊗ R)) (snd R (R ⊗ R) ≫ fst R R)
        (snd R (R ⊗ R) ≫ snd R R))
    simpa [Functor.map_mul, Functor.map_add', MonObj.comp_mul, AddMonObj.comp_add,
      k, Functor.map_comp] using h

scoped[CategoryTheory.Obj] attribute [instance] CategoryTheory.Functor.modObjObj
  CategoryTheory.Functor.ringObjObj

end Functor

end CategoryTheory

namespace DCAG

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AddMonObj CommRingObj RingObj
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget CommRingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- Forgetting commutativity in a sheaf of commutative rings. -/
noncomputable abbrev forgetCommRingSheaf
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] :
    Sheaf J CommRingCat.{w} ⥤ Sheaf J RingCat.{w} :=
  sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w})

/-- The underlying sheaf of sets of a sheaf of commutative rings. -/
noncomputable abbrev underlyingRingSheaf (O : Sheaf J CommRingCat.{w}) : Sheaf J (Type w) :=
  (sheafCompose J (forget CommRingCat.{w})).obj O

/-- The underlying sheaf of sets of a sheaf of modules. -/
noncomputable abbrev underlyingModuleSheaf {O : Sheaf J RingCat.{w'}}
    (G : SheafOfModules.{w} O) : Sheaf J (Type w) :=
  (sheafCompose J (forget AddCommGrpCat.{w})).obj ((SheafOfModules.toSheaf O).obj G)

/-! ### The cartesian structure on sheaves of sets -/

/-- Finite products `⨯` make the category of sheaves of sets cartesian monoidal. -/
@[instance_reducible]
noncomputable def sheafCartesian : CartesianMonoidalCategory (Sheaf J (Type w)) :=
  .ofHasFiniteProducts

/-- The monoidal structure underlying `sheafCartesian`. -/
@[instance_reducible]
noncomputable def sheafMonoidal : MonoidalCategory (Sheaf J (Type w)) :=
  (sheafCartesian J).toMonoidalCategory

/-- The tensor data underlying `sheafCartesian`. -/
@[instance_reducible]
noncomputable def sheafMonoidalStruct : MonoidalCategoryStruct (Sheaf J (Type w)) :=
  (sheafMonoidal J).toMonoidalCategoryStruct

/-- Products of sheaves of sets for `sheafCartesian` are symmetric. -/
@[instance_reducible]
noncomputable def sheafBraided : @BraidedCategory (Sheaf J (Type w)) _ (sheafMonoidal J) :=
  @BraidedCategory.ofCartesianMonoidalCategory _ _ (sheafCartesian J)

scoped[DCAG.SheafLimitsProd] attribute [instance high] DCAG.sheafCartesian
  DCAG.sheafMonoidal DCAG.sheafMonoidalStruct DCAG.sheafBraided

open scoped DCAG.SheafLimitsProd

/-- The inclusion of sheaves into presheaves preserves the chosen finite products of
`sheafCartesian`. -/
@[instance_reducible]
noncomputable def inclusionBraided : (sheafToPresheaf J (Type w)).Braided :=
  Functor.Braided.ofChosenFiniteProducts _

scoped[DCAG.SheafLimitsProd] attribute [instance high] DCAG.inclusionBraided

end DCAG

/-! ## Left exactness and finite products for a morphism of topoi -/

namespace MorphismOfTopoi

universe tt ww ww' vv uu vv' uu'

open CategoryTheory Limits

variable {E : Type uu} [Category.{vv} E] {F : Type uu'} [Category.{vv'} F]
  (f : MorphismOfTopoi E F)

/-- The inverse image of a morphism of topoi is left exact. -/
noncomputable instance preservesFiniteLimitsInverseImage :
    PreservesFiniteLimits f.inverseImage :=
  f.preservesFiniteLimits

/-- The direct image of a morphism of topoi preserves finite products, because it is a right
adjoint. -/
@[sga "4 IV 3.1.2" "partial"]
noncomputable instance preservesFiniteProductsPushforward :
    PreservesFiniteProducts f.pushforward :=
  haveI := f.adj.rightAdjoint_preservesLimits
  inferInstance

end MorphismOfTopoi

/-! ## The direct image of a sheaf of rings and of a sheaf of modules -/

namespace DCAG.Sheaves.ToposPushforward

open CategoryTheory Limits Functor Opposite DCAG.Sheaves.ToposPullback
open scoped DCAG.SheafLimitsProd

universe tt ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))
  (O : Sheaf J RingCat.{ww})

/-- The direct image of a sheaf of rings along a morphism of topoi. -/
noncomputable def pushforwardRingSheaf : Sheaf K RingCat.{ww'} :=
  pullbackRingSheaf K f.pushforward O

/-- The direct image along a morphism of topoi, from sheaves of `O`-modules to sheaves of
`f_*O`-modules. -/
noncomputable def pushforwardModuleFunctor :
    SheafOfModules.{ww} O ⥤ SheafOfModules.{ww'} (pushforwardRingSheaf f O) :=
  pullbackModuleFunctor K f.pushforward O

end DCAG.Sheaves.ToposPushforward

/-! ## The product comparison for a direct image -/

namespace DCAG.Sheaves.ToposPushforward

open CategoryTheory Limits Functor Opposite DCAG.Sheaves.ToposPullback
open scoped DCAG.SheafLimitsProd

universe tt ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))

/-- The canonical comparison identifying the direct image of a binary product with the product of
the direct images. -/
noncomputable def pushforwardProdIso (A B : Sheaf J (Type ww)) :
    f.pushforward.obj (A ⨯ B) ≅ f.pushforward.obj A ⨯ f.pushforward.obj B :=
  PreservesLimitPair.iso f.pushforward A B

/-- The morphism `pushforwardProdIso.hom` is the comparison of products. -/
lemma pushforwardProdIso_hom (A B : Sheaf J (Type ww)) :
    (pushforwardProdIso f A B).hom = Limits.prodComparison f.pushforward A B :=
  PreservesLimitPair.iso_hom _ _ _

/-- The first projection of `pushforwardProdIso`. -/
@[simp]
lemma pushforwardProdIso_hom_fst (A B : Sheaf J (Type ww)) :
    (pushforwardProdIso f A B).hom ≫ Limits.prod.fst =
      f.pushforward.map Limits.prod.fst := by
  rw [pushforwardProdIso_hom, Limits.prodComparison_fst]

/-- The second projection of `pushforwardProdIso`. -/
@[simp]
lemma pushforwardProdIso_hom_snd (A B : Sheaf J (Type ww)) :
    (pushforwardProdIso f A B).hom ≫ Limits.prod.snd =
      f.pushforward.map Limits.prod.snd := by
  rw [pushforwardProdIso_hom, Limits.prodComparison_snd]

/-- If `Φ` of a map out of `A ⨯ B` is the product comparison followed by `m`, then transporting
it through `Ψ` at a pair of elements agrees with transporting `m` along `Ψ` at that pair. -/
private lemma map_prodObjMk_eq (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww))
    [PreservesFiniteProducts Φ] (Ψ : Sheaf J (Type ww) ⥤ Type tt) [PreservesFiniteProducts Ψ]
    {A B C : Sheaf K (Type ww')}
    {g : A ⨯ B ⟶ C} {m : Φ.obj A ⨯ Φ.obj B ⟶ Φ.obj C}
    (h : Φ.map g = Limits.prodComparison Φ A B ≫ m) (x : Ψ.obj (Φ.obj A))
    (y : Ψ.obj (Φ.obj B)) :
    (Φ ⋙ Ψ).map g (CategoryTheory.Functor.prodObjMk (P := Φ ⋙ Ψ) (A := A) (B := B) x y) =
      Ψ.map m (CategoryTheory.Functor.prodObjMk (P := Ψ) (A := Φ.obj A) (B := Φ.obj B) x y) := by
  rw [Functor.comp_map, h, Ψ.map_comp_apply,
    CategoryTheory.Functor.map_prodComparison_apply, CategoryTheory.Functor.map_fst_prodObjMk,
    CategoryTheory.Functor.map_snd_prodObjMk]

/-- The analogue of `map_prodObjMk_eq` for maps out of the terminal object. -/
private lemma map_default_eq (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww))
    [PreservesFiniteProducts Φ] (Ψ : Sheaf J (Type ww) ⥤ Type tt) [PreservesFiniteProducts Ψ]
    {A : Sheaf K (Type ww')} {g : ⊤_ (Sheaf K (Type ww')) ⟶ A}
    {m : ⊤_ (Sheaf J (Type ww)) ⟶ Φ.obj A}
    (h : Φ.map g = Limits.terminalComparison Φ ≫ m) :
    (Φ ⋙ Ψ).map g default = Ψ.map m default := by
  rw [Functor.comp_map, h, Ψ.map_comp_apply]
  exact congrArg _ (Subsingleton.elim _ _)

end DCAG.Sheaves.ToposPushforward

/-! ## Direct images of sheaves of modules along a morphism of topoi -/

namespace DCAG.Sheaves.ToposPushforward

open CategoryTheory Limits Functor Opposite DCAG.Sheaves.ToposPullback
open scoped DCAG.SheafLimitsProd

universe tt ww ww' vv uu vv' uu'

/-- The data asserting that direct image along a morphism of topoi carries modules over `O` to
modules over the direct-image ring. -/
structure PushforwardModuleData
    {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [J.HasSheafCompose (forget RingCat.{ww})]
    [K.HasSheafCompose (forget RingCat.{ww'})]
    [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
    [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
    (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))
    (O : Sheaf J RingCat.{ww}) where
  /-- The direct-image sheaf of rings. -/
  ring : Sheaf K RingCat.{ww'}
  /-- Direct image of modules, functorial in the module. -/
  moduleFunctor : SheafOfModules.{ww} O ⥤ SheafOfModules.{ww'} ring
  /-- The underlying sheaf of the direct-image ring is the direct image of the underlying sheaf
  of the original ring. -/
  ringIso : Sheaf.ringSheaf ring ≅ f.pushforward.obj (Sheaf.ringSheaf O)
  /-- The underlying sheaf of a pushed-forward module is naturally its direct-image sheaf. -/
  moduleIso : moduleFunctor ⋙ Sheaf.moduleSheafFunctor ring ≅
    Sheaf.moduleSheafFunctor O ⋙ f.pushforward
  /-- The scalar multiplication map on each direct-image module. -/
  action (G : SheafOfModules.{ww} O) :
    Sheaf.ringSheaf ring ⨯ Sheaf.moduleSheaf ring (moduleFunctor.obj G) ⟶
      Sheaf.moduleSheaf ring (moduleFunctor.obj G)
  /-- The preceding map is the scalar multiplication belonging to the pushed-forward module. -/
  action_apply (G : SheafOfModules.{ww} O) (X : Dᵒᵖ)
      (p : (Sheaf.ringSheaf ring ⨯ Sheaf.moduleSheaf ring (moduleFunctor.obj G)).obj.obj X) :
      (action G).hom.app X p =
        let r : ring.obj.obj X :=
          (Limits.prod.fst :
            Sheaf.ringSheaf ring ⨯ Sheaf.moduleSheaf ring (moduleFunctor.obj G) ⟶
              Sheaf.ringSheaf ring).hom.app X p
        let m : (moduleFunctor.obj G).val.obj X :=
          (Limits.prod.snd :
            Sheaf.ringSheaf ring ⨯ Sheaf.moduleSheaf ring (moduleFunctor.obj G) ⟶
              Sheaf.moduleSheaf ring (moduleFunctor.obj G)).hom.app X p
        r • m
  /-- Ring addition is the direct image of the original addition. -/
  ringAdd_map :
    f.pushforward.map (Sheaf.ringAddHom O) =
      Limits.prodComparison f.pushforward (Sheaf.ringSheaf O) (Sheaf.ringSheaf O) ≫
        Limits.prod.map ringIso.inv ringIso.inv ≫ Sheaf.ringAddHom ring ≫ ringIso.hom
  /-- Ring multiplication is the direct image of the original multiplication. -/
  ringMul_map :
    f.pushforward.map (Sheaf.ringMulHom O) =
      Limits.prodComparison f.pushforward (Sheaf.ringSheaf O) (Sheaf.ringSheaf O) ≫
        Limits.prod.map ringIso.inv ringIso.inv ≫ Sheaf.ringMulHom ring ≫ ringIso.hom
  /-- Ring negation is the direct image of the original negation. -/
  ringNeg_map :
    f.pushforward.map (Sheaf.ringNegHom O) =
      ringIso.inv ≫ Sheaf.ringNegHom ring ≫ ringIso.hom
  /-- Ring zero is the direct image of the original zero. -/
  ringZero_map :
    f.pushforward.map (Sheaf.ringZeroHom O) =
      Limits.terminalComparison f.pushforward ≫ Sheaf.ringZeroHom ring ≫ ringIso.hom
  /-- Ring one is the direct image of the original one. -/
  ringOne_map :
    f.pushforward.map (Sheaf.ringOneHom O) =
      Limits.terminalComparison f.pushforward ≫ Sheaf.ringOneHom ring ≫ ringIso.hom
  /-- Module addition is the direct image of the original addition. -/
  moduleAdd_map (G : SheafOfModules.{ww} O) :
    f.pushforward.map (Sheaf.moduleAddHom O G) =
      Limits.prodComparison f.pushforward (Sheaf.moduleSheaf O G) (Sheaf.moduleSheaf O G) ≫
        Limits.prod.map (moduleIso.app G).inv (moduleIso.app G).inv ≫
          Sheaf.moduleAddHom ring (moduleFunctor.obj G) ≫ (moduleIso.app G).hom
  /-- Module negation is the direct image of the original negation. -/
  moduleNeg_map (G : SheafOfModules.{ww} O) :
    f.pushforward.map (Sheaf.moduleNegHom O G) =
      (moduleIso.app G).inv ≫ Sheaf.moduleNegHom ring (moduleFunctor.obj G) ≫
        (moduleIso.app G).hom
  /-- Module zero is the direct image of the original zero. -/
  moduleZero_map (G : SheafOfModules.{ww} O) :
    f.pushforward.map (Sheaf.moduleZeroHom O G) =
      Limits.terminalComparison f.pushforward ≫
        Sheaf.moduleZeroHom ring (moduleFunctor.obj G) ≫ (moduleIso.app G).hom
  /-- The action is the direct image of the original scalar multiplication, read through the
  comparison of binary products. -/
  action_map (G : SheafOfModules.{ww} O) :
    f.pushforward.map (Sheaf.moduleSMulHom O G) =
      Limits.prodComparison f.pushforward (Sheaf.ringSheaf O) (Sheaf.moduleSheaf O G) ≫
        Limits.prod.map ringIso.inv (moduleIso.app G).inv ≫ action G ≫ (moduleIso.app G).hom

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]

/-- The direct image of a sheaf of `O`-modules with the maps that characterize its operations,
functorial in the module. -/
@[stacks 03D1]
noncomputable def pushforwardModule
    (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))
    (O : Sheaf J RingCat.{ww}) : PushforwardModuleData J K f O where
  ring := pushforwardRingSheaf f O
  moduleFunctor := pushforwardModuleFunctor f O
  ringIso := Iso.refl _
  moduleIso := Iso.refl _
  action := fun _ ↦ Sheaf.moduleSMulHom _ _
  action_apply := fun _ _ _ ↦ rfl
  ringAdd_map := ringAdd_map_aux K f.pushforward O
  ringMul_map := ringMul_map_aux K f.pushforward O
  ringNeg_map := ringNeg_map_aux K f.pushforward O
  ringZero_map := ringZero_map_aux K f.pushforward O
  ringOne_map := ringOne_map_aux K f.pushforward O
  moduleAdd_map := fun G ↦ moduleAdd_map_aux K f.pushforward O G
  moduleNeg_map := fun G ↦ moduleNeg_map_aux K f.pushforward O G
  moduleZero_map := fun G ↦ moduleZero_map_aux K f.pushforward O G
  action_map := fun G ↦ moduleSMul_map_aux K f.pushforward O G

end DCAG.Sheaves.ToposPushforward

/-! ## The action solved for, and scalar multiplication on sections -/

namespace DCAG.Sheaves.ToposPushforward

open CategoryTheory Limits Functor Opposite DCAG.Sheaves.ToposPullback
open scoped DCAG.SheafLimitsProd

universe tt ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))
  {O : Sheaf J RingCat.{ww}}

/-- The action of a `PushforwardModuleData`, solved for: it is the product comparison followed by
the direct image of the original scalar multiplication, conjugated by the two identifying
isomorphisms. -/
lemma PushforwardModuleData.action_eq (P : PushforwardModuleData J K f O)
    (G : SheafOfModules.{ww} O) :
    P.action G =
      Limits.prod.map P.ringIso.hom (P.moduleIso.app G).hom ≫
        (pushforwardProdIso f (Sheaf.ringSheaf O) (Sheaf.moduleSheaf O G)).inv ≫
          f.pushforward.map (Sheaf.moduleSMulHom O G) ≫ (P.moduleIso.app G).inv := by
  rw [P.action_map G, ← pushforwardProdIso_hom]
  simp only [← Category.assoc]
  simp

end DCAG.Sheaves.ToposPushforward

/-! ## Transport of the ring structure along a composite functor -/

namespace DCAG.Sheaves.ToposPushforward

open CategoryTheory Limits Functor Opposite DCAG.Sheaves.ToposPullback
open scoped DCAG.SheafLimitsProd

universe tt ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]
  (O : Sheaf K RingCat.{ww'})
  (Ψ : Sheaf J (Type ww) ⥤ Type tt) [PreservesFiniteProducts Ψ]

omit [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})] in
/-- The product comparison of `Φ`, read on a pair of elements through a second
finite-product-preserving functor `Ψ` to types. -/
lemma map_prodComparison_prodObjMk (A B : Sheaf K (Type ww'))
    (x : Ψ.obj (Φ.obj A)) (y : Ψ.obj (Φ.obj B)) :
    Ψ.map (Limits.prodComparison Φ A B)
        (CategoryTheory.Functor.prodObjMk (P := Φ ⋙ Ψ) (A := A) (B := B) x y) =
      CategoryTheory.Functor.prodObjMk (P := Ψ) (A := Φ.obj A) (B := Φ.obj B) x y := by
  rw [CategoryTheory.Functor.map_prodComparison_apply,
    CategoryTheory.Functor.map_fst_prodObjMk, CategoryTheory.Functor.map_snd_prodObjMk]

/-- Transporting the ring addition in two steps, first along `Φ` and then along `Ψ`, gives the
same operation as transporting it in one step along `Φ ⋙ Ψ`. -/
lemma ringAddObj_comp (x y : Ψ.obj (Φ.obj (Sheaf.ringSheaf O))) :
    Sheaf.ringAddObj (pullbackRingSheaf J Φ O) Ψ x y = Sheaf.ringAddObj O (Φ ⋙ Ψ) x y :=
  (map_prodObjMk_eq Φ Ψ (ringAdd_map_aux' J Φ O) x y).symm

/-- Transporting the ring multiplication in two steps agrees with transporting it in one. -/
lemma ringMulObj_comp (x y : Ψ.obj (Φ.obj (Sheaf.ringSheaf O))) :
    Sheaf.ringMulObj (pullbackRingSheaf J Φ O) Ψ x y = Sheaf.ringMulObj O (Φ ⋙ Ψ) x y :=
  (map_prodObjMk_eq Φ Ψ (ringMul_map_aux' J Φ O) x y).symm

omit [PreservesFiniteProducts Ψ] in
/-- The inverse image of the zero section is the product comparison for the terminal object
followed by the zero section of the inverse-image ring. -/
lemma ringZeroHom_comp :
    Φ.map (Sheaf.ringZeroHom O) =
      Limits.terminalComparison Φ ≫ Sheaf.ringZeroHom (pullbackRingSheaf J Φ O) :=
  (ringZero_map_aux J Φ O).trans
    (congrArg (fun m ↦ Limits.terminalComparison Φ ≫ m)
      (Category.comp_id (Sheaf.ringZeroHom (pullbackRingSheaf J Φ O))))

omit [PreservesFiniteProducts Ψ] in
/-- The inverse image of the unit section is the product comparison for the terminal object
followed by the unit section of the inverse-image ring. -/
lemma ringOneHom_comp :
    Φ.map (Sheaf.ringOneHom O) =
      Limits.terminalComparison Φ ≫ Sheaf.ringOneHom (pullbackRingSheaf J Φ O) :=
  (ringOne_map_aux J Φ O).trans
    (congrArg (fun m ↦ Limits.terminalComparison Φ ≫ m)
      (Category.comp_id (Sheaf.ringOneHom (pullbackRingSheaf J Φ O))))

/-- Transporting the zero in two steps agrees with transporting it in one. -/
lemma ringZeroObj_comp :
    Sheaf.ringZeroObj (pullbackRingSheaf J Φ O) Ψ = Sheaf.ringZeroObj O (Φ ⋙ Ψ) :=
  (map_default_eq Φ Ψ (ringZeroHom_comp J Φ O)).symm

/-- Transporting the unit in two steps agrees with transporting it in one. -/
lemma ringOneObj_comp :
    Sheaf.ringOneObj (pullbackRingSheaf J Φ O) Ψ = Sheaf.ringOneObj O (Φ ⋙ Ψ) :=
  (map_default_eq Φ Ψ (ringOneHom_comp J Φ O)).symm

end DCAG.Sheaves.ToposPushforward

/-! ## The unit of the adjunction as a map of sheaves of rings -/

namespace DCAG.Sheaves.ToposPushforward

open CategoryTheory Limits Functor Opposite DCAG.Sheaves.ToposPullback
open scoped DCAG.SheafLimitsProd

universe tt ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww')))
  (O : Sheaf K RingCat.{ww'})

/-- The inverse image of a sheaf of rings. -/
noncomputable abbrev inverseImageRingSheaf : Sheaf J RingCat.{ww} :=
  pullbackRingSheaf J f.inverseImage O

/-- The unit of the adjunction `f⁻¹ ⊣ f_*`, whiskered with the sections functor over a fixed object
of the target site. -/
noncomputable def unitSections (X : Dᵒᵖ) :
    Sheaf.sectionsFunctor K X ⟶
      (f.inverseImage ⋙ f.pushforward) ⋙ Sheaf.sectionsFunctor K X where
  app A := (Sheaf.sectionsFunctor K X).map (f.adj.unit.app A)
  naturality A B m := by
    dsimp
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg _ (f.adj.unit.naturality m)

/-- The unit `O ⟶ f_*f⁻¹O`, on sections over a fixed object, as a map of rings. -/
noncomputable def ringUnitApp (X : Dᵒᵖ) :
    O.obj.obj X ⟶ (pushforwardRingSheaf f (inverseImageRingSheaf f O)).obj.obj X :=
  letI := Sheaf.ringObjRing (inverseImageRingSheaf f O)
    (f.pushforward ⋙ Sheaf.sectionsFunctor K X)
  RingCat.ofHom
    { toFun := (Sheaf.sectionsFunctor K X).map (f.adj.unit.app (Sheaf.ringSheaf O))
      map_add' := fun x y ↦
        (congrArg ((Sheaf.sectionsFunctor K X).map (f.adj.unit.app (Sheaf.ringSheaf O)))
            (Sheaf.sectionsFunctor_map_ringAddHom O X x y).symm).trans
          ((Sheaf.ringAddObj_naturality O (unitSections f X) x y).trans
            (ringAddObj_comp J f.inverseImage O
              (f.pushforward ⋙ Sheaf.sectionsFunctor K X) _ _).symm)
      map_mul' := fun x y ↦
        (congrArg ((Sheaf.sectionsFunctor K X).map (f.adj.unit.app (Sheaf.ringSheaf O)))
            (Sheaf.sectionsFunctor_map_ringMulHom O X x y).symm).trans
          ((Sheaf.ringMulObj_naturality O (unitSections f X) x y).trans
            (ringMulObj_comp J f.inverseImage O
              (f.pushforward ⋙ Sheaf.sectionsFunctor K X) _ _).symm)
      map_zero' :=
        (congrArg ((Sheaf.sectionsFunctor K X).map (f.adj.unit.app (Sheaf.ringSheaf O)))
            (Sheaf.sectionsFunctor_map_ringZeroHom O X default).symm).trans
          ((Sheaf.ringZeroObj_naturality O (unitSections f X)).trans
            (ringZeroObj_comp J f.inverseImage O
              (f.pushforward ⋙ Sheaf.sectionsFunctor K X)).symm)
      map_one' :=
        (congrArg ((Sheaf.sectionsFunctor K X).map (f.adj.unit.app (Sheaf.ringSheaf O)))
            (Sheaf.sectionsFunctor_map_ringOneHom O X default).symm).trans
          ((Sheaf.ringOneObj_naturality O (unitSections f X)).trans
            (ringOneObj_comp J f.inverseImage O
              (f.pushforward ⋙ Sheaf.sectionsFunctor K X)).symm) }

/-- The unit `O ⟶ f_*f⁻¹O` as a morphism of sheaves of rings. -/
noncomputable def ringUnit : O ⟶ pushforwardRingSheaf f (inverseImageRingSheaf f O) where
  hom :=
    { app := fun X ↦ ringUnitApp f O X
      naturality := fun X Y g ↦ by
        refine RingCat.hom_ext (RingHom.ext fun x ↦ ?_)
        exact NatTrans.naturality_apply (f.adj.unit.app (Sheaf.ringSheaf O)).hom g x }

end DCAG.Sheaves.ToposPushforward

/-! ## The direct image with restricted scalars -/

namespace DCAG.Sheaves.ToposPushforward

open CategoryTheory

section PushforwardModulesAlong

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- The direct image of sheaves of modules along a morphism of topoi, with scalars restricted along
`φ : O' ⟶ f_*O`. -/
noncomputable def pushforwardModulesAlong
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w'))) (O : Sheaf J RingCat.{w})
    {O' : Sheaf K RingCat.{w'}} (φ : O' ⟶ pushforwardRingSheaf f O) :
    SheafOfModules.{w} O ⥤ SheafOfModules.{w'} O' :=
  pushforwardModuleFunctor f O ⋙ SheafOfModules.restrictScalars φ

end PushforwardModulesAlong

end DCAG.Sheaves.ToposPushforward
