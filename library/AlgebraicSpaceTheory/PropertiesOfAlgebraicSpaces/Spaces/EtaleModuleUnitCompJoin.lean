/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleModuleUnitCompJoin.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitChain
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleUnitCompLaw
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompUnit
public import Preliminaries.Categories.Adjunction.ConjugateCompTransfer
public import Preliminaries.Categories.Adjunction.UnitSectionProjection
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences

/-!
# The units of étale restriction of modules along a composite

Let `h : D ⟶ A` and `g : A ⟶ C` be étale morphisms of algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.etaleModulePullbackCompAdjunction_unit`: the adjunction between étale
  restriction and direct image along `h ≫ g` has the same unit as the one composed from the
  adjunctions along `g` and `h`.
* `AlgebraicGeometry.Space.modulePullbackCompIsoEtaleRestriction`: hence the isomorphism of the
  pullback along `h ≫ g` with the composite of the pullbacks is compatible with étale restriction.

## References

* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 04W6](https://stacks.math.columbia.edu/tag/04W6)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe u

namespace SheafOfModules

section PushforwardComp

universe v v₁ v₂ v₃ u₁ u₂ u₃ w

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {C₃ : Type u₃} [Category.{v₃} C₃] {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
  {J₃ : GrothendieckTopology C₃} {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₃} {R₁ : Sheaf J₁ RingCat.{w}}
  {R₂ : Sheaf J₂ RingCat.{w}} {R₃ : Sheaf J₃ RingCat.{w}} [F.IsContinuous J₁ J₂]
  [G.IsContinuous J₂ J₃] (φ : R₁ ⟶ (F.sheafPushforwardContinuous RingCat.{w} J₁ J₂).obj R₂)
  (ψ : R₂ ⟶ (G.sheafPushforwardContinuous RingCat.{w} J₂ J₃).obj R₃)

/-- The direct images along `ψ` and then `φ` of a sheaf of modules are its direct image along the
composite. -/
theorem pushforward_obj_pushforward_obj (M : SheafOfModules.{v} R₃) :
    haveI : (F ⋙ G).IsContinuous J₁ J₃ := Functor.isContinuous_comp F G J₁ J₂ J₃
    (pushforward.{v} φ).obj ((pushforward.{v} ψ).obj M) =
      (pushforward.{v} (F := F ⋙ G)
        (φ ≫ (F.sheafPushforwardContinuous RingCat.{w} J₁ J₂).map ψ)).obj M :=
  rfl

/-- The component of `pushforwardComp` at `M` is the morphism given by the equality of the two
sheaves of modules. -/
theorem pushforwardComp_hom_app_eq_eqToHom (M : SheafOfModules.{v} R₃) :
    (pushforwardComp φ ψ).hom.app M = eqToHom (pushforward_obj_pushforward_obj φ ψ M) :=
  rfl

end PushforwardComp

end SheafOfModules

/-- For `e : X = X'`, a morphism `u : Z ⟶ F X`, followed by `F` of the morphism given by `e`, is
`u` read at `X'`. -/
private theorem DCAG.comp_map_eq_of_eq_eqToHom {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {X X' : C} {Z : D} {u : Z ⟶ F.obj X} {v : Z ⟶ F.obj X'} {c : X ⟶ X'} (e : X = X')
    (hc : c = eqToHom e) (huv : HEq u v) : u ≫ F.map c = v := by
  subst e hc
  simpa using eq_of_heq huv

/-- An equation, read at a definitionally equal type `α`. -/
private theorem DCAG.eq_atType {α : Sort u} {a b : α} (e : a = b) : a = b := e

namespace AlgebraicGeometry.Space

section Sections

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hY : IsAlgebraicSpace B S hS Y}

/-- A composite of three morphisms of modules on sections. -/
private theorem modulesHom_comp_comp_val_app_apply {M N P Q : Modules.{u, u} B S hS Y hY}
    (f : M ⟶ N) (f₁ : N ⟶ P) (f₂ : P ⟶ Q) (W : (SmallEtale B S hS Y)ᵒᵖ) (x : M.val.obj W) :
    (f ≫ f₁ ≫ f₂).val.app W x = f₂.val.app W (f₁.val.app W (f.val.app W x)) :=
  rfl

/-- Two morphisms of modules that agree on sections are equal. -/
private theorem modulesHom_ext {M N : Modules.{u, u} B S hS Y hY} {f g : M ⟶ N}
    (hfg : ∀ (W : (SmallEtale B S hS Y)ᵒᵖ) (x : M.val.obj W), f.val.app W x = g.val.app W x) :
    f = g :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ hfg W x))

/-- Morphisms to equal modules that agree on sections are equal. -/
private theorem modulesHom_heq {M N N' : Modules.{u, u} B S hS Y hY} (e : N = N') {f : M ⟶ N}
    {g : M ⟶ N'}
    (hfg : ∀ (W : (SmallEtale B S hS Y)ᵒᵖ) (x : M.val.obj W),
      HEq (f.val.app W x) (g.val.app W x)) : HEq f g := by
  subst e
  exact heq_of_eq (modulesHom_ext fun W x ↦ eq_of_heq (hfg W x))

end Sections

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {A C D : AlgebraicSpaces B S hS}
variable (h : D ⟶ A) (g : A ⟶ C) (hh : IsEtale B S hS h.hom) (hg : IsEtale B S hS g.hom)
    (hhg : IsEtale B S hS (h ≫ g).hom)

section Unit

variable (M : Modules.{u, u} B S hS C.1 C.2)

/-- The component of `smallToposMorphismTypeUComp h g` at the sheaf of sets underlying the
iterated étale restriction of `M` along `g` and then `h`, spelled with `Sheaf.moduleSheafFunctor`,
is its component at the same sheaf spelled with `moduleSetSheaf`. -/
private theorem smallToposMorphismTypeU_comp_hom_app_moduleSetSheaf :
    (smallToposMorphismTypeUComp B S hS h g).hom.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS D)).obj
          ((etaleModulePullback.{u, u} B S hS h hh).obj
            ((etaleModulePullback.{u, u} B S hS g hg).obj M))) =
      (smallToposMorphismTypeUComp B S hS h g).hom.app
        (moduleSetSheaf B S hS D
          ((etaleModulePullback.{u, u} B S hS h hh).obj
            ((etaleModulePullback.{u, u} B S hS g hg).obj M))) := rfl

/-- The component of `smallToposMorphismTypeUComp h g` at the sheaf of sets underlying the
iterated étale restriction of `M` along `g` and then `h` is its component at the étale restriction
along `h` of the sheaf of sets underlying the restriction of `M` along `g`. -/
private theorem smallToposMorphismTypeU_comp_hom_app_setRestriction :
    (smallToposMorphismTypeUComp B S hS h g).hom.app
        (moduleSetSheaf B S hS D
          ((etaleModulePullback.{u, u} B S hS h hh).obj
            ((etaleModulePullback.{u, u} B S hS g hg).obj M))) =
      (smallToposMorphismTypeUComp B S hS h g).hom.app
        ((smallEtaleSetRestriction B S hS h hh).obj
          (moduleSetSheaf B S hS A ((etaleModulePullback.{u, u} B S hS g hg).obj M))) := rfl

/-- The component of `smallToposMorphismTypeUComp h g` at the étale restriction along `h` of the
sheaf of sets underlying the restriction of `M` along `g` is its component at the iterated étale
restriction, along `g` and then `h`, of the sheaf of sets underlying `M`. -/
private theorem smallToposMorphismTypeU_comp_hom_app_setRestriction_comp :
    (smallToposMorphismTypeUComp B S hS h g).hom.app
        ((smallEtaleSetRestriction B S hS h hh).obj
          (moduleSetSheaf B S hS A ((etaleModulePullback.{u, u} B S hS g hg).obj M))) =
      (smallToposMorphismTypeUComp B S hS h g).hom.app
        ((smallEtaleSetRestriction B S hS h hh).obj
          ((smallEtaleSetRestriction B S hS g hg).obj (moduleSetSheaf B S hS C M))) := rfl

/-- The morphism of sheaves of sets underlying the direct image along `g` of the unit of étale
restriction of modules along `h`, at the restriction of `M` along `g`, is the direct image along
`g` of the corresponding morphism of sheaves of sets given by
`moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_app`. -/
private theorem moduleSheafFunctor_map_modulePushforward_unit_app :
    type_of% ((moduleSheafFunctor_map_modulePushforward_map B S hS g
        ((etaleModulePullbackAdjunction B S hS h hh).unit.app
          ((etaleModulePullback.{u, u} B S hS g hg).obj M))).trans
      (congrArg (smallEtaleDirectImage B S hS g).map
        (moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_app B S hS h hh
          ((etaleModulePullback.{u, u} B S hS g hg).obj M)))) :=
  ((moduleSheafFunctor_map_modulePushforward_map B S hS g
       ((etaleModulePullbackAdjunction B S hS h hh).unit.app
         ((etaleModulePullback.{u, u} B S hS g hg).obj M))).trans
     (congrArg (smallEtaleDirectImage B S hS g).map
       (moduleSheafFunctor_map_etaleModulePullbackAdjunction_unit_app B S hS h hh
         ((etaleModulePullback.{u, u} B S hS g hg).obj M))) :)

/-- The unit at `M` of the composite of the étale restriction adjunctions along `g` and `h`,
transported along `modulePushforwardCompIso h g`, is the unit along `g`, followed by the direct
image along `g` of the unit along `h`, followed by the component of
`modulePushforwardCompIso h g`. -/
private theorem etaleModulePullbackCompInner_unit_app :
    (((etaleModulePullbackAdjunction B S hS g hg).comp
          (etaleModulePullbackAdjunction B S hS h hh)).ofNatIsoRight
            (modulePushforwardCompIso B S hS h g)).unit.app M =
      (etaleModulePullbackAdjunction B S hS g hg).unit.app M ≫
        (modulePushforward B S hS g).map
          ((etaleModulePullbackAdjunction B S hS h hh).unit.app
            ((etaleModulePullback.{u, u} B S hS g hg).obj M)) ≫
        (modulePushforwardCompIso B S hS h g).hom.app
          ((etaleModulePullback.{u, u} B S hS h hh).obj
            ((etaleModulePullback.{u, u} B S hS g hg).obj M)) :=
  Adjunction.comp_ofNatIsoRight_unit_app (etaleModulePullbackAdjunction B S hS g hg)
    (etaleModulePullbackAdjunction B S hS h hh) (modulePushforwardCompIso B S hS h g) M

/-- At the sheaf of sets underlying `M`, the unit of étale restriction of sheaves of sets along
`g`, followed by the direct image along `g` of the unit along `h`, followed by the component of
`smallToposMorphismTypeUComp h g`, is the unit of étale restriction along `h ≫ g`. -/
private theorem smallEtaleSetRestrictionAdjunction_unit_comp_app_moduleSetSheaf :
    (smallEtaleSetRestrictionAdjunction B S hS g hg).unit.app
          (moduleSetSheaf B S hS C M) ≫
        (smallEtaleDirectImage B S hS g).map
          ((smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
            (moduleSetSheaf B S hS A ((etaleModulePullback.{u, u} B S hS g hg).obj M))) ≫
        (smallToposMorphismTypeUComp B S hS h g).hom.app
          ((smallEtaleSetRestriction B S hS h hh).obj
            ((smallEtaleSetRestriction B S hS g hg).obj (moduleSetSheaf B S hS C M))) =
      (smallEtaleSetRestrictionAdjunction B S hS (h ≫ g) hhg).unit.app
        (moduleSetSheaf B S hS C M) :=
  smallEtaleSetRestrictionAdjunction_unit_comp_app B S hS h g hh hg hhg
    (moduleSetSheaf B S hS C M)

variable (W : (SmallEtale B S hS C.1)ᵒᵖ)

/-- On a section `z` over `W`, the direct image along `g` of the unit of étale restriction of
modules along `h` takes the value of the morphism of sheaves of sets of
`moduleSheafFunctor_map_modulePushforward_unit_app`. -/
private theorem moduleSheafFunctor_map_modulePushforward_unit_val_app (z :
    ((modulePushforward B S hS g).obj
    ((etaleModulePullback.{u, u} B S hS g hg).obj M)).val.obj W) :
    type_of% ((moduleSheafFunctor_map_hom_app
        ((modulePushforward B S hS g).map
          ((etaleModulePullbackAdjunction B S hS h hh).unit.app
            ((etaleModulePullback.{u, u} B S hS g hg).obj M))) W z).symm.trans
      (Sheaf.hom_congr_app_apply
        (moduleSheafFunctor_map_modulePushforward_unit_app B S hS h g hh hg M) W z)) :=
  ((moduleSheafFunctor_map_hom_app
       ((modulePushforward B S hS g).map
         ((etaleModulePullbackAdjunction B S hS h hh).unit.app
           ((etaleModulePullback.{u, u} B S hS g hg).obj M))) W z).symm.trans
     (Sheaf.hom_congr_app_apply
       (moduleSheafFunctor_map_modulePushforward_unit_app B S hS h g hh hg M) W z) :)

/-- On a section `v` over `W`, the component of `modulePushforwardCompIso h g` at the iterated
étale restriction of `M` takes the value of the morphism of sheaves of sets underlying the
corresponding component of `Functor.compIsoCongr` applied to `pushforwardModulesCompAt h g`. -/
private theorem modulePushforwardCompIso_hom_app_val_app_compIsoCongr
    (v : ((modulePushforward B S hS h ⋙ modulePushforward B S hS g).obj
      ((etaleModulePullback.{u, u} B S hS h hh).obj
        ((etaleModulePullback.{u, u} B S hS g hg).obj M))).val.obj W) :
    ((modulePushforwardCompIso B S hS h g).hom.app
          ((etaleModulePullback.{u, u} B S hS h hh).obj
            ((etaleModulePullback.{u, u} B S hS g hg).obj M))).val.app W v =
      ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS C)).map
        ((CategoryTheory.Functor.compIsoCongr
          (pushforwardModules_eq_modulePushforward B S hS h)
          (pushforwardModules_eq_modulePushforward B S hS g)
          (pushforwardModules_eq_modulePushforward B S hS (h ≫ g))
          (pushforwardModulesCompAt B S hS h g)).hom.app
            ((etaleModulePullback.{u, u} B S hS h hh).obj
              ((etaleModulePullback.{u, u} B S hS g hg).obj M)))).hom.app W v :=
  (modulesHom_val_app_congr (modulePushforwardCompIso_hom_app_eq B S hS h g
        ((etaleModulePullback.{u, u} B S hS h hh).obj
          ((etaleModulePullback.{u, u} B S hS g hg).obj M))) W v).trans
    (moduleSheafFunctor_map_hom_app _ W v).symm

/-- On a section `v` over `W`, the morphism of sheaves of sets underlying the component of
`Functor.compIsoCongr` applied to `pushforwardModulesCompAt h g`, at the iterated étale restriction
of `M`, agrees with the component of `smallToposMorphismTypeUComp h g` at its underlying sheaf of
sets. -/
private theorem moduleSheafFunctor_map_compIsoCongr_hom_app_apply
    (v : ((modulePushforward B S hS h ⋙ modulePushforward B S hS g).obj
      ((etaleModulePullback.{u, u} B S hS h hh).obj
        ((etaleModulePullback.{u, u} B S hS g hg).obj M))).val.obj W) :
    ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS C)).map
          ((CategoryTheory.Functor.compIsoCongr
            (pushforwardModules_eq_modulePushforward B S hS h)
            (pushforwardModules_eq_modulePushforward B S hS g)
            (pushforwardModules_eq_modulePushforward B S hS (h ≫ g))
            (pushforwardModulesCompAt B S hS h g)).hom.app
              ((etaleModulePullback.{u, u} B S hS h hh).obj
                ((etaleModulePullback.{u, u} B S hS g hg).obj M)))).hom.app W v =
      ((smallToposMorphismTypeUComp B S hS h g).hom.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS D)).obj
          ((etaleModulePullback.{u, u} B S hS h hh).obj
            ((etaleModulePullback.{u, u} B S hS g hg).obj M)))).hom.app W v :=
  Sheaf.hom_congr_app_apply (moduleSheafFunctor_map_compIsoCongr_hom_app B S hS h g
    ((etaleModulePullback.{u, u} B S hS h hh).obj
      ((etaleModulePullback.{u, u} B S hS g hg).obj M))) W v

/-- On a section `s` of `M` over `W`, the composite of
`smallEtaleSetRestrictionAdjunction_unit_comp_app_moduleSetSheaf` takes the value of the unit of
étale restriction of modules along `h ≫ g`. -/
private theorem smallEtaleSetRestrictionAdjunction_unit_comp_app_val_app (s : M.val.obj W) :
    type_of% ((Sheaf.hom_congr_app_apply
        (smallEtaleSetRestrictionAdjunction_unit_comp_app_moduleSetSheaf B S hS h g hh hg hhg M)
        W s).trans
      (DCAG.eq_atType (α := ((smallToposMorphismTypeU B S hS (h ≫ g)).pushforward.obj
            ((smallEtaleSetRestriction B S hS (h ≫ g) hhg).obj
              (moduleSetSheaf B S hS C M))).obj.obj W)
        (DCAG.eq_atType (α := ((smallEtaleDirectImage B S hS (h ≫ g)).obj
              ((smallEtaleSetRestriction B S hS (h ≫ g) hhg).obj
                (moduleSetSheaf B S hS C M))).obj.obj W)
          (DCAG.eq_atType (α := ((smallEtaleDirectImage B S hS (h ≫ g)).obj
                (moduleSetSheaf B S hS D
                  ((etaleModulePullback.{u, u} B S hS (h ≫ g) hhg).obj M))).obj.obj W)
            (etaleModulePullbackAdjunction_unit_val_app_eq_setRestriction
              B S hS (h ≫ g) hhg M W s).symm)))) :=
  ((Sheaf.hom_congr_app_apply
       (smallEtaleSetRestrictionAdjunction_unit_comp_app_moduleSetSheaf B S hS h g hh hg hhg M)
       W s).trans
     (DCAG.eq_atType (α := ((smallToposMorphismTypeU B S hS (h ≫ g)).pushforward.obj
           ((smallEtaleSetRestriction B S hS (h ≫ g) hhg).obj
             (moduleSetSheaf B S hS C M))).obj.obj W)
       (DCAG.eq_atType (α := ((smallEtaleDirectImage B S hS (h ≫ g)).obj
             ((smallEtaleSetRestriction B S hS (h ≫ g) hhg).obj
               (moduleSetSheaf B S hS C M))).obj.obj W)
         (DCAG.eq_atType (α := ((smallEtaleDirectImage B S hS (h ≫ g)).obj
               (moduleSetSheaf B S hS D
                 ((etaleModulePullback.{u, u} B S hS (h ≫ g) hhg).obj M))).obj.obj W)
           (etaleModulePullbackAdjunction_unit_val_app_eq_setRestriction
             B S hS (h ≫ g) hhg M W s).symm))) :)

/-- The three maps of `smallEtaleSetRestrictionAdjunction_unit_comp_app_moduleSetSheaf`, applied to
a section `s` of `M` one after another, are their composite applied to `s`. -/
private theorem smallEtaleSetRestrictionAdjunction_unit_comp_val_app_eq (s : M.val.obj W) :
    type_of% ((Sheaf.comp_hom_app_apply
          ((smallEtaleDirectImage B S hS g).map
            ((smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
              (moduleSetSheaf B S hS A ((etaleModulePullback.{u, u} B S hS g hg).obj M))))
          ((smallToposMorphismTypeUComp B S hS h g).hom.app
            ((smallEtaleSetRestriction B S hS h hh).obj
              ((smallEtaleSetRestriction B S hS g hg).obj (moduleSetSheaf B S hS C M)))) W
          (((smallEtaleSetRestrictionAdjunction B S hS g hg).unit.app
            (moduleSetSheaf B S hS C M)).hom.app W s)).symm.trans
        (Sheaf.comp_hom_app_apply
            ((smallEtaleSetRestrictionAdjunction B S hS g hg).unit.app
              (moduleSetSheaf B S hS C M))
            ((smallEtaleDirectImage B S hS g).map
                ((smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
                  (moduleSetSheaf B S hS A
                    ((etaleModulePullback.{u, u} B S hS g hg).obj M))) ≫
              (smallToposMorphismTypeUComp B S hS h g).hom.app
                ((smallEtaleSetRestriction B S hS h hh).obj
                  ((smallEtaleSetRestriction B S hS g hg).obj
                    (moduleSetSheaf B S hS C M)))) W s).symm) :=
  ((Sheaf.comp_hom_app_apply
          ((smallEtaleDirectImage B S hS g).map
            ((smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
              (moduleSetSheaf B S hS A ((etaleModulePullback.{u, u} B S hS g hg).obj M))))
          ((smallToposMorphismTypeUComp B S hS h g).hom.app
            ((smallEtaleSetRestriction B S hS h hh).obj
              ((smallEtaleSetRestriction B S hS g hg).obj (moduleSetSheaf B S hS C M)))) W
          (((smallEtaleSetRestrictionAdjunction B S hS g hg).unit.app
            (moduleSetSheaf B S hS C M)).hom.app W s)).symm.trans
        (Sheaf.comp_hom_app_apply
            ((smallEtaleSetRestrictionAdjunction B S hS g hg).unit.app
              (moduleSetSheaf B S hS C M))
            ((smallEtaleDirectImage B S hS g).map
                ((smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
                  (moduleSetSheaf B S hS A
                    ((etaleModulePullback.{u, u} B S hS g hg).obj M))) ≫
              (smallToposMorphismTypeUComp B S hS h g).hom.app
                ((smallEtaleSetRestriction B S hS h hh).obj
                  ((smallEtaleSetRestriction B S hS g hg).obj
                    (moduleSetSheaf B S hS C M)))) W s).symm :)

/-- On a section `s` of `M` over `W`, the three factors of
`smallEtaleSetRestrictionAdjunction_unit_comp_app_moduleSetSheaf`, applied one after another, take
`s` to the value of the unit of étale restriction of modules along `h ≫ g`. -/
private theorem smallEtaleSetRestrictionAdjunction_unit_comp_val_app (s : M.val.obj W) :
    type_of% ((smallEtaleSetRestrictionAdjunction_unit_comp_val_app_eq B S hS h g hh hg M W s).trans
      (smallEtaleSetRestrictionAdjunction_unit_comp_app_val_app B S hS h g hh hg hhg M W s)) :=
  ((smallEtaleSetRestrictionAdjunction_unit_comp_val_app_eq B S hS h g hh hg M W s).trans
    (smallEtaleSetRestrictionAdjunction_unit_comp_app_val_app B S hS h g hh hg hhg M W s) :)

/-- On a section `v` over `W`, the component of `modulePushforwardCompIso h g` at the iterated
étale restriction of `M` takes the value of the component of `smallToposMorphismTypeUComp h g` at
the étale restriction along `h` of the sheaf of sets underlying the restriction of `M` along
`g`. -/
private theorem modulePushforwardCompIso_hom_app_val_app_setRestriction
    (v : ((modulePushforward B S hS h ⋙ modulePushforward B S hS g).obj
      ((etaleModulePullback.{u, u} B S hS h hh).obj
        ((etaleModulePullback.{u, u} B S hS g hg).obj M))).val.obj W) :
    type_of% ((((modulePushforwardCompIso_hom_app_val_app_compIsoCongr B S hS h g hh hg M W v).trans
          (moduleSheafFunctor_map_compIsoCongr_hom_app_apply B S hS h g hh hg M W v)).trans
        (Sheaf.hom_congr_app_apply
          (smallToposMorphismTypeU_comp_hom_app_moduleSetSheaf B S hS h g hh hg M) W v)).trans
      (Sheaf.hom_congr_app_apply
        (smallToposMorphismTypeU_comp_hom_app_setRestriction B S hS h g hh hg M) W v)) :=
  ((((modulePushforwardCompIso_hom_app_val_app_compIsoCongr B S hS h g hh hg M W v).trans
         (moduleSheafFunctor_map_compIsoCongr_hom_app_apply B S hS h g hh hg M W v)).trans
       (Sheaf.hom_congr_app_apply
         (smallToposMorphismTypeU_comp_hom_app_moduleSetSheaf B S hS h g hh hg M) W v)).trans
     (Sheaf.hom_congr_app_apply
       (smallToposMorphismTypeU_comp_hom_app_setRestriction B S hS h g hh hg M) W v) :)

/-- On a section `s` of `M` over `W`, the unit of the composite adjunction takes the value of the
three-factor composite of `etaleModulePullbackCompInner_unit_app`. -/
private theorem innerUnitStep₁ (s : M.val.obj W) :
    type_of% (modulesHom_val_app_congr
      (etaleModulePullbackCompInner_unit_app B S hS h g hh hg M) W s) :=
  (modulesHom_val_app_congr (etaleModulePullbackCompInner_unit_app B S hS h g hh hg M) W s :)

/-- The component of `smallToposMorphismTypeUComp h g` applied to both sides of
`moduleSheafFunctor_map_modulePushforward_unit_val_app`, at the value of the unit along `g` at a
section `s` of `M`. -/
private theorem innerUnitStep₄ (s : M.val.obj W) :
    type_of% (Sheaf.hom_app_apply_congr ((smallToposMorphismTypeUComp B S hS h g).hom.app
        ((smallEtaleSetRestriction B S hS h hh).obj
          (moduleSetSheaf B S hS A ((etaleModulePullback.{u, u} B S hS g hg).obj M)))) W
      (moduleSheafFunctor_map_modulePushforward_unit_val_app B S hS h g hh hg M W
        (((etaleModulePullbackAdjunction B S hS g hg).unit.app M).val.app W s))) :=
  (Sheaf.hom_app_apply_congr ((smallToposMorphismTypeUComp B S hS h g).hom.app
       ((smallEtaleSetRestriction B S hS h hh).obj
         (moduleSetSheaf B S hS A ((etaleModulePullback.{u, u} B S hS g hg).obj M)))) W
     (moduleSheafFunctor_map_modulePushforward_unit_val_app B S hS h g hh hg M W
       (((etaleModulePullbackAdjunction B S hS g hg).unit.app M).val.app W s)) :)

/-- The direct image along `g` of the unit of étale restriction of sheaves of sets along `h`, and
then the component of `smallToposMorphismTypeUComp h g`, applied to the identification of the
value at a section `s` of `M` of the unit of étale restriction of modules along `g` with that of
sheaves of sets. -/
private theorem innerUnitStep₅ (s : M.val.obj W) :
    type_of% (Sheaf.hom_app_apply_congr ((smallToposMorphismTypeUComp B S hS h g).hom.app
        ((smallEtaleSetRestriction B S hS h hh).obj
          (moduleSetSheaf B S hS A ((etaleModulePullback.{u, u} B S hS g hg).obj M)))) W
      (Sheaf.hom_app_apply_congr
        ((smallEtaleDirectImage B S hS g).map
          ((smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
            (moduleSetSheaf B S hS A
              ((etaleModulePullback.{u, u} B S hS g hg).obj M)))) W
        (etaleModulePullbackAdjunction_unit_val_app_eq_setRestriction B S hS g hg M W s))) :=
  (Sheaf.hom_app_apply_congr ((smallToposMorphismTypeUComp B S hS h g).hom.app
       ((smallEtaleSetRestriction B S hS h hh).obj
         (moduleSetSheaf B S hS A ((etaleModulePullback.{u, u} B S hS g hg).obj M)))) W
     (Sheaf.hom_app_apply_congr
       ((smallEtaleDirectImage B S hS g).map
         ((smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
           (moduleSetSheaf B S hS A
             ((etaleModulePullback.{u, u} B S hS g hg).obj M)))) W
       (etaleModulePullbackAdjunction_unit_val_app_eq_setRestriction B S hS g hg M W s)) :)

/-- At the image of a section `s` of `M` under the units of étale restriction of sheaves of sets
along `g` and then `h`, the component of `smallToposMorphismTypeUComp h g` read at the iterated
étale restriction of the sheaf of sets underlying `M`. -/
private theorem innerUnitStep₆ (s : M.val.obj W) :
    type_of% (Sheaf.hom_congr_app_apply
      (smallToposMorphismTypeU_comp_hom_app_setRestriction_comp B S hS h g hh hg M) W
      (((smallEtaleDirectImage B S hS g).map
          ((smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
            (moduleSetSheaf B S hS A
              ((etaleModulePullback.{u, u} B S hS g hg).obj M)))).hom.app W
        (((smallEtaleSetRestrictionAdjunction B S hS g hg).unit.app
          (moduleSetSheaf B S hS C M)).hom.app W s))) :=
  (Sheaf.hom_congr_app_apply
     (smallToposMorphismTypeU_comp_hom_app_setRestriction_comp B S hS h g hh hg M) W
     (((smallEtaleDirectImage B S hS g).map
         ((smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
           (moduleSetSheaf B S hS A
             ((etaleModulePullback.{u, u} B S hS g hg).obj M)))).hom.app W
       (((smallEtaleSetRestrictionAdjunction B S hS g hg).unit.app
         (moduleSetSheaf B S hS C M)).hom.app W s)) :)

/-- The unit of the composed adjunction on sections, as a composite of three maps. -/
private theorem innerUnitVal₁₂₃ (s : M.val.obj W) :
    type_of% ((innerUnitStep₁ B S hS h g hh hg M W s).trans
      (modulesHom_comp_comp_val_app_apply
        ((etaleModulePullbackAdjunction B S hS g hg).unit.app M)
        ((modulePushforward B S hS g).map
          ((etaleModulePullbackAdjunction B S hS h hh).unit.app
            ((etaleModulePullback.{u, u} B S hS g hg).obj M)))
        ((modulePushforwardCompIso B S hS h g).hom.app
          ((etaleModulePullback.{u, u} B S hS h hh).obj
            ((etaleModulePullback.{u, u} B S hS g hg).obj M))) W s)) :=
  ((innerUnitStep₁ B S hS h g hh hg M W s).trans
     (modulesHom_comp_comp_val_app_apply
       ((etaleModulePullbackAdjunction B S hS g hg).unit.app M)
       ((modulePushforward B S hS g).map
         ((etaleModulePullbackAdjunction B S hS h hh).unit.app
           ((etaleModulePullback.{u, u} B S hS g hg).obj M)))
       ((modulePushforwardCompIso B S hS h g).hom.app
         ((etaleModulePullback.{u, u} B S hS h hh).obj
           ((etaleModulePullback.{u, u} B S hS g hg).obj M))) W s) :)

/-- At the image of the value of the unit along `g` at a section `s` of `M` under the unit along
`h`, the component of `smallToposMorphismTypeUComp h g` takes the value at `s` of the unit of étale
restriction of modules along `h ≫ g`. -/
private theorem innerUnitStep₆_trans (s : M.val.obj W) :
    type_of% ((innerUnitStep₆ B S hS h g hh hg M W s).trans
      (smallEtaleSetRestrictionAdjunction_unit_comp_val_app B S hS h g hh hg hhg M W s)) :=
  ((innerUnitStep₆ B S hS h g hh hg M W s).trans
    (smallEtaleSetRestrictionAdjunction_unit_comp_val_app B S hS h g hh hg hhg M W s) :)

/-- Étale restriction of `M` along `g` and then along `h` is its étale restriction along `h ≫ g`. -/
private theorem etaleModulePullback_obj_etaleModulePullback_obj :
    (etaleModulePullback.{u, u} B S hS h hh).obj ((etaleModulePullback.{u, u} B S hS g hg).obj M) =
      (etaleModulePullback.{u, u} B S hS (h ≫ g) hhg).obj M :=
  SheafOfModules.pushforward_obj_pushforward_obj (F := smallEtalePostcomp B S hS h hh)
    (G := smallEtalePostcomp B S hS g hg) (etaleRestrictionRingMap B S hS h hh)
    (etaleRestrictionRingMap B S hS g hg) M

/-- The component at `M` of `etaleModulePullbackComp` is the morphism given by the equality of the
two étale restrictions. -/
private theorem etaleModulePullbackComp_hom_app_eq_eqToHom :
    (etaleModulePullbackComp B S hS h g hh hg hhg).hom.app M =
      eqToHom (etaleModulePullback_obj_etaleModulePullback_obj B S hS h g hh hg hhg M) :=
  SheafOfModules.pushforwardComp_hom_app_eq_eqToHom (F := smallEtalePostcomp B S hS h hh)
    (G := smallEtalePostcomp B S hS g hg) (etaleRestrictionRingMap B S hS h hh)
    (etaleRestrictionRingMap B S hS g hg) M

/-- The unit of the composite adjunction at `M` is the unit along `h ≫ g`, read at the equal
module. -/
private theorem etaleModulePullbackCompInner_unit_app_heq :
    HEq ((((etaleModulePullbackAdjunction B S hS g hg).comp
          (etaleModulePullbackAdjunction B S hS h hh)).ofNatIsoRight
            (modulePushforwardCompIso B S hS h g)).unit.app M)
      ((etaleModulePullbackAdjunction B S hS (h ≫ g) hhg).unit.app M) := by
  refine modulesHom_heq (congrArg (modulePushforward B S hS (h ≫ g)).obj
    (etaleModulePullback_obj_etaleModulePullback_obj B S hS h g hh hg hhg M)) fun W s ↦ ?_
  refine (heq_of_eq (innerUnitVal₁₂₃ B S hS h g hh hg M W s)).trans ?_
  refine (heq_of_eq
    (modulePushforwardCompIso_hom_app_val_app_setRestriction B S hS h g hh hg M W _)).trans ?_
  refine (heq_of_eq (innerUnitStep₄ B S hS h g hh hg M W s)).trans ?_
  refine (heq_of_eq (innerUnitStep₅ B S hS h g hh hg M W s)).trans ?_
  exact heq_of_eq (innerUnitStep₆_trans B S hS h g hh hg hhg M W s)

/-- The two adjunctions have the same unit at `M`. -/
private theorem etaleModulePullbackCompAdjunction_unit_app_eq :
    (etaleModulePullbackCompAdjunction B S hS h g hh hg hhg).unit.app M =
      (etaleModulePullbackAdjunction B S hS (h ≫ g) hhg).unit.app M :=
  (etaleModulePullbackCompAdjunction_unit_app B S hS h g hh hg hhg M).trans
    (DCAG.comp_map_eq_of_eq_eqToHom (modulePushforward B S hS (h ≫ g)) _
      (etaleModulePullbackComp_hom_app_eq_eqToHom B S hS h g hh hg hhg M)
      (etaleModulePullbackCompInner_unit_app_heq B S hS h g hh hg hhg M))

/-- The adjunction between étale restriction and direct image of modules along `h ≫ g` has the same
unit as the one composed from the adjunctions along `g` and `h`. -/
theorem etaleModulePullbackCompAdjunction_unit :
    (etaleModulePullbackCompAdjunction B S hS h g hh hg hhg).unit =
      (etaleModulePullbackAdjunction B S hS (h ≫ g) hhg).unit :=
  NatTrans.ext
    (funext fun N ↦ etaleModulePullbackCompAdjunction_unit_app_eq B S hS h g hh hg hhg N)

/-- For étale morphisms `h` and `g`, `modulePullbackCompIso` corresponds to
`etaleModulePullbackComp` under the isomorphisms of inverse image and étale restriction along `g`,
`h` and `h ≫ g`. -/
theorem modulePullbackCompIso_hom_comp_etaleRestriction :
    (modulePullbackCompIso B S hS h g).hom ≫
        (modulePullbackIsoEtaleModulePullback B S hS (h ≫ g) hhg).hom =
      Functor.whiskerLeft (modulePullback B S hS g)
          (modulePullbackIsoEtaleModulePullback B S hS h hh).hom ≫
        Functor.whiskerRight (modulePullbackIsoEtaleModulePullback B S hS g hg).hom
            (etaleModulePullback.{u, u} B S hS h hh) ≫
          (etaleModulePullbackComp B S hS h g hh hg hhg).hom := by
  have hΦ : ∀ {X' Y' : AlgebraicSpaces B S hS} (f : X' ⟶ Y') (hf : IsEtale B S hS f.hom),
      (Adjunction.leftAdjointUniq (modulePullbackAdjunction B S hS f)
          (etaleModulePullbackAdjunction B S hS f hf)).hom =
        (modulePullbackIsoEtaleModulePullback B S hS f hf).hom := by
    intro X' Y' f hf
    rw [show etaleModulePullbackAdjunction B S hS f hf =
        (modulePullbackAdjunction B S hS f).ofNatIsoLeft
          (modulePullbackIsoEtaleModulePullback B S hS f hf) from rfl,
      Adjunction.leftAdjointUniq_hom_ofNatIsoLeft, Adjunction.leftAdjointUniq_refl,
      Category.id_comp]
  have hC : modulePullbackCompIso B S hS h g =
      Adjunction.leftAdjointUniq (moduleCompAdjunction B S hS h g)
        (modulePullbackAdjunction B S hS (h ≫ g)) := rfl
  rw [hC, ← hΦ (h ≫ g) hhg, Adjunction.leftAdjointUniq_trans, ← hΦ h hh, ← hΦ g hg,
    Adjunction.whiskerLeft_leftAdjointUniq_hom _ _ (modulePullbackAdjunction B S hS g),
    Adjunction.whiskerRight_leftAdjointUniq_hom _ _
      (etaleModulePullbackAdjunction B S hS h hh),
    Adjunction.leftAdjointUniq_trans_assoc,
    ← Adjunction.leftAdjointUniq_hom_ofNatIsoRight _ _ (modulePushforwardCompIso B S hS h g),
    ← Adjunction.leftAdjointUniq_hom_ofNatIsoLeft]
  exact Adjunction.leftAdjointUniq_hom_congr_unit _ _ _
    (etaleModulePullbackCompAdjunction_unit B S hS h g hh hg hhg).symm

/-- The values of `etaleSect` for `h` and `g` in turn agree with those for `h ≫ g`. -/
theorem etaleRestrictionComp :
    QuasiCoherentDescent.EtaleRestrictionComp B S hS h g hh hg hhg where
  comp_app M U m := by
    have key := CategoryTheory.NatTrans.congr_app
      (modulePullbackCompIso_hom_comp_etaleRestriction B S hS h g hh hg hhg) M
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app] at key
    have key2 := congrArg (fun k ↦ k.val.app (op U) m) key
    simp only [SheafOfModules.comp_val_app_apply,
      etaleModulePullbackComp_hom_app_val_app B S hS h g hh hg hhg,
      etaleModulePullback_map_val_app B S hS h hh] at key2
    rwa [← etaleSect_eq B S hS h hh ((modulePullback B S hS g).obj M) U m,
      ← etaleSect_eq B S hS g hg M ((smallEtalePostcomp B S hS h hh).obj U),
      ← etaleSect_eq B S hS (h ≫ g) hhg M U] at key2

end Unit

/-- For étale morphisms `h` and `g`, the isomorphism of the pullback of modules along `h ≫ g` with
the composite of the pullbacks is compatible with the isomorphisms with étale restriction. -/
theorem modulePullbackCompIsoEtaleRestriction :
    QuasiCoherentDescent.ModulePullbackCompIsoEtaleRestriction B S hS :=
  { comp_app := fun h' g' hh' hg' hhg' M U m ↦
      (etaleRestrictionComp B S hS h' g' hh' hg' hhg').comp_app M U m }

end AlgebraicGeometry.Space
