/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePullbackComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Mathlib.CategoryTheory.Adjunction.Additive
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesCompIso

/-!
# Direct image and pullback of modules along a composite

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic spaces over `S`.  This file constructs the
isomorphisms `g_* f_* ≅ (f ≫ g)_*` and `f^* g^* ≅ (f ≫ g)^*` of functors on modules.

## Main definitions

* `AlgebraicGeometry.RingedToposHom.pushforwardModulesIsoOfNatIso`: an isomorphism of the direct
  images of sheaves of sets which is compatible with the structure maps induces one on modules.
* `AlgebraicGeometry.Space.pushforwardModulesCompTransport`: the direct image of modules of the
  composite of the morphisms of ringed topoi.
* `AlgebraicGeometry.Space.modulePushforwardCompIso`: the isomorphism `g_* f_* ≅ (f ≫ g)_*`.
* `AlgebraicGeometry.Space.moduleCompAdjunction`: the composite of the two adjunctions.
* `AlgebraicGeometry.Space.modulePullbackCompIso`: the isomorphism `f^* g^* ≅ (f ≫ g)^*`.

## Main results

* `AlgebraicGeometry.Space.smallEtaleRingedToposHom_comp_fSharpRing`: the composition law for the
  structure map on sheaves of rings.
* `AlgebraicGeometry.Space.moduleSheafFunctor_map_pushforwardModulesCompTransport_hom_app`: on
  sheaves of sets, the comparison is that of the topoi.

## References

* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules (ofSheafHom hom_ext_moduleSheafFunctor
  moduleSheafFunctor_map_ofSheafHom)

universe u

namespace AlgebraicGeometry.RingedToposHom

universe v₁ u₁ w₁ v₂ u₂ w₂

variable {X : RingedTopos.{v₁, u₁, w₁}} {Y : RingedTopos.{v₂, u₂, w₂}}
  [X.J.HasSheafCompose (forget RingCat.{w₁})]
  [Y.J.HasSheafCompose (forget RingCat.{w₂})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w₁} RingCat.{w₁})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w₂} RingCat.{w₂})]
  (F H : RingedToposHom X Y)

/-- Let `e` be an isomorphism of the direct images of `F` and `H` which is compatible with the
structure maps. On sheaves of sets, the structure map of `F` followed by `e` is that of `H`. -/
theorem sheafCompose_map_fSharpRing_comp_hom
    (e : F.toToposHom.pushforward ≅ H.toToposHom.pushforward)
    (he : F.structureRingMap ≫
      pullbackRingSheafMapOfNatTrans Y.J
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) e.hom = H.structureRingMap) :
    (sheafCompose Y.J (forget RingCat.{w₂})).map F.structureRingMap ≫
        e.hom.app (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) =
      (sheafCompose Y.J (forget RingCat.{w₂})).map H.structureRingMap :=
  (congrArg (fun n ↦ (sheafCompose Y.J (forget RingCat.{w₂})).map F.structureRingMap ≫ n)
      (ringSheafMap_pullbackRingSheafMapOfNatTrans Y.J
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) e.hom).symm).trans
    ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
      (congrArg (fun m ↦ (sheafCompose Y.J (forget RingCat.{w₂})).map m) he))

/-- On sheaves of sets, the structure map of `H` followed by the inverse of `e` is that of `F`. -/
theorem sheafCompose_map_fSharpRing_comp_inv
    (e : F.toToposHom.pushforward ≅ H.toToposHom.pushforward)
    (he : F.structureRingMap ≫
      pullbackRingSheafMapOfNatTrans Y.J
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) e.hom = H.structureRingMap) :
    (sheafCompose Y.J (forget RingCat.{w₂})).map H.structureRingMap ≫
        e.inv.app (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) =
      (sheafCompose Y.J (forget RingCat.{w₂})).map F.structureRingMap :=
  (congrArg (fun m ↦ m ≫ e.inv.app
        (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)))
      (sheafCompose_map_fSharpRing_comp_hom F H e he).symm).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (fun n ↦ (sheafCompose Y.J (forget RingCat.{w₂})).map F.structureRingMap ≫ n)
        (e.hom_inv_id_app
          (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)))).trans
        (Category.comp_id _)))

/-- On sections, the structure map of `F` followed by `e` is that of `H`. -/
theorem sectionsFunctor_map_hom_fSharpRing
    (e : F.toToposHom.pushforward ≅ H.toToposHom.pushforward)
    (he : F.structureRingMap ≫
      pullbackRingSheafMapOfNatTrans Y.J
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) e.hom = H.structureRingMap)
    (V : Y.Cᵒᵖ)
    (r : (Sheaf.sectionsFunctor Y.J V).obj
      (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))) :
    (Sheaf.sectionsFunctor Y.J V).map
        (e.hom.app (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)))
        ((Sheaf.sectionsFunctor Y.J V).map
          ((sheafCompose Y.J (forget RingCat.{w₂})).map F.structureRingMap) r) =
      (Sheaf.sectionsFunctor Y.J V).map
        ((sheafCompose Y.J (forget RingCat.{w₂})).map H.structureRingMap) r :=
  ((Sheaf.sectionsFunctor Y.J V).map_comp_apply _ _ r).symm.trans
    (congrArg (fun m ↦ (Sheaf.sectionsFunctor Y.J V).map m r)
      (sheafCompose_map_fSharpRing_comp_hom F H e he))

/-- The inverse of `e` is compatible with the structure maps. -/
theorem fSharpRing_comp_pullbackRingSheafMapOfNatTrans_inv
    (e : F.toToposHom.pushforward ≅ H.toToposHom.pushforward)
    (he : F.structureRingMap ≫
      pullbackRingSheafMapOfNatTrans Y.J
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) e.hom = H.structureRingMap) :
    H.structureRingMap ≫
        pullbackRingSheafMapOfNatTrans Y.J
          ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) e.symm.hom =
      F.structureRingMap := by
  refine (sheafCompose Y.J (forget RingCat.{w₂})).map_injective ?_
  refine (CategoryTheory.Functor.map_comp _ _ _).trans ?_
  refine Eq.trans (congrArg
    (fun n ↦ (sheafCompose Y.J (forget RingCat.{w₂})).map H.structureRingMap ≫ n)
    (ringSheafMap_pullbackRingSheafMapOfNatTrans Y.J
      ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) e.symm.hom)) ?_
  exact sheafCompose_map_fSharpRing_comp_inv F H e he

variable [X.J.HasSheafCompose (forget AddCommGrpCat.{w₁})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w₂})]

/-- The morphism of the direct images of a module `M` given by `e`. -/
noncomputable def pushforwardModulesMapOfNatIso
    (e : F.toToposHom.pushforward ≅ H.toToposHom.pushforward)
    (he : F.structureRingMap ≫
      pullbackRingSheafMapOfNatTrans Y.J
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) e.hom = H.structureRingMap)
    (M : SheafOfModules.{w₁} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) :
    F.pushforwardModules.obj M ⟶ H.pushforwardModules.obj M :=
  ofSheafHom
    (e.hom.app (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) M))
    (fun V x y ↦ by
      rw [F.pushforwardModules_add M V x y, H.pushforwardModules_add M V _ _]
      exact Sheaf.moduleAddObj_naturality
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) M
        (Functor.whiskerRight e.hom (Sheaf.sectionsFunctor Y.J V)) x y)
    (fun V r x ↦ by
      rw [F.pushforwardModules_smul M V r x, H.pushforwardModules_smul M V r _]
      refine Eq.trans (Sheaf.moduleSMulObj_naturality
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) M
        (Functor.whiskerRight e.hom (Sheaf.sectionsFunctor Y.J V)) _ x) ?_
      exact congrArg
        (fun t ↦ Sheaf.moduleSMulObj ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) M
          (H.toToposHom.pushforward ⋙ Sheaf.sectionsFunctor Y.J V) t
          ((Sheaf.sectionsFunctor Y.J V).map
            (e.hom.app (Sheaf.moduleSheaf
              ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) M)) x))
        (sectionsFunctor_map_hom_fSharpRing F H e he V r))

/-- The morphism `pushforwardModulesMapOfNatIso` is `e` on sheaves of sets. -/
@[simp]
theorem moduleSheafFunctor_map_pushforwardModulesMapOfNatIso
    (e : F.toToposHom.pushforward ≅ H.toToposHom.pushforward)
    (he : F.structureRingMap ≫
      pullbackRingSheafMapOfNatTrans Y.J
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) e.hom = H.structureRingMap)
    (M : SheafOfModules.{w₁} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) :
    (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).map
        (pushforwardModulesMapOfNatIso F H e he M) =
      e.hom.app (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) M) :=
  rfl

/-- The isomorphism of the direct images of a module `M` given by `e`. -/
noncomputable def pushforwardModulesIsoAppOfNatIso
    (e : F.toToposHom.pushforward ≅ H.toToposHom.pushforward)
    (he : F.structureRingMap ≫
      pullbackRingSheafMapOfNatTrans Y.J
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) e.hom = H.structureRingMap)
    (M : SheafOfModules.{w₁} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) :
    F.pushforwardModules.obj M ≅ H.pushforwardModules.obj M where
  hom := pushforwardModulesMapOfNatIso F H e he M
  inv := pushforwardModulesMapOfNatIso H F e.symm
    (fSharpRing_comp_pullbackRingSheafMapOfNatTrans_inv F H e he) M
  hom_inv_id := hom_ext_moduleSheafFunctor (by
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      moduleSheafFunctor_map_pushforwardModulesMapOfNatIso, Iso.symm_hom]
    exact e.hom_inv_id_app _)
  inv_hom_id := hom_ext_moduleSheafFunctor (by
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
      moduleSheafFunctor_map_pushforwardModulesMapOfNatIso, Iso.symm_hom]
    exact e.inv_hom_id_app _)

/-- Let `e` be an isomorphism of the direct images of sheaves of sets of `F` and `H` which is
compatible with the structure maps. Then `e` induces an isomorphism of the direct images of modules.
-/
noncomputable def pushforwardModulesIsoOfNatIso
    (e : F.toToposHom.pushforward ≅ H.toToposHom.pushforward)
    (he : F.structureRingMap ≫
      pullbackRingSheafMapOfNatTrans Y.J
        ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) e.hom = H.structureRingMap) :
    F.pushforwardModules ≅ H.pushforwardModules :=
  NatIso.ofComponents (pushforwardModulesIsoAppOfNatIso F H e he) fun φ ↦
    hom_ext_moduleSheafFunctor (by
      simp only [CategoryTheory.Functor.map_comp,
        moduleSheafFunctor_map_pushforwardModules_map,
        pushforwardModulesIsoAppOfNatIso,
        moduleSheafFunctor_map_pushforwardModulesMapOfNatIso]
      exact e.hom.naturality _)

end AlgebraicGeometry.RingedToposHom

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS}

/-- The composition law for the structure map on sheaves of rings. -/
theorem smallEtaleRingedToposHom_comp_fSharpRing (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((smallEtaleRingedToposHom B S hS g).comp
          (smallEtaleRingedToposHom B S hS f)).structureRingMap ≫
        pullbackRingSheafMapOfNatTrans
          (Φ := ((smallEtaleRingedToposHom B S hS g).comp
            (smallEtaleRingedToposHom B S hS f)).toToposHom.pushforward)
          (Φ' := (smallEtaleRingedToposHom B S hS (f ≫ g)).toToposHom.pushforward)
          _ _ (smallToposMorphismTypeUComp B S hS f g).hom =
      (smallEtaleRingedToposHom B S hS (f ≫ g)).structureRingMap := by
  refine (sheafCompose (smallEtaleRingedTopos B S hS Z).J
    (forget RingCat.{u})).map_injective ?_
  have h2 : (smallEtaleRingedTopos B S hS Z).forgetRing.map
      ((smallEtaleRingedToposHomCompRingIso B S hS f g).hom.app
        (smallEtaleRingedTopos B S hS X).O) =
      (smallToposMorphismTypeUComp B S hS f g).hom.app (structureSetSheaf B S hS X) :=
    underlyingRingSheaf_map_pullbackCommRingSheafFunctorIsoOfNatIso_hom
      (SmallEtale.topology B S hS Z.1) _ (smallToposMorphismTypeUComp B S hS f g)
  have h := congrArg (fun m ↦ (smallEtaleRingedTopos B S hS Z).forgetRing.map m)
    (smallEtaleRingedToposHom_comp_fSharp B S hS f g)
  rw [CategoryTheory.Functor.map_comp, h2] at h
  refine Eq.trans (CategoryTheory.Functor.map_comp _ _ _) ?_
  refine Eq.trans (congrArg
    (fun n ↦ (sheafCompose (smallEtaleRingedTopos B S hS Z).J (forget RingCat.{u})).map
      (((smallEtaleRingedToposHom B S hS g).comp
        (smallEtaleRingedToposHom B S hS f)).structureRingMap) ≫ n)
    (ringSheafMap_pullbackRingSheafMapOfNatTrans _ _
      (smallToposMorphismTypeUComp B S hS f g).hom)) ?_
  exact h

/-- The composite of the direct images of modules along `f` and `g`, in terms of the morphisms of
ringed topoi. -/
theorem modulePushforward_comp_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePushforward B S hS f ⋙ modulePushforward B S hS g =
      (smallEtaleRingedToposHom B S hS f).pushforwardModules ⋙
        (smallEtaleRingedToposHom B S hS g).pushforwardModules :=
  congrArg₂ (fun (A : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2)
      (A' : Modules.{u, u} B S hS Y.1 Y.2 ⥤ Modules.{u, u} B S hS Z.1 Z.2) ↦ A ⋙ A')
    (pushforwardModules_eq_modulePushforward B S hS f).symm
    (pushforwardModules_eq_modulePushforward B S hS g).symm

/-- The direct image of modules of the composite of the morphisms of ringed topoi of `f` and `g` is
that of the morphism of `f ≫ g`. -/
noncomputable def pushforwardModulesCompTransport (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((smallEtaleRingedToposHom B S hS g).comp
        (smallEtaleRingedToposHom B S hS f)).pushforwardModules ≅
      (smallEtaleRingedToposHom B S hS (f ≫ g)).pushforwardModules :=
  RingedToposHom.pushforwardModulesIsoOfNatIso.{u, u + 1, u, u, u + 1, u} _ _
    (smallToposMorphismTypeUComp B S hS f g)
    (smallEtaleRingedToposHom_comp_fSharpRing B S hS f g)

/-- The isomorphism `g_* f_* ≅ (f ≫ g)_*` of direct images of modules. -/
@[stacks 03LU "pushforward composition",
  stacks 03LU "the composition comparison for direct images"]
noncomputable def modulePushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePushforward B S hS f ⋙ modulePushforward B S hS g ≅
      modulePushforward B S hS (f ≫ g) :=
  eqToIso (modulePushforward_comp_eq B S hS f g) ≪≫
    (RingedToposHom.pushforwardModulesCompIso (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g)).symm ≪≫
    pushforwardModulesCompTransport B S hS f g ≪≫
    eqToIso (pushforwardModules_eq_modulePushforward B S hS (f ≫ g))

/-- On sheaves of sets, the isomorphism between the direct image of a composite of morphisms of
ringed topoi and the composite of the direct images is the identity. -/
theorem moduleSheafFunctor_map_pushforwardModulesCompIso_inv_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map
        ((RingedToposHom.pushforwardModulesCompIso (smallEtaleRingedToposHom B S hS f)
          (smallEtaleRingedToposHom B S hS g)).inv.app F) =
      𝟙 ((smallToposMorphismTypeU B S hS g).pushforward.obj
        ((smallToposMorphismTypeU B S hS f).pushforward.obj
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F))) := rfl

/-- On sheaves of sets, the isomorphism `pushforwardModulesCompTransport` is
`smallToposMorphismTypeUComp`. -/
theorem moduleSheafFunctor_map_pushforwardModulesCompTransport_hom_app (f : X ⟶ Y)
    (g : Y ⟶ Z) (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map
        ((pushforwardModulesCompTransport B S hS f g).hom.app F) =
      (smallToposMorphismTypeUComp B S hS f g).hom.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) := rfl

/-- The composite of the adjunctions `g^* ⊣ g_*` and `f^* ⊣ f_*`, with right adjoint `(f ≫ g)_*`. -/
noncomputable def moduleCompAdjunction (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePullback B S hS g ⋙ modulePullback B S hS f ⊣ modulePushforward B S hS (f ≫ g) :=
  ((modulePullbackAdjunction B S hS g).comp
    (modulePullbackAdjunction B S hS f)).ofNatIsoRight (modulePushforwardCompIso B S hS f g)

/-- The isomorphism `f^* g^* ≅ (f ≫ g)^*` of pullbacks of modules. -/
@[stacks 03LU "pullback composition",
  stacks 03LU "the composition comparison for pullbacks"]
noncomputable def modulePullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePullback B S hS g ⋙ modulePullback B S hS f ≅ modulePullback B S hS (f ≫ g) :=
  Adjunction.leftAdjointUniq (moduleCompAdjunction B S hS f g)
    (modulePullbackAdjunction B S hS (f ≫ g))

end AlgebraicGeometry.Space

end
