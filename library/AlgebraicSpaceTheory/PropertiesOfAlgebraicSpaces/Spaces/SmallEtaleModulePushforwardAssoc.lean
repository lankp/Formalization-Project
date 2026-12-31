/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePushforwardAssoc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.Categories.Comma.Over.PullbackCoherence

/-!
# Associativity of the direct image

## Main definitions

* `CategoryTheory.Equivalence.transportCompApp`: the isomorphism of a composition of functors,
  conjugated by equivalences.
* `AlgebraicGeometry.Space.pushforwardModulesCompAt`: the isomorphism `g_* f_* ≅ (f ≫ g)_*` of
  direct images of modules for the morphisms of ringed topoi.

## Main results

* `CategoryTheory.Equivalence.transportCompApp_assoc`: Conjugation by equivalences preserves the
  associativity of isomorphisms of compositions.
* `AlgebraicGeometry.Space.spacesBaseChange_comp_inv_assoc`: the isomorphisms of iterated base
  change of étale spaces are associative.
* `AlgebraicGeometry.Space.spacesBaseChange_pushforward_compTypeU_assoc`: the isomorphisms of
  iterated direct images of sheaves on étale spaces are associative.
* `AlgebraicGeometry.Space.smallToposMorphismTypeU_comp_assoc`: the isomorphisms of iterated direct
  images of sheaves on the small étale sites are associative.
* `AlgebraicGeometry.Space.pushforwardModulesCompAt_assoc`: the isomorphisms
  `pushforwardModulesCompAt` are associative.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.RingedToposModules (hom_ext_moduleSheafFunctor
  moduleSheafFunctor_map_ofSheafHom)

namespace CategoryTheory

universe v₀ v₁ v₂ v₃ w₀ w₁ w₂ w₃ u₀ u₁ u₂ u₃ t₀ t₁ t₂ t₃

variable {A₀ : Type u₀} {A₁ : Type u₁} {A₂ : Type u₂} {A₃ : Type u₃}
  [Category.{v₀} A₀] [Category.{v₁} A₁] [Category.{v₂} A₂] [Category.{v₃} A₃]

namespace Equivalence

variable {B₀ : Type t₀} {B₁ : Type t₁} {B₂ : Type t₂} {B₃ : Type t₃}
  [Category.{w₀} B₀] [Category.{w₁} B₁] [Category.{w₂} B₂] [Category.{w₃} B₃]
  (e₀ : A₀ ≌ B₀) (e₁ : A₁ ≌ B₁) (e₂ : A₂ ≌ B₂) (e₃ : A₃ ≌ B₃)

/-- The isomorphism of a composition of functors, conjugated by equivalences. -/
def transportCompApp {p : A₀ ⥤ A₁} {q : A₁ ⥤ A₂} {pq : A₀ ⥤ A₂} (P : p ⋙ q ≅ pq) (M : B₀) :=
  e₂.functor.map (q.map (e₁.unitIso.inv.app (p.obj (e₀.inverse.obj M)))) ≫
    e₂.functor.map (P.hom.app (e₀.inverse.obj M))

/-- The equality of `transportCompApp_assoc` before the last equivalence. -/
private theorem transportCompApp_assoc_aux {p : A₀ ⥤ A₁} {q : A₁ ⥤ A₂} {r : A₂ ⥤ A₃}
    {pq : A₀ ⥤ A₂} {qr : A₁ ⥤ A₃} {pqr : A₀ ⥤ A₃} (P : p ⋙ q ≅ pq) (Q : q ⋙ r ≅ qr)
    (PQ : pq ⋙ r ≅ pqr) (QR : p ⋙ qr ≅ pqr)
    (hcoc : ∀ N, r.map (P.hom.app N) ≫ PQ.hom.app N = Q.hom.app (p.obj N) ≫ QR.hom.app N)
    (N : A₀) :
    r.map (e₂.inverse.map (e₂.functor.map (q.map (e₁.unitIso.inv.app (p.obj N))) ≫
          e₂.functor.map (P.hom.app N))) ≫
        (r.map (e₂.unitIso.inv.app (pq.obj N)) ≫ PQ.hom.app N) =
      (r.map (e₂.unitIso.inv.app (q.obj (e₁.inverse.obj (e₁.functor.obj (p.obj N))))) ≫
          Q.hom.app (e₁.inverse.obj (e₁.functor.obj (p.obj N)))) ≫
        (qr.map (e₁.unitIso.inv.app (p.obj N)) ≫ QR.hom.app N) := by
  have hnat := e₂.unitIso.inv.naturality
    (q.map (e₁.unitIso.inv.app (p.obj N)) ≫ P.hom.app N)
  have hQ := Q.hom.naturality (e₁.unitIso.inv.app (p.obj N))
  simp only [Functor.comp_map, Functor.id_map, Functor.id_obj, Functor.comp_obj] at hnat hQ
  rw [← Functor.map_comp e₂.functor, ← Category.assoc, ← Functor.map_comp r, hnat,
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hcoc N,
    reassoc_of% hQ, Category.assoc]

/-- Conjugation by equivalences preserves the associativity of isomorphisms of compositions. -/
theorem transportCompApp_assoc {p : A₀ ⥤ A₁} {q : A₁ ⥤ A₂} {r : A₂ ⥤ A₃} {pq : A₀ ⥤ A₂}
    {qr : A₁ ⥤ A₃} {pqr : A₀ ⥤ A₃} (P : p ⋙ q ≅ pq) (Q : q ⋙ r ≅ qr) (PQ : pq ⋙ r ≅ pqr)
    (QR : p ⋙ qr ≅ pqr)
    (hcoc : ∀ N, r.map (P.hom.app N) ≫ PQ.hom.app N = Q.hom.app (p.obj N) ≫ QR.hom.app N)
    (M : B₀) :
    (e₂.inverse ⋙ r ⋙ e₃.functor).map (transportCompApp e₀ e₁ e₂ P M) ≫
        transportCompApp e₀ e₂ e₃ PQ M =
      transportCompApp e₁ e₂ e₃ Q ((e₀.inverse ⋙ p ⋙ e₁.functor).obj M) ≫
        transportCompApp e₀ e₁ e₃ QR M := by
  have h := congrArg (fun x ↦ e₃.functor.map x)
    (transportCompApp_assoc_aux e₁ e₂ P Q PQ QR hcoc (e₀.inverse.obj M))
  simp only [Functor.map_comp] at h
  simpa only [transportCompApp, Functor.comp_map, Functor.comp_obj, Functor.map_comp,
    Category.assoc] using h

end Equivalence

end CategoryTheory

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V W X Y Z : AlgebraicSpaces B S hS}

/-! ### The cocycle law on the spaces-étale sites -/

/-- The isomorphisms of iterated base change are associative. -/
private theorem pullbackComp_hom_assoc_app (f : V ⟶ W) (g : W ⟶ X) (h : X ⟶ Y) (U : Over Y) :
    (Over.pullbackComp (f ≫ g) h).hom.app U ≫
        (Over.pullbackComp f g).hom.app ((Over.pullback h).obj U) =
      (Over.pullbackComp f (g ≫ h)).hom.app U ≫
        (Over.pullback f).map ((Over.pullbackComp g h).hom.app U) := by
  have hcongr : (Over.pullbackCongr' (Category.assoc f g h)).hom = 𝟙 _ := by
    rw [Over.pullbackCongr']
    exact CategoryTheory.conjugateEquiv_id (Over.mapPullbackAdj (f ≫ g ≫ h))
  have key := Over.pullbackComp_assoc' f g h
  rw [hcongr, Category.id_comp] at key
  have hU := congrArg (fun τ ↦ NatTrans.app τ U) key
  simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Category.comp_id] using hU

/-- The isomorphisms of iterated base change of étale spaces are associative. -/
@[stacks 03G2 "part (2), associativity of the composition isomorphism"]
theorem spacesBaseChange_comp_inv_assoc (f : V ⟶ W) (g : W ⟶ X) (h : X ⟶ Y)
    (U : SpacesEtale B S hS Y) :
    (spacesBaseChangeComp B S hS (f ≫ g) h).inv.app U ≫
        (spacesBaseChangeComp B S hS f g).inv.app
          ((spacesBaseChange B S hS h).functor.obj U) =
      (spacesBaseChangeComp B S hS f (g ≫ h)).inv.app U ≫
        (spacesBaseChange B S hS f).functor.map
          ((spacesBaseChangeComp B S hS g h).inv.app U) := by
  refine ObjectProperty.hom_ext _ ?_
  simpa [spacesBaseChangeComp, spacesBaseChange, SpacesEtale.inclusion, IsEtaleOver] using
    pullbackComp_hom_assoc_app B S hS f g h ((SpacesEtale.inclusion B S hS Y).obj U)

/-- The isomorphisms of iterated direct images of sheaves on étale spaces are associative. -/
theorem spacesBaseChange_pushforward_compTypeU_assoc (f : V ⟶ W) (g : W ⟶ X) (h : X ⟶ Y)
    (M : Sheaf (SpacesEtale.topology B S hS V) (Type u)) :
    ((spacesBaseChange B S hS h).functor.sheafPushforwardContinuous (Type u)
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)).map
        ((spacesBaseChangePushforwardCompTypeU B S hS f g).hom.app M) ≫
        (spacesBaseChangePushforwardCompTypeU B S hS (f ≫ g) h).hom.app M =
      (spacesBaseChangePushforwardCompTypeU B S hS g h).hom.app
          (((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
            (SpacesEtale.topology B S hS W) (SpacesEtale.topology B S hS V)).obj M) ≫
        (spacesBaseChangePushforwardCompTypeU B S hS f (g ≫ h)).hom.app M := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    spacesBaseChangePushforwardCompTypeU,
    Functor.sheafPushforwardContinuous_map_hom_app,
    Functor.sheafPushforwardContinuousComp'_hom_app_hom_app,
    Functor.sheafPushforwardContinuous_obj_obj_map]
  have hs := congrArg (fun q ↦ M.obj.map q.op)
    (spacesBaseChange_comp_inv_assoc B S hS f g h U.unop)
  simp only [op_comp, Functor.map_comp] at hs
  exact hs

/-- The isomorphisms of iterated direct images of sheaves on the small étale sites are associative.
-/
@[stacks 03G2 "part (3), associativity of the composition isomorphism"]
theorem smallToposMorphismTypeU_comp_assoc (f : V ⟶ W) (g : W ⟶ X) (h : X ⟶ Y)
    (M : Sheaf (SmallEtale.topology B S hS V.1) (Type u)) :
    (smallToposMorphismTypeU B S hS h).pushforward.map
          ((smallToposMorphismTypeUComp B S hS f g).hom.app M) ≫
        (smallToposMorphismTypeUComp B S hS (f ≫ g) h).hom.app M =
      (smallToposMorphismTypeUComp B S hS g h).hom.app
          ((smallToposMorphismTypeU B S hS f).pushforward.obj M) ≫
        (smallToposMorphismTypeUComp B S hS f (g ≫ h)).hom.app M :=
  Equivalence.transportCompApp_assoc (smallEtaleToposEquivTypeU B S hS V)
    (smallEtaleToposEquivTypeU B S hS W) (smallEtaleToposEquivTypeU B S hS X)
    (smallEtaleToposEquivTypeU B S hS Y)
    (spacesBaseChangePushforwardCompTypeU B S hS f g)
    (spacesBaseChangePushforwardCompTypeU B S hS g h)
    (spacesBaseChangePushforwardCompTypeU B S hS (f ≫ g) h)
    (spacesBaseChangePushforwardCompTypeU B S hS f (g ≫ h))
    (spacesBaseChange_pushforward_compTypeU_assoc B S hS f g h) M

/-! ### The cocycle law for the direct image of modules -/

/-- The isomorphism `g_* f_* ≅ (f ≫ g)_*` of direct images of modules for the morphisms of ringed
topoi. -/
def pushforwardModulesCompAt (f : X ⟶ Y) (g : Y ⟶ Z) :
    (smallEtaleRingedToposHom B S hS f).pushforwardModules ⋙
        (smallEtaleRingedToposHom B S hS g).pushforwardModules ≅
      (smallEtaleRingedToposHom B S hS (f ≫ g)).pushforwardModules :=
  (RingedToposHom.pushforwardModulesCompIso (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g)).symm ≪≫
    pushforwardModulesCompTransport B S hS f g

/-- The isomorphisms `pushforwardModulesCompAt` are associative. -/
theorem pushforwardModulesCompAt_assoc (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z)
    (M : Modules.{u, u} B S hS W.1 W.2) :
    (smallEtaleRingedToposHom B S hS h).pushforwardModules.map
          ((pushforwardModulesCompAt B S hS f g).hom.app M) ≫
        (pushforwardModulesCompAt B S hS (f ≫ g) h).hom.app M =
      (pushforwardModulesCompAt B S hS g h).hom.app
          ((smallEtaleRingedToposHom B S hS f).pushforwardModules.obj M) ≫
        (pushforwardModulesCompAt B S hS f (g ≫ h)).hom.app M := by
  refine hom_ext_moduleSheafFunctor
    (R := (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O)) ?_
  simp only [pushforwardModulesCompAt, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    pushforwardModulesCompTransport, RingedToposHom.pushforwardModulesIsoOfNatIso,
    NatIso.ofComponents_hom_app, RingedToposHom.pushforwardModulesIsoAppOfNatIso,
    RingedToposHom.pushforwardModulesCompIso, NatIso.ofComponents_inv_app,
    RingedToposHom.pushforwardModulesCompIsoApp]
  exact smallToposMorphismTypeU_comp_assoc B S hS f g h
    ((Sheaf.moduleSheafFunctor
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O))).obj M)

end AlgebraicGeometry.Space

end
