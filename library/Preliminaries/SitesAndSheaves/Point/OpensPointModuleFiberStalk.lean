/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Point/OpensPointModuleFiberStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SitesAndSheaves.Point.OpensPointFiberStalk

/-!
# Stalks of sheaves of modules as fibres at points of the site of open sets

Let `x` be a point of a topological space `X` and `O` a sheaf of rings on `X`. The fibre of a
sheaf of `O`-modules at the point of the site of open sets given by `x` is its stalk at `x`, as a
module over the fibre of `O`.

## Main definitions

* `Opens.moduleFiberStalkIso`, `Opens.moduleFiberStalkFunctorIso`: this isomorphism, and the same
  as an isomorphism of functors.
* `Opens.moduleFiberStalkFunctorIsoOfCommRing`: the same for a sheaf of commutative rings.

## Main results

* `Opens.pointFiberStalkHom_smul`: the morphism from the fibre to the stalk is semilinear.
* `Opens.commRingFiberStalkHom_comp_commStalkIso`: for a sheaf of commutative rings the morphism
  of the fibre of `O` to its stalk is the one of `Opens.pointFiberStalkHom`.

## References

* [Stacks Project, Tag 00Y3](https://stacks.math.columbia.edu/tag/00Y3)
* [Stacks Project, Tag 04EH](https://stacks.math.columbia.edu/tag/04EH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace Opens

variable {X : TopCat.{u}} (x : X)
  (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The morphism from the fibre to the stalk of a presheaf of rings sends the germ of a section to
its germ. -/
theorem pointFiberStalkHom_toPresheafFiber (F : X.Presheaf RingCat.{u}) (U : Opens X)
    (hU : (pointGrothendieckTopology x).fiber.obj U) (a : F.obj (op U)) :
    pointFiberStalkHom x F ((pointGrothendieckTopology x).toPresheafFiber U hU F a) =
      TopCat.Presheaf.germ F U x hU.down.down a :=
  congrArg (fun φ ↦ (ConcreteCategory.hom φ) a)
    (toPresheafFiber_pointFiberStalkHom x F U hU)

/-- The morphism from the fibre to the stalk of a presheaf of modules sends the germ of a section to
its germ. -/
theorem pointFiberStalkHom_toPresheafModuleFiber (M : PresheafOfModules.{u} O.obj) (U : Opens X)
    (hU : (pointGrothendieckTopology x).fiber.obj U) (s : M.obj (op U)) :
    pointFiberStalkHom x M.presheaf
        (DCAG.toPresheafModuleFiber (pointGrothendieckTopology x) M U hU s) =
      TopCat.Presheaf.germ M.presheaf U x hU.down.down s :=
  congrArg (fun φ ↦ (ConcreteCategory.hom φ) s)
    (toPresheafFiber_pointFiberStalkHom x M.presheaf U hU)

/-- The morphism from the fibre to the stalk is compatible with the products of germs of functions
and sections. -/
theorem pointFiberStalkHom_toPresheafFiber_smul (M : PresheafOfModules.{u} O.obj) (W : Opens X)
    (hW : (pointGrothendieckTopology x).fiber.obj W) (a : O.obj.obj (op W)) (s : M.obj (op W)) :
    pointFiberStalkHom x M.presheaf
        ((pointGrothendieckTopology x).toPresheafFiber W hW O.obj a •
          DCAG.toPresheafModuleFiber (pointGrothendieckTopology x) M W hW s) =
      pointFiberStalkHom x O.obj ((pointGrothendieckTopology x).toPresheafFiber W hW O.obj a) •
        pointFiberStalkHom x M.presheaf
          (DCAG.toPresheafModuleFiber (pointGrothendieckTopology x) M W hW s) := by
  rw [← DCAG.toPresheafModuleFiber_smul (pointGrothendieckTopology x) M W hW a s,
    pointFiberStalkHom_toPresheafModuleFiber, pointFiberStalkHom_toPresheafModuleFiber,
    pointFiberStalkHom_toPresheafFiber]
  exact PresheafOfModules.germ_ringCat_smul M x W hW.down.down a s

/-- The morphism from the fibre to the stalk of a presheaf of modules is semilinear over the one of
the presheaf of rings. -/
theorem pointFiberStalkHom_smul (M : PresheafOfModules.{u} O.obj)
    (r : ((pointGrothendieckTopology x).presheafFiber (A := RingCat.{u})).obj O.obj)
    (m : (DCAG.presheafModuleFiber (pointGrothendieckTopology x) O.obj).obj M) :
    pointFiberStalkHom x M.presheaf (r • m) =
      pointFiberStalkHom x O.obj r • pointFiberStalkHom x M.presheaf m := by
  obtain ⟨U, hU, a, ha⟩ :=
    (pointGrothendieckTopology x).toPresheafFiber_jointly_surjective (P := O.obj) r
  obtain ⟨V, hV, s, hs⟩ :=
    DCAG.toPresheafModuleFiber_jointly_surjective (pointGrothendieckTopology x) M m
  have hW : (pointGrothendieckTopology x).fiber.obj (U ⊓ V) :=
    ⟨⟨⟨hU.down.down, hV.down.down⟩⟩⟩
  have ha' : (pointGrothendieckTopology x).toPresheafFiber (U ⊓ V) hW O.obj
      (O.obj.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a) = r :=
    ((pointGrothendieckTopology x).toPresheafFiber_w_apply _ hW O.obj a).trans ha
  have hs' : DCAG.toPresheafModuleFiber (pointGrothendieckTopology x) M (U ⊓ V) hW
      (M.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op s) = m :=
    (DCAG.toPresheafModuleFiber_w (pointGrothendieckTopology x) M _ hW s).symm.trans hs
  rw [← ha', ← hs']
  exact pointFiberStalkHom_toPresheafFiber_smul x O M _ hW _ _

/-- The morphism from the fibre of a sheaf of modules at the point of `x` to its stalk at `x`, as a
morphism of modules over the fibre of `O`. -/
def moduleFiberStalkHom (M : _root_.SheafOfModules.{u} O) :
    (DCAG.sheafModuleFiber (pointGrothendieckTopology x) O).obj M ⟶
      (ModuleCat.restrictScalars.{u} (pointFiberStalkHom x O.obj).hom).obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).obj M) :=
  ConcreteCategory.ofHom
    (C := ModuleCat.{u}
      (((pointGrothendieckTopology x).presheafFiber (A := RingCat.{u})).obj O.obj))
    { toFun := fun m ↦ pointFiberStalkHom x M.val.presheaf m
      map_add' := fun m m' ↦ map_add _ m m'
      map_smul' := fun r m ↦ pointFiberStalkHom_smul x O M.val r m }

/-- The morphism of abelian groups of `moduleFiberStalkHom` is `pointFiberStalkHom`. -/
theorem forget₂_map_moduleFiberStalkHom (M : _root_.SheafOfModules.{u} O) :
    (forget₂ (ModuleCat.{u}
          (((pointGrothendieckTopology x).presheafFiber (A := RingCat.{u})).obj O.obj))
        AddCommGrpCat.{u}).map (moduleFiberStalkHom x O M) =
      pointFiberStalkHom x M.val.presheaf :=
  rfl

/-- The morphism from the fibre of a sheaf of modules to its stalk is an isomorphism. -/
instance isIso_moduleFiberStalkHom (M : _root_.SheafOfModules.{u} O) :
    IsIso (moduleFiberStalkHom x O M) := by
  rw [← isIso_iff_of_reflects_iso _ (forget₂ (ModuleCat.{u}
      (((pointGrothendieckTopology x).presheafFiber (A := RingCat.{u})).obj O.obj))
      AddCommGrpCat.{u}), forget₂_map_moduleFiberStalkHom]
  exact (pointFiberStalkIso x M.val.presheaf).isIso_hom

/-- The fibre of a sheaf of modules at the point of `x` is its stalk at `x`, as a module over the
fibre of `O`. -/
def moduleFiberStalkIso (M : _root_.SheafOfModules.{u} O) :
    (DCAG.sheafModuleFiber (pointGrothendieckTopology x) O).obj M ≅
      (ModuleCat.restrictScalars.{u} (pointFiberStalkHom x O.obj).hom).obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor O x).obj M) :=
  asIso (moduleFiberStalkHom x O M)

/-- The fibre of a morphism of sheaves of modules is, on abelian groups, the fibre of the morphism
of presheaves of abelian groups. -/
theorem forget₂_map_sheafModuleFiber_map {M N : _root_.SheafOfModules.{u} O} (f : M ⟶ N) :
    (forget₂ (ModuleCat.{u}
          (((pointGrothendieckTopology x).presheafFiber (A := RingCat.{u})).obj O.obj))
        AddCommGrpCat.{u}).map ((DCAG.sheafModuleFiber (pointGrothendieckTopology x) O).map f) =
      (pointGrothendieckTopology x).presheafFiber.map
        ((PresheafOfModules.toPresheaf O.obj).map f.val) :=
  rfl

/-- The fibre of a sheaf of modules at the point of `x` is its stalk at `x`, naturally in the sheaf.
-/
def moduleFiberStalkFunctorIso :
    DCAG.sheafModuleFiber (pointGrothendieckTopology x) O ≅
      AlgebraicGeometry.SheafOfModules.stalkFunctor O x ⋙
        ModuleCat.restrictScalars.{u} (pointFiberStalkHom x O.obj).hom :=
  NatIso.ofComponents (moduleFiberStalkIso x O) fun {M N} f ↦ by
    apply (forget₂ (ModuleCat.{u}
      (((pointGrothendieckTopology x).presheafFiber (A := RingCat.{u})).obj O.obj))
      AddCommGrpCat.{u}).map_injective
    simp only [Functor.map_comp, moduleFiberStalkIso, asIso_hom,
      forget₂_map_moduleFiberStalkHom, forget₂_map_sheafModuleFiber_map]
    exact pointFiberStalkIso_natural x ((PresheafOfModules.toPresheaf O.obj).map f.val)

/-- The isomorphism of the stalks of a presheaf of commutative rings in rings and in commutative
rings is compatible with germs. -/
theorem germ_commStalkIso_hom (F : X.Presheaf CommRingCat.{u}) (U : Opens X) (hx : x ∈ U) :
    TopCat.Presheaf.germ (C := RingCat.{u}) (F ⋙ forget₂ CommRingCat.{u} RingCat.{u}) U x hx ≫
        (SemilinearStalk.commStalkIso F x).hom =
      (forget₂ CommRingCat.{u} RingCat.{u}).map (F.germ U x hx) :=
  ι_preservesColimitIso_inv (forget₂ CommRingCat.{u} RingCat.{u})
    ((OpenNhds.inclusion x).op ⋙ F) (op ⟨U, hx⟩)

/-- The isomorphism of the stalks of a presheaf of commutative rings in rings and in commutative
rings is natural in the presheaf. -/
theorem ringStalkMap_comp_commStalkIso {F G : X.Presheaf CommRingCat.{u}} (φ : F ⟶ G) :
    SemilinearStalk.ringStalkMap
          (Functor.whiskerRight φ (forget₂ CommRingCat.{u} RingCat.{u})) x ≫
        (SemilinearStalk.commStalkIso G x).hom =
      (SemilinearStalk.commStalkIso F x).hom ≫
        (forget₂ CommRingCat.{u} RingCat.{u}).map
          ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ) := by
  refine TopCat.Presheaf.stalk_hom_ext _ fun U hU ↦ ?_
  have h1 : TopCat.Presheaf.germ (C := RingCat.{u})
        (F ⋙ forget₂ CommRingCat.{u} RingCat.{u}) U x hU ≫
      SemilinearStalk.ringStalkMap
        (Functor.whiskerRight φ (forget₂ CommRingCat.{u} RingCat.{u})) x =
      (forget₂ CommRingCat.{u} RingCat.{u}).map (φ.app (op U)) ≫
        TopCat.Presheaf.germ (C := RingCat.{u})
          (G ⋙ forget₂ CommRingCat.{u} RingCat.{u}) U x hU :=
    TopCat.Presheaf.stalkFunctor_map_germ U x hU _
  have h2 : F.germ U x hU ≫ (TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ =
      φ.app (op U) ≫ G.germ U x hU := TopCat.Presheaf.stalkFunctor_map_germ U x hU φ
  refine ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun t ↦ t ≫ (SemilinearStalk.commStalkIso G x).hom) h1).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun t ↦ (forget₂ CommRingCat.{u} RingCat.{u}).map (φ.app (op U)) ≫ t)
          (germ_commStalkIso_hom x G U hU))))).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact ((forget₂ CommRingCat.{u} RingCat.{u}).map_comp _ _).symm.trans
    (((congrArg (forget₂ CommRingCat.{u} RingCat.{u}).map h2.symm).trans
      ((forget₂ CommRingCat.{u} RingCat.{u}).map_comp _ _)).trans
      (congrArg (fun t ↦ t ≫ (forget₂ CommRingCat.{u} RingCat.{u}).map
        ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ))
        (germ_commStalkIso_hom x F U hU).symm))

/-- The morphism from the fibre to the stalk of a presheaf of commutative rings is the same in rings
and in commutative rings. -/
theorem pointFiberStalkHom_commStalkIso (F : X.Presheaf CommRingCat.{u}) :
    pointFiberStalkHom x (F ⋙ forget₂ CommRingCat.{u} RingCat.{u}) ≫
        (SemilinearStalk.commStalkIso F x).hom =
      (DCAG.commRingPresheafFiberIso (pointGrothendieckTopology x) F).hom ≫
        (forget₂ CommRingCat.{u} RingCat.{u}).map (pointFiberStalkHom x F) := by
  refine (pointGrothendieckTopology x).presheafFiber_hom_ext fun U hU ↦ ?_
  refine (toPresheafFiber_pointFiberStalkHom_assoc x _ U hU _).trans ?_
  refine (germ_commStalkIso_hom x F U hU.down.down).trans ?_
  refine (congrArg (forget₂ CommRingCat.{u} RingCat.{u}).map
    (toPresheafFiber_pointFiberStalkHom x F U hU).symm).trans ?_
  refine ((forget₂ CommRingCat.{u} RingCat.{u}).map_comp _ _).trans ?_
  exact (GrothendieckTopology.Point.toPresheafFiber_presheafFiberCompIso_hom_app_assoc
    (pointGrothendieckTopology x) (forget₂ CommRingCat.{u} RingCat.{u}) U hU F _).symm

section CommRing

variable (O : CategoryTheory.Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
  [(Opens.grothendieckTopology X).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]

/-- The morphism from the fibre at the point of `x` of a sheaf of commutative rings to its stalk at
`x` in rings. -/
def commRingFiberStalkHom :
    (forget₂ CommRingCat.{u} RingCat.{u}).obj
        (((pointGrothendieckTopology x).presheafFiber (A := CommRingCat.{u})).obj O.obj) ⟶
      TopCat.Presheaf.stalk (C := RingCat.{u}) (DCAG.commRingSheafToRingSheaf O).obj x :=
  (DCAG.commRingSheafFiberIso (pointGrothendieckTopology x) O).inv ≫
    pointFiberStalkHom x (DCAG.commRingSheafToRingSheaf O).obj

/-- The fibre at the point of `x` of a sheaf of modules over a sheaf of commutative rings is its
stalk at `x`, naturally in the sheaf. -/
def moduleFiberStalkFunctorIsoOfCommRing :
    DCAG.sheafModuleFiberOfCommRing (pointGrothendieckTopology x) O ≅
      AlgebraicGeometry.SheafOfModules.stalkFunctor (DCAG.commRingSheafToRingSheaf O) x ⋙
        ModuleCat.restrictScalars.{u} (commRingFiberStalkHom x O).hom :=
  Functor.isoWhiskerRight (moduleFiberStalkFunctorIso x (DCAG.commRingSheafToRingSheaf O))
      (ModuleCat.restrictScalars.{u}
        (DCAG.commRingSheafFiberIso (pointGrothendieckTopology x) O).inv.hom) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft
      (AlgebraicGeometry.SheafOfModules.stalkFunctor (DCAG.commRingSheafToRingSheaf O) x)
      (ModuleCat.restrictScalarsComp'.{u}
        (DCAG.commRingSheafFiberIso (pointGrothendieckTopology x) O).inv.hom
        (pointFiberStalkHom x (DCAG.commRingSheafToRingSheaf O).obj).hom
        (commRingFiberStalkHom x O).hom rfl).symm

/-- The morphism `commRingFiberStalkHom` is `pointFiberStalkHom` under the isomorphism of the stalks
in rings and in commutative rings. -/
theorem commRingFiberStalkHom_comp_commStalkIso :
    commRingFiberStalkHom x O ≫ (SemilinearStalk.commStalkIso O.obj x).hom =
      (forget₂ CommRingCat.{u} RingCat.{u}).map (pointFiberStalkHom x O.obj) :=
  calc commRingFiberStalkHom x O ≫ (SemilinearStalk.commStalkIso O.obj x).hom
      = (DCAG.commRingPresheafFiberIso (pointGrothendieckTopology x) O.obj).inv ≫
          (pointFiberStalkHom x (O.obj ⋙ forget₂ CommRingCat.{u} RingCat.{u}) ≫
            (SemilinearStalk.commStalkIso O.obj x).hom) := Category.assoc _ _ _
    _ = (DCAG.commRingPresheafFiberIso (pointGrothendieckTopology x) O.obj).inv ≫
          ((DCAG.commRingPresheafFiberIso (pointGrothendieckTopology x) O.obj).hom ≫
            (forget₂ CommRingCat.{u} RingCat.{u}).map (pointFiberStalkHom x O.obj)) :=
        congrArg _ (pointFiberStalkHom_commStalkIso x O.obj)
    _ = (forget₂ CommRingCat.{u} RingCat.{u}).map (pointFiberStalkHom x O.obj) :=
        (DCAG.commRingPresheafFiberIso (pointGrothendieckTopology x) O.obj).inv_hom_id_assoc _

end CommRing

end Opens
