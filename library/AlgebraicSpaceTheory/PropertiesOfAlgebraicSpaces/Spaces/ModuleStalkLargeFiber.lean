/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleStalkLargeFiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.Categories.Functor.Bifunctor
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.Topology.Sheaves.Sheafify
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkGerm
public import Preliminaries.ModulesOnSites.Sheaf.FlatStalk
public import Preliminaries.SitesAndSheaves.Point.OpensPointModuleFiberStalk

/-!
# The stalk of a sheaf of modules at a point of a site

The stalk `DCAG.moduleStalkLarge` of a sheaf of modules at a point of a site allows the modules to
lie in another universe than the rings. When the universes agree, it is `DCAG.moduleStalk`. At a
point of a topological space it is the stalk of the underlying presheaf of abelian groups.

## Main definitions

* `DCAG.moduleStalkLargeFiberIso`: the two stalks at a point of a site are isomorphic modules.
* `TopologicalSpace.Opens.moduleStalkLargeStalkIso`: the stalk at a point of a topological space is
  the usual stalk.

## Main results

* `DCAG.moduleStalkLargeFiberAddEquiv_germ`: the isomorphism carries germs to germs.
* `DCAG.moduleStalkLargeFiberAddEquiv_smul`: the isomorphism is semilinear over the isomorphism of
  the stalks of the rings.

## References

* [Stacks Project, Tag 00Y3](https://stacks.math.columbia.edu/tag/00Y3)
* [Stacks Project, Tag 04EH](https://stacks.math.columbia.edu/tag/04EH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u v t

attribute [local instance] FinallySmall.preservesColimitsOfShape_of_isFiltered

namespace DCAG

variable {C : Type t} [Category.{v} C] {J : GrothendieckTopology C} (p : J.Point.{u})

/-- Two neighbourhoods of a point of a site have a common refinement. -/
private theorem exists_common_neighborhood_pair {U V : C} (x : p.fiber.obj U)
    (y : p.fiber.obj V) :
    ∃ (W : C) (w : p.fiber.obj W) (f : W ⟶ U) (g : W ⟶ V),
      p.fiber.map f w = x ∧ p.fiber.map g w = y := by
  obtain ⟨W, w, f, g, hf, hg⟩ := exists_common_neighborhood₂ p (fun _ : Unit ↦ U)
    (fun _ : Unit ↦ V) (fun _ ↦ x) (fun _ ↦ y)
  exact ⟨W, w, f (), g (), hf (), hg ()⟩

variable [LocallySmall.{u} C] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  (O : Sheaf J CommRingCat.{u}) (F : SheafOfModules.{u} (commRingSheafToRingSheaf O))

/-- The isomorphism of abelian groups between the stalk `DCAG.moduleStalkLarge` and the stalk of the
underlying presheaf of modules. -/
def moduleStalkLargeFiberAddEquiv :
    moduleStalkLarge.{u} p O F ≃+
      (presheafModuleFiber p (commRingSheafToRingSheaf O).obj).obj F.val :=
  ((moduleStalkLargeFinalIso.{u} p O F).addCommGroupIsoToAddEquiv.trans
    (((p.presheafFiberCompIso AddCommGrpCat.uliftFunctor.{u}).app
      F.val.presheaf).addCommGroupIsoToAddEquiv)).trans AddEquiv.ulift

/-- The isomorphism of the two stalks carries the germ of a section to the germ of the same section.
-/
theorem moduleStalkLargeFiberAddEquiv_germ (U : C) (x : p.fiber.obj U) (s : F.val.obj (op U)) :
    moduleStalkLargeFiberAddEquiv p O F (moduleStalkLargeGerm p O F U x s) =
      toPresheafModuleFiber p F.val U x s := by
  rw [moduleStalkLargeGerm_apply]
  change AddEquiv.ulift
    ((p.presheafFiberCompIso AddCommGrpCat.uliftFunctor.{u}).hom.app F.val.presheaf
      ((moduleStalkLargeFinalIso.{u} p O F).hom
        ((moduleStalkLargeFinalIso.{u} p O F).inv
          (p.toPresheafFiber U x (liftedSectionPresheaf.{u} O F) (ULift.up s))))) = _
  refine Eq.trans (congrArg (fun z ↦ AddEquiv.ulift
      ((p.presheafFiberCompIso AddCommGrpCat.uliftFunctor.{u}).hom.app F.val.presheaf z))
    (ConcreteCategory.congr_hom (moduleStalkLargeFinalIso.{u} p O F).inv_hom_id
      (p.toPresheafFiber U x (liftedSectionPresheaf.{u} O F) (ULift.up s)))) ?_
  exact congrArg AddEquiv.ulift (ConcreteCategory.congr_hom
    (p.toPresheafFiber_presheafFiberCompIso_hom_app (F := AddCommGrpCat.uliftFunctor.{u})
      U x F.val.presheaf) (ULift.up s))

/-- The isomorphism between the stalk of $𝒪$ as a sheaf of rings and as a sheaf of commutative rings
carries the germ of a function to the germ of the same function. -/
theorem commRingSheafFiberIso_inv_toPresheafFiber (U : C) (x : p.fiber.obj U)
    (a : (commRingSheafToRingSheaf O).obj.obj (op U)) :
    (commRingSheafFiberIso p O).inv (p.toPresheafFiber U x O.obj a) =
      p.toPresheafFiber U x (commRingSheafToRingSheaf O).obj a := by
  refine Eq.trans (congrArg (fun z ↦ (commRingSheafFiberIso p O).inv z)
    (ConcreteCategory.congr_hom
      (p.toPresheafFiber_presheafFiberCompIso_hom_app
        (F := forget₂ CommRingCat.{u} RingCat.{u}) U x O.obj) a).symm) ?_
  exact ConcreteCategory.congr_hom (commRingSheafFiberIso p O).hom_inv_id
    (p.toPresheafFiber U x (commRingSheafToRingSheaf O).obj a)

/-- The isomorphism of the two stalks is semilinear over the isomorphism of the stalks of the rings.
-/
theorem moduleStalkLargeFiberAddEquiv_smul
    (r : (p.presheafFiber (A := CommRingCat.{u})).obj O.obj) (z : moduleStalkLarge.{u} p O F) :
    moduleStalkLargeFiberAddEquiv p O F (r • z) =
      (commRingSheafFiberIso p O).inv r • moduleStalkLargeFiberAddEquiv p O F z := by
  obtain ⟨U, x, a, ha⟩ := p.toPresheafFiber_jointly_surjective (P := O.obj) r
  obtain ⟨V, y, b, hb⟩ := moduleStalkLargeGerm_jointly_surjective p O F z
  obtain ⟨W, t, f, g, hfx, hgy⟩ := exists_common_neighborhood_pair p x y
  obtain ⟨a', hr⟩ : ∃ a' : (commRingSheafToRingSheaf O).obj.obj (op W),
      p.toPresheafFiber W t O.obj a' = r :=
    ⟨O.obj.map f.op a, ((p.toPresheafFiber_w_apply f t O.obj a).trans
      (congrArg (fun c ↦ p.toPresheafFiber U c O.obj a) hfx)).trans ha⟩
  obtain ⟨b', hm⟩ : ∃ b' : F.val.obj (op W), moduleStalkLargeGerm p O F W t b' = z :=
    ⟨F.val.map g.op b, ((moduleStalkLargeGerm_w p O F g t b).trans
      (congrArg (fun c ↦ moduleStalkLargeGerm p O F V c b) hgy)).trans hb⟩
  rw [← hr, ← hm, ← moduleStalkLargeGerm_smul, moduleStalkLargeFiberAddEquiv_germ,
    moduleStalkLargeFiberAddEquiv_germ, commRingSheafFiberIso_inv_toPresheafFiber,
    toPresheafModuleFiber_smul]

/-- The morphism from `DCAG.moduleStalkLarge` to `DCAG.moduleStalk`, linear over the stalk of $𝒪$.
-/
def moduleStalkLargeFiberHom : moduleStalkLarge.{u} p O F ⟶ moduleStalk p O F :=
  ConcreteCategory.ofHom
    (C := ModuleCat.{u} ((p.presheafFiber (A := CommRingCat.{u})).obj O.obj))
    { toFun := fun z ↦ moduleStalkLargeFiberAddEquiv p O F z
      map_add' := fun z z' ↦ map_add (moduleStalkLargeFiberAddEquiv p O F) z z'
      map_smul' := fun r z ↦ moduleStalkLargeFiberAddEquiv_smul p O F r z }

/-- The morphism `DCAG.moduleStalkLargeFiberHom` is an isomorphism. -/
instance isIso_moduleStalkLargeFiberHom : IsIso (moduleStalkLargeFiberHom p O F) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (moduleStalkLargeFiberAddEquiv p O F).bijective

/-- The two stalks of a sheaf of modules at a point of a site are isomorphic modules over the stalk
of $𝒪$. -/
def moduleStalkLargeFiberIso : moduleStalkLarge.{u} p O F ≅ moduleStalk p O F :=
  asIso (moduleStalkLargeFiberHom p O F)

end DCAG

namespace Opens

variable {Z : TopCat.{u}} (x : Z)
  (O : CategoryTheory.Sheaf (Opens.grothendieckTopology Z) CommRingCat.{u})

/-- Let $x$ be a point of a topological space. The map from the stalk at $x$ of the sheaf of rings
of $𝒪$ to the fibre of $𝒪$ at the point $x$ of the site of opens is the isomorphism of the two
stalks. -/
theorem commRingFiberStalkHom_pointFiberStalkIso_inv
    [(Opens.grothendieckTopology Z).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (c : TopCat.Presheaf.stalk (C := CommRingCat.{u}) O.obj x) :
    commRingFiberStalkHom x O ((pointFiberStalkIso x O.obj).inv c) =
      (SemilinearStalk.commStalkIso O.obj x).inv c := by
  refine ((ConcreteCategory.congr_hom (SemilinearStalk.commStalkIso O.obj x).hom_inv_id
    (commRingFiberStalkHom x O ((pointFiberStalkIso x O.obj).inv c))).symm.trans ?_)
  refine congrArg (SemilinearStalk.commStalkIso O.obj x).inv ?_
  refine (ConcreteCategory.congr_hom (commRingFiberStalkHom_comp_commStalkIso x O)
    ((pointFiberStalkIso x O.obj).inv c)).trans ?_
  exact ConcreteCategory.congr_hom (pointFiberStalkIso x O.obj).inv_hom_id c

variable [(Opens.grothendieckTopology Z).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  (F : _root_.SheafOfModules.{u}
    (DCAG.commRingSheafToRingSheaf (J := Opens.grothendieckTopology Z) O))

/-- The stalk of a sheaf of modules at the point $x$ of the site of opens is the stalk at $x$ of its
presheaf of abelian groups, as a module over the stalk of $𝒪$. -/
def moduleStalkLargeStalkIso :
    DCAG.moduleStalkLarge.{u} (pointGrothendieckTopology x) O F ≅
      (ModuleCat.restrictScalars.{u} (commRingFiberStalkHom x O).hom).obj
        ((AlgebraicGeometry.SheafOfModules.stalkFunctor
          (DCAG.commRingSheafToRingSheaf O) x).obj F) :=
  DCAG.moduleStalkLargeFiberIso (pointGrothendieckTopology x) O F ≪≫
    (moduleFiberStalkFunctorIsoOfCommRing x O).app F

end Opens

end
