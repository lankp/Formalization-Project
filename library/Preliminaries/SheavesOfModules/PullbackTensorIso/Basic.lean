/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackTensorIso/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.SheavesOnSpaces.ModuleSkyscraper.PullbackStalk

/-!
# Inverse images of sections and of their germs

## Main results

* `DCAG.PullbackTensorIso.comparison_val_app_pullbackUnit`: the value of `comparison` at the inverse
  image of a section.
* `DCAG.PullbackTensorIso.pullbackStalkIso_inv_app_unit`: the isomorphism of the stalk of an inverse
  image with the extension of scalars of the stalk sends `1 ⊗ a_{f x}` to the germ of `f^* a`.
* `DCAG.PullbackTensorIso.ringedSpacePullbackStalkIso_inv_app_unit`: the statement of
  `pullbackStalkIso_inv_app_unit` for a morphism of ringed spaces.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public section

attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf TopCat.Sheaf
  AlgebraicGeometry.SheafedSpace.sheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace DCAG.PullbackTensorIso

open RingedSpaceModuleAdjunction PresheafOfModules CategoryTheory.Sheaf DCAG.RingedSpace

/-! ### The comparison on sections -/

section Comparison

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (A B : SheafOfModules.{u} (structureRingSheaf Y))

/-- The value of `comparison` at the inverse image of a section. -/
lemma comparison_val_app_pullbackUnit (V : Opens Y.carrier)
    (t : (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).obj A).obj B).val.obj
      (op V)) :
    Hom.app (comparison f A B).val (op ((opensMap f).obj V))
        (pullbackUnit f
          (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).obj A).obj B)
          (op V) t) =
      Hom.app ((pullbackAdjunction f).homEquiv
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).obj A).obj B)
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
          ((pullbackFunctor f).obj A)).obj ((pullbackFunctor f).obj B))
        (comparison f A B)).val (op V) t :=
  (homEquiv_val_app f
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf).obj A).obj B)
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf).obj
      ((pullbackFunctor f).obj A)).obj ((pullbackFunctor f).obj B))
    (comparison f A B) (op V) t).symm

/-- The inverse image of a module as a module over `structureSheafRing X`. -/
noncomputable abbrev pullbackSheaf (A : SheafOfModules.{u} (structureRingSheaf Y)) :
    SheafOfModules.{u} (structureSheafRing X) :=
  (pullbackFunctor f).obj A

end Comparison

/-! ### The stalk of a pullback, on elements -/

section StalkOfPullback

open DCAG.ModuleSkyscraper

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  (OX : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  (OY : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) RingCat.{u})
  (φ : OY ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj OX)
  (x : X)
  {L : ModuleCat.{u} (Stalk OY (f x)) ⥤ ModuleCat.{u} (Stalk OX x)}
  (adjL : L ⊣ ModuleCat.restrictScalars (stalkRingMap f OX OY φ x).hom)

/-- The isomorphism of the stalk of an inverse image with the extension of scalars of the stalk
sends `1 ⊗ a_{f x}` to the germ of `f^* a`. -/
lemma pullbackStalkIso_inv_app_unit (A : SheafOfModules.{u} OY) (V : Opens Y) (hV : f x ∈ V)
    (a : A.val.obj (op V)) :
    ((pullbackStalkIsoOfAdjunction f OX OY φ x adjL).inv.app A).hom
        (adjL.unit.app (stalkMod OY (f x) A) (modGerm OY (f x) A V hV a)) =
      modGerm OX x ((SheafOfModules.pullback φ).obj A) ((Opens.map f).obj V) hV
        (((SheafOfModules.pullbackPushforwardAdjunction.{u} φ).unit.app A).val.app (op V) a) := by
  have h := unit_conjugateEquiv_symm
    ((SheafOfModules.pullbackPushforwardAdjunction.{u} φ).comp (adjunction OX x))
    ((adjunction OY (f x)).comp adjL) (pushforwardSkyscraperIso f OX OY φ x).hom A
  have h2 := congrArg
    (fun ψ : A ⟶ ((ModuleCat.restrictScalars (stalkRingMap f OX OY φ x).hom ⋙
        functor OY (f x)).obj
          ((SheafOfModules.pullback.{u} φ ⋙
            AlgebraicGeometry.SheafOfModules.stalkFunctor OX x).obj A)) =>
      PresheafOfModules.Hom.app ψ.val (op V) a) h
  exact (congrFun h2 ⟨hV⟩).symm

end StalkOfPullback

section RingedSpaceStalkOfPullback

open DCAG.ModuleSkyscraper

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (x : X.carrier)
  {L : ModuleCat.{u} (Stalk (structureSheafRing Y) (f.hom.base x)) ⥤
    ModuleCat.{u} (Stalk (structureSheafRing X) x)}
  (adjL : L ⊣ ModuleCat.restrictScalars (ringedSpaceStalkRingMap f x).hom)

/-- The statement of `pullbackStalkIso_inv_app_unit` for a morphism of ringed spaces. -/
lemma ringedSpacePullbackStalkIso_inv_app_unit
    (A : SheafOfModules.{u} (structureRingSheaf Y)) (V : Opens Y.carrier)
    (hV : f.hom.base x ∈ V) (a : A.val.obj (op V)) :
    ((ringedSpacePullbackStalkIso f x adjL).inv.app A).hom
        (adjL.unit.app (stalkMod (structureSheafRing Y) (f.hom.base x) A)
          (modGerm (structureSheafRing Y) (f.hom.base x) A V hV a)) =
      modGerm (structureSheafRing X) x ((pullbackFunctor f).obj A) ((opensMap f).obj V) hV
        (pullbackUnit f A (op V) a) :=
  pullbackStalkIso_inv_app_unit f.hom.base (structureSheafRing X) (structureSheafRing Y)
    (structureSheafHom f) x adjL A V hV a

end RingedSpaceStalkOfPullback

end DCAG.PullbackTensorIso
