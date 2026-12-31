/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Pullback/SheafStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.ReflectsIso
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The stalks of a pullback sheaf

Let `f : X ⟶ Y` be a continuous map, `G` a sheaf of sets on `Y` and `x` a point of `X`.

## Main definitions

* `stalkPullbackSheafIso`: the isomorphism `(f⁻¹G)_x ≅ G_{f(x)}`.

## Main results

* `stalkPullbackSheafIso_inv_germ`: its inverse sends the germ of a section of `G` to the germ of
  its pullback.

## References

* [Stacks Project, Tag 008H](https://stacks.math.columbia.edu/tag/008H)
-/

@[expose] public section

open CategoryTheory TopologicalSpace TopCat TopCat.Presheaf

universe u

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- The isomorphism `(f⁻¹G)_x ≅ G_{f(x)}` for a sheaf of sets `G` on `Y`. -/
@[stacks 008H, sga "4 IV 7.1" "partial"]
noncomputable def stalkPullbackSheafIso (G : Y.Sheaf (Type u)) (x : X) :
    ((TopCat.Sheaf.pullback (Type u) f).obj G).presheaf.stalk x ≅
      G.presheaf.stalk (f x) := by
  refine (Presheaf.stalkFunctor (Type u) x).mapIso
    ((TopCat.Sheaf.forget (Type u) X).mapIso ((TopCat.Sheaf.pullbackIso (Type u) f).app G)) ≪≫ ?_
  have hIso :
      IsIso ((Presheaf.stalkFunctor (Type u) x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          ((Presheaf.pullback (Type u) f).obj
            ((TopCat.Sheaf.forget (Type u) Y).obj G)))) :=
    Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (Type u) _
  exact (asIso ((Presheaf.stalkFunctor (Type u) x).map
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) ((Presheaf.pullback (Type u) f).obj
      ((TopCat.Sheaf.forget (Type u) Y).obj G))))).symm ≪≫ (Presheaf.stalkPullbackIso (Type u) f
    ((TopCat.Sheaf.forget (Type u) Y).obj G) x).symm

open Opposite

/-- The isomorphism from the pullback of sheaves to the sheafification of the pullback of presheaves
is compatible with the units of the adjunctions. -/
lemma pullbackIso_unit {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf (Type u)) (V : Opens Y) (s : F.obj.obj (op V)) :
    ((TopCat.Sheaf.pullbackIso (Type u) g).app F).hom.hom.app
      (op ((Opens.map g).obj V))
      (((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g).unit.app F).hom.app
        (op V) s) =
      (((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
        (Opens.map g) (Type u) (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology Z)).unit.app F).hom.app (op V)) s := by
  let adj₁ := TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g
  let adj₂ := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (Opens.map g) (Type u) (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology Z)
  exact congrArg (fun m : F ⟶ (TopCat.Sheaf.pushforward (Type u) g).obj
      ((presheafToSheaf (Opens.grothendieckTopology Z) (Type u)).obj
        ((TopCat.Presheaf.pullback (Type u) g).obj F.presheaf)) ↦
      m.hom.app (op V) s) (adj₁.unit_leftAdjointUniq_hom_app adj₂ F)

/-- The unit of the adjunction for the sheafification of the pullback of presheaves is the unit for
presheaves followed by the sheafification. -/
lemma pullbackConstruction_unit {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf (Type u)) (V : Opens Y) (s : F.obj.obj (op V)) :
    (((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
      (Opens.map g) (Type u) (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology Z)).unit.app F).hom.app (op V)) s =
      (toSheafify (Opens.grothendieckTopology Z)
        ((TopCat.Presheaf.pullback (Type u) g).obj F.presheaf)).app
        (op ((Opens.map g).obj V))
          (((TopCat.Presheaf.pullbackPushforwardAdjunction (Type u) g).unit.app
            F.presheaf).app (op V) s) :=
  rfl

/-- The inverse of `(g⁻¹F)_z ≅ F_{g(z)}` sends the germ of a section `s` to the germ of its
pullback. -/
lemma stalkPullbackSheafIso_inv_germ {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf (Type u)) (z : Z) (V : Opens Y) (hz : g z ∈ V)
    (s : F.obj.obj (op V)) :
    (stalkPullbackSheafIso g F z).inv (F.presheaf.germ V (g z) hz s) =
      ((TopCat.Sheaf.pullback (Type u) g).obj F).presheaf.germ
        ((Opens.map g).obj V) z hz
        (((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g).unit.app F).hom.app
          (op V) s) := by
  let W := (Opens.map g).obj V
  let P := (TopCat.Presheaf.pullback (Type u) g).obj F.presheaf
  let Q := (presheafToSheaf (Opens.grothendieckTopology Z) (Type u)).obj P
  let H := (TopCat.Sheaf.pullback (Type u) g).obj F
  let η := toSheafify (Opens.grothendieckTopology Z) P
  let e : H.presheaf ≅ Q.obj :=
    (TopCat.Sheaf.forget (Type u) Z).mapIso ((TopCat.Sheaf.pullbackIso (Type u) g).app F)
  have hzW : z ∈ W := hz
  let t := ((TopCat.Presheaf.pullbackPushforwardAdjunction (Type u) g).unit.app
    F.presheaf).app (op V) s
  let t' := ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g).unit.app F).hom.app
    (op V) s
  have hu : e.hom.app (op W) t' = η.app (op W) t :=
    (pullbackIso_unit g F V s).trans (pullbackConstruction_unit g F V s)
  have hu' : e.inv.app (op W) (η.app (op W) t) = t' := by
    rw [← hu]
    exact congrArg (fun f : H.presheaf ⟶ H.presheaf ↦ f.app (op W) t') e.hom_inv_id
  have h₁ : (TopCat.Presheaf.stalkPullbackIso (Type u) g F.presheaf z).hom
      (F.presheaf.germ V (g z) hz s) = P.germ W z hzW t :=
    ConcreteCategory.congr_hom
      (TopCat.Presheaf.germ_stalkPullbackHom (Type u) g F.presheaf z V hz) s
  have h₂ := TopCat.Presheaf.stalkFunctor_map_germ_apply W z hzW η t
  have h₃ := TopCat.Presheaf.stalkFunctor_map_germ_apply W z hzW e.inv
    (η.app (op W) t)
  change ((TopCat.Presheaf.stalkFunctor (Type u) z).map e.inv)
      (((TopCat.Presheaf.stalkFunctor (Type u) z).map η)
        ((TopCat.Presheaf.stalkPullbackIso (Type u) g F.presheaf z).hom
          (F.presheaf.germ V (g z) hz s))) = H.presheaf.germ W z hzW t'
  rw [h₁, h₂, h₃, hu']
