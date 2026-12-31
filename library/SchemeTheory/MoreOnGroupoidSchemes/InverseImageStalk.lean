/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/IntersectionEmbedding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a part of that file; docstrings,
proofs.
-/
module

public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Preliminaries.SheavesOnSpaces.Functors.Pullback.SheafStalk

/-!
# Stalks of the inverse image of a sheaf of rings

Let `g : Z ⟶ Y` be a continuous map and `F` a sheaf of commutative rings on `Y`.

## Main definitions

* `AlgebraicGeometry.stalkIsoOfPullbackSheaf`: the stalk of `g⁻¹ F` at `z` is the stalk of `F` at
  `g(z)`.
* `AlgebraicGeometry.pullbackForgetMap`: the morphism from the inverse image of the sheaf of sets
  `F` to the sheaf of sets `g⁻¹ F`.

## Main results

* `AlgebraicGeometry.isIso_pullbackForgetMap`: `pullbackForgetMap` is an isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The stalk of `g⁻¹ F` at `z` is the stalk of `F` at `g(z)`. -/
noncomputable def stalkIsoOfPullbackSheaf {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf CommRingCat.{u}) (z : Z) :
    ((TopCat.Sheaf.pullback CommRingCat g).obj F).presheaf.stalk z ≅
      F.presheaf.stalk (g z) := by
  let P := (TopCat.Presheaf.pullback CommRingCat g).obj F.presheaf
  let η := toSheafify (Opens.grothendieckTopology Z) P
  let eS := (TopCat.Sheaf.forget CommRingCat Z).mapIso
    ((TopCat.Sheaf.pullbackIso CommRingCat g).app F)
  let mP := (TopCat.Presheaf.stalkFunctor CommRingCat z).map η
  have hmP : IsIso mP :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso z CommRingCat P
  exact (TopCat.Presheaf.stalkFunctor CommRingCat z).mapIso eS ≪≫
    (@asIso _ _ _ _ mP hmP).symm ≪≫
      (TopCat.Presheaf.stalkPullbackIso CommRingCat g F.presheaf z).symm

/-- The isomorphism of the two constructions of the inverse image respects the units of the
adjunctions. -/
lemma pullbackSheafIso_unit_app {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf CommRingCat.{u}) (V : Opens Y) (s : F.obj.obj (op V)) :
    ((TopCat.Sheaf.pullbackIso CommRingCat g).app F).hom.hom.app
      (op ((Opens.map g).obj V))
      (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g).unit.app F).hom.app
        (op V) s) =
      (((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
        (Opens.map g) CommRingCat (Opens.grothendieckTopology Y)
        (Opens.grothendieckTopology Z)).unit.app F).hom.app (op V)) s := by
  let adj₁ := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g
  let adj₂ := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (Opens.map g) CommRingCat (Opens.grothendieckTopology Y)
    (Opens.grothendieckTopology Z)
  have h := adj₁.unit_leftAdjointUniq_hom_app adj₂ F
  have h' := congrArg (fun m : F ⟶ (TopCat.Sheaf.pushforward CommRingCat g).obj
      ((presheafToSheaf (Opens.grothendieckTopology Z) CommRingCat).obj
        ((TopCat.Presheaf.pullback CommRingCat g).obj F.presheaf)) ↦
      m.hom.app (op V) s) h
  exact h'

/-- The unit of the adjunction for the inverse image of sheaves is that for presheaves, sheafified.
-/
lemma pullbackSheafConstruction_unit_app {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf CommRingCat.{u}) (V : Opens Y) (s : F.obj.obj (op V)) :
    (((Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
      (Opens.map g) CommRingCat (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology Z)).unit.app F).hom.app (op V)) s =
      (toSheafify (Opens.grothendieckTopology Z)
        ((TopCat.Presheaf.pullback CommRingCat g).obj F.presheaf)).app
        (op ((Opens.map g).obj V))
          (((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat g).unit.app
            F.presheaf).app (op V) s) := rfl

/-- `stalkIsoOfPullbackSheaf` maps germs of `F` to germs of their inverse images. -/
lemma stalkIsoOfPullbackSheaf_inv_germ {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf CommRingCat.{u}) (z : Z) (V : Opens Y) (hz : g z ∈ V)
    (s : F.obj.obj (op V)) :
    (stalkIsoOfPullbackSheaf g F z).inv (F.presheaf.germ V (g z) hz s) =
      ((TopCat.Sheaf.pullback CommRingCat g).obj F).presheaf.germ
        ((Opens.map g).obj V) z hz
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g).unit.app F).hom.app
          (op V) s) := by
  let W := (Opens.map g).obj V
  let P := (TopCat.Presheaf.pullback CommRingCat g).obj F.presheaf
  let Q := (presheafToSheaf (Opens.grothendieckTopology Z) CommRingCat).obj P
  let H := (TopCat.Sheaf.pullback CommRingCat g).obj F
  let η := toSheafify (Opens.grothendieckTopology Z) P
  let e : H.presheaf ≅ Q.obj :=
    (TopCat.Sheaf.forget CommRingCat Z).mapIso
      ((TopCat.Sheaf.pullbackIso CommRingCat g).app F)
  have hzW : z ∈ W := hz
  let t := ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat g).unit.app
    F.presheaf).app (op V) s
  let t' := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g).unit.app F).hom.app
    (op V) s
  have hu : e.hom.app (op W) t' = η.app (op W) t :=
    (pullbackSheafIso_unit_app g F V s).trans (pullbackSheafConstruction_unit_app g F V s)
  have hu' : e.inv.app (op W) (η.app (op W) t) = t' := by
    rw [← hu]
    exact congrArg (fun f : H.presheaf ⟶ H.presheaf ↦ f.app (op W) t') e.hom_inv_id
  have h₁ : (TopCat.Presheaf.stalkPullbackIso CommRingCat g F.presheaf z).hom
      (F.presheaf.germ V (g z) hz s) = P.germ W z hzW t :=
    congrArg (fun f : F.obj.obj (op V) ⟶ P.stalk z ↦ f s)
      (TopCat.Presheaf.germ_stalkPullbackHom CommRingCat g F.presheaf z V hz)
  have h₂ := TopCat.Presheaf.stalkFunctor_map_germ_apply W z hzW η t
  have h₃ := TopCat.Presheaf.stalkFunctor_map_germ_apply W z hzW e.inv
    (η.app (op W) t)
  change ((TopCat.Presheaf.stalkFunctor CommRingCat z).map e.inv)
      (((TopCat.Presheaf.stalkFunctor CommRingCat z).map η)
        ((TopCat.Presheaf.stalkPullbackIso CommRingCat g F.presheaf z).hom
          (F.presheaf.germ V (g z) hz s))) = H.presheaf.germ W z hzW t'
  rw [h₁, h₂, h₃, hu']

/-- The morphism from the inverse image of the sheaf of sets `F` to the sheaf of sets `g⁻¹ F`. -/
noncomputable def pullbackForgetMap {Y Z : TopCat.{u}} (g : Z ⟶ Y) (F : Y.Sheaf CommRingCat.{u}) :
    (TopCat.Sheaf.pullback (Type u) g).obj ((sheafForget (Opens.grothendieckTopology Y)).obj F) ⟶
      (sheafForget (Opens.grothendieckTopology Z)).obj
        ((TopCat.Sheaf.pullback CommRingCat g).obj F) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g).homEquiv _ _).symm
    ((sheafForget (Opens.grothendieckTopology Y)).map
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g).unit.app F))

/-- `pullbackForgetMap` respects the inverse images of sections. -/
theorem pullbackForgetMap_unit {Y Z : TopCat.{u}} (g : Z ⟶ Y) (F : Y.Sheaf CommRingCat.{u})
    (V : Opens Y) (s : F.obj.obj (op V)) :
    (pullbackForgetMap g F).hom.app (op ((Opens.map g).obj V))
        (((TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g).unit.app
          ((sheafForget (Opens.grothendieckTopology Y)).obj F)).hom.app (op V) s) =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g).unit.app F).hom.app (op V) s := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (Type u) g
  have h := (adj.homEquiv_unit (f := pullbackForgetMap g F)).symm.trans
    ((adj.homEquiv _ _).apply_symm_apply _)
  exact congrArg (fun m ↦ m.hom.app (op V) s) h

/-- `pullbackForgetMap` on the germs of the inverse images of sections. -/
private theorem stalk_pullbackForgetMap_germ {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf CommRingCat.{u}) (z : Z) (V : Opens Y) (hz : g z ∈ V) (s : F.obj.obj (op V)) :
    (TopCat.Presheaf.stalkFunctor (Type u) z).map (pullbackForgetMap g F).hom
        ((stalkPullbackSheafIso g ((sheafForget (Opens.grothendieckTopology Y)).obj F) z).inv
          (TopCat.Presheaf.germ ((sheafForget (Opens.grothendieckTopology Y)).obj F).obj V (g z)
            hz s)) =
      TopCat.Presheaf.germ ((sheafForget (Opens.grothendieckTopology Z)).obj
        ((TopCat.Sheaf.pullback CommRingCat g).obj F)).obj ((Opens.map g).obj V) z hz
          (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat g).unit.app F).hom.app
            (op V) s) := by
  let F' := (sheafForget (Opens.grothendieckTopology Y)).obj F
  refine (congrArg _ (stalkPullbackSheafIso_inv_germ g F' z V hz s)).trans ?_
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _).trans
    (congrArg _ (pullbackForgetMap_unit g F V s))

/-- Two sections of a sheaf of rings have the same germ if they do as sections of the sheaf of sets.
-/
private theorem germ_forget_eq_iff {Y : TopCat.{u}} (F : Y.Sheaf CommRingCat.{u}) {y : Y}
    {U V : Opens Y} (hU : y ∈ U) (hV : y ∈ V) (s : F.obj.obj (op U)) (t : F.obj.obj (op V)) :
    TopCat.Presheaf.germ ((sheafForget (Opens.grothendieckTopology Y)).obj F).obj U y hU s =
        TopCat.Presheaf.germ ((sheafForget (Opens.grothendieckTopology Y)).obj F).obj V y hV t ↔
      F.presheaf.germ U y hU s = F.presheaf.germ V y hV t := by
  constructor <;> intro h
  · obtain ⟨W, hW, a, b, e⟩ := TopCat.Presheaf.germ_eq
      ((sheafForget (Opens.grothendieckTopology Y)).obj F).obj y hU hV s t h
    exact TopCat.Presheaf.germ_ext F.presheaf W hW a b e
  · obtain ⟨W, hW, a, b, e⟩ := TopCat.Presheaf.germ_eq F.presheaf y hU hV s t h
    exact TopCat.Presheaf.germ_ext
      ((sheafForget (Opens.grothendieckTopology Y)).obj F).obj W hW a b e

/-- `pullbackForgetMap` is bijective on stalks. -/
private theorem bijective_stalk_pullbackForgetMap {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf CommRingCat.{u}) (z : Z) : Function.Bijective
      ((TopCat.Presheaf.stalkFunctor (Type u) z).map (pullbackForgetMap g F).hom) := by
  let F' := (sheafForget (Opens.grothendieckTopology Y)).obj F
  let e := (stalkPullbackSheafIso g F' z).symm.toEquiv
  have hF (x : TopCat.Presheaf.stalk F'.obj (g z)) :
      ∃ (V : Opens Y) (hV : g z ∈ V) (s : F.obj.obj (op V)),
      TopCat.Presheaf.germ F'.obj V (g z) hV s = x :=
    TopCat.Presheaf.exists_germ_eq F'.obj x
  refine (Function.Bijective.of_comp_iff _ e.bijective).1 ⟨fun x y h ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨U, hU, s, rfl⟩ := hF x
    obtain ⟨V, hV, t, rfl⟩ := hF y
    have h' := (germ_forget_eq_iff ((TopCat.Sheaf.pullback CommRingCat g).obj F) _ _ _ _).1
      ((stalk_pullbackForgetMap_germ g F z U hU s).symm.trans
        (h.trans (stalk_pullbackForgetMap_germ g F z V hV t)))
    rw [← stalkIsoOfPullbackSheaf_inv_germ, ← stalkIsoOfPullbackSheaf_inv_germ] at h'
    exact (germ_forget_eq_iff F hU hV s t).2
      ((stalkIsoOfPullbackSheaf g F z).commRingCatIsoToRingEquiv.symm.injective h')
  · obtain ⟨W, hW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq
      ((sheafForget (Opens.grothendieckTopology Z)).obj
        ((TopCat.Sheaf.pullback CommRingCat g).obj F)).obj x
    let c := (stalkIsoOfPullbackSheaf g F z).hom
      (((TopCat.Sheaf.pullback CommRingCat g).obj F).presheaf.germ W z hW t)
    obtain ⟨V, hV, s, hs⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf c
    refine ⟨TopCat.Presheaf.germ F'.obj V (g z) hV s,
      (stalk_pullbackForgetMap_germ g F z V hV s).trans
        ((germ_forget_eq_iff ((TopCat.Sheaf.pullback CommRingCat g).obj F) _ _ _ _).2 ?_)⟩
    rw [← stalkIsoOfPullbackSheaf_inv_germ, hs]
    exact Iso.hom_inv_id_apply (stalkIsoOfPullbackSheaf g F z) _

/-- `pullbackForgetMap` is an isomorphism. -/
instance isIso_pullbackForgetMap {Y Z : TopCat.{u}} (g : Z ⟶ Y) (F : Y.Sheaf CommRingCat.{u}) :
    IsIso (pullbackForgetMap g F) :=
  have (z : Z) := (isIso_iff_bijective _).2 (bijective_stalk_pullbackForgetMap g F z)
  TopCat.Presheaf.isIso_of_stalkFunctor_map_iso (pullbackForgetMap g F)

/-- `pullbackForgetMap` is bijective on sections. -/
theorem bijective_pullbackForgetMap_app {Y Z : TopCat.{u}} (g : Z ⟶ Y)
    (F : Y.Sheaf CommRingCat.{u}) (W : Opens Z) :
    Function.Bijective ((pullbackForgetMap g F).hom.app (op W)) :=
  (((TopCat.Sheaf.forget (Type u) Z).mapIso (asIso (pullbackForgetMap g F))).app
    (op W)).toEquiv.bijective

end AlgebraicGeometry
