/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FiniteTypeLocallySurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk

/-!
# Morphisms to a module of finite type that are surjective at a point

## Main definitions

* `DCAG.SheafOfModules.LocallySurjective.SurjOnStalk`: the homomorphism of stalks of `φ` at `x` is
  surjective.
* `DCAG.SheafOfModules.LocallySurjective.LocallySurjOn`: the morphism `φ` is locally surjective on
  the open set `W`.

## Main results

* `DCAG.SheafOfModules.LocallySurjective.exists_nbhd_locallySurjOn`: if `F` is of finite type and
  `φ` is surjective on the stalk at `x`, then `φ` is locally surjective near `x`.
* `DCAG.SheafOfModules.LocallySurjective.exists_open_surjOnStalk`: if `F` is of finite type and `φ`
  is surjective on the stalk at `x`, then it is surjective on the stalks near `x`.

## References

* [Stacks Project, Tag 01B8](https://stacks.math.columbia.edu/tag/01B8)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopCat Opposite TopologicalSpace

universe uO u v

namespace DCAG.SheafOfModules.LocallySurjective

variable {X : AlgebraicGeometry.RingedSpace.{uO, u}}
    {R : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The morphism of presheaves of abelian groups of `φ`. -/
noncomputable def underlyingAb {F G : SheafOfModules.{u} R} (φ : G ⟶ F) :
    (G.val.presheaf : TopCat.Presheaf Ab.{u} X.toPresheafedSpace) ⟶ F.val.presheaf :=
  (PresheafOfModules.toPresheaf _).map ((SheafOfModules.forget R).map φ)

/-- The homomorphism of stalks of `φ` at `x` is surjective. -/
def SurjOnStalk {F G : SheafOfModules.{u} R} (φ : G ⟶ F) (x : X) : Prop :=
  Function.Surjective
    (ConcreteCategory.hom ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map (underlyingAb φ)))

/-- The morphism `φ` is locally surjective on the open set `W`. -/
def LocallySurjOn {F G : SheafOfModules.{u} R} (φ : G ⟶ F) (W : TopologicalSpace.Opens X) : Prop :=
  ∀ (U : TopologicalSpace.Opens X) (t : (F.val.presheaf.obj (op U)))
    (y : X), y ∈ U → y ∈ W →
    ∃ (V : TopologicalSpace.Opens X) (hVU : V ≤ U),
      (∃ g, (ConcreteCategory.hom ((underlyingAb φ).app (op V))) g
              = (F.val.presheaf.map (homOfLE hVU).op) t) ∧ y ∈ V

/-- The sections `s` generate `F` locally over `V`. -/
def LocalLinComb {F : SheafOfModules.{u} R} {J₀ : Type v} [Fintype J₀]
    (V : TopologicalSpace.Opens X) (s : J₀ → F.val.presheaf.obj (op V)) : Prop :=
  ∀ (U : TopologicalSpace.Opens X) (hUV : U ≤ V) (t : F.val.presheaf.obj (op U)) (y : X),
    y ∈ U →
    ∃ (V' : TopologicalSpace.Opens X) (hV'U : V' ≤ U), y ∈ V' ∧
      ∃ a : J₀ → R.obj.obj (op V'),
        (F.val.presheaf.map (homOfLE hV'U).op) t
          = ∑ j, (a j • ((F.val.presheaf.map (homOfLE (le_trans hV'U hUV)).op) (s j) :
              F.val.obj (op V')) : F.val.obj (op V'))

/-- If sections lift along `φ` near `y`, then `φ` is surjective on the stalk at `y`. -/
private theorem surjOnStalk_of_exists_lift {F G : SheafOfModules.{u} R} (φ : G ⟶ F) {y : X}
    (h : ∀ (U : TopologicalSpace.Opens X) (s : F.val.presheaf.obj (op U)), y ∈ U →
      ∃ (V : TopologicalSpace.Opens X) (hVU : V ≤ U),
        (∃ g, (ConcreteCategory.hom ((underlyingAb φ).app (op V))) g
              = (F.val.presheaf.map (homOfLE hVU).op) s) ∧ y ∈ V) :
    SurjOnStalk φ y := by
  intro t
  obtain ⟨U, hyU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.val.presheaf t
  obtain ⟨V, hVU, ⟨r, hr⟩, hyV⟩ := h U s hyU
  refine ⟨(ConcreteCategory.hom (TopCat.Presheaf.germ G.val.presheaf V y hyV)) r, ?_⟩
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hr]
  exact TopCat.Presheaf.germ_res_apply F.val.presheaf (homOfLE hVU) y hyV s

/-- If `φ` is locally surjective on `W`, then it is surjective on the stalks at the points of `W`.
-/
theorem surjOnStalk_of_locallySurjOn {F G : SheafOfModules.{u} R} (φ : G ⟶ F)
    {W : TopologicalSpace.Opens X} (h : LocallySurjOn φ W) {y : X} (hy : y ∈ W) :
    SurjOnStalk φ y :=
  surjOnStalk_of_exists_lift φ fun U s hyU ↦ h U s y hyU hy

/-- If `F` is of finite type, then finitely many sections near `x` generate `F` locally. -/
theorem exists_local_generators {F : SheafOfModules.{u} R}
    (hF : SheafOfModules.IsFiniteType.{u, u, u} F) (x : X) :
    ∃ (V : TopologicalSpace.Opens X) (_ : x ∈ V) (J₀ : Type u) (_ : Fintype J₀)
      (s : J₀ → F.val.presheaf.obj (op V)), LocalLinComb V s :=
  have ⟨H⟩ := nonempty_localGenerators F x
  ⟨H.nhd, H.mem_nhd, H.Gen, H.fintypeGen, H.gens, fun _ hUV t y hyU ↦
    have ⟨W, g, hyW, c, hc⟩ := H.generates (homOfLE hUV) t y hyU
    ⟨W, leOfHom g, hyW, c, hc⟩⟩

/-- If `φ` is surjective on the stalk at `x`, then a section of `F` lifts along `φ` near `x`. -/
theorem exists_lift_single {F G : SheafOfModules.{u} R} (φ : G ⟶ F) (x : X)
    (hx : SurjOnStalk φ x)
    {V : TopologicalSpace.Opens X} (hxV : x ∈ V)
    (sj : F.val.presheaf.obj (op V)) :
    ∃ (W : TopologicalSpace.Opens X) (hWV : W ≤ V) (_ : x ∈ W)
      (tj : G.val.presheaf.obj (op W)),
      (ConcreteCategory.hom ((underlyingAb φ).app (op W))) tj
            = (F.val.presheaf.map (homOfLE hWV).op) sj := by
  set germ_sj := (ConcreteCategory.hom (TopCat.Presheaf.germ F.val.presheaf V x hxV)) sj with hgsj
  obtain ⟨gj, hgj⟩ := hx germ_sj
  obtain ⟨Wj, hxWj, tj0, htj0⟩ := TopCat.Presheaf.exists_germ_eq G.val.presheaf gj
  have hgerm : (ConcreteCategory.hom (TopCat.Presheaf.germ F.val.presheaf Wj x hxWj))
        ((ConcreteCategory.hom ((underlyingAb φ).app (op Wj))) tj0) = germ_sj := by
    rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply, htj0, hgj]
  rw [hgsj] at hgerm
  obtain ⟨W, hxW, iU, iV, hagree⟩ := TopCat.Presheaf.germ_eq F.val.presheaf x hxWj hxV
    ((ConcreteCategory.hom ((underlyingAb φ).app (op Wj))) tj0) sj hgerm
  refine ⟨W, leOfHom iV, hxW, (ConcreteCategory.hom (G.val.presheaf.map iU.op)) tj0, ?_⟩
  rw [show (homOfLE (leOfHom iV)) = iV from rfl, ← hagree, ← ConcreteCategory.comp_apply,
    (underlyingAb φ).naturality iU.op, ConcreteCategory.comp_apply]

/-- The restriction of a lift is a lift of the restriction. -/
theorem lift_restrict {F G : SheafOfModules.{u} R} (φ : G ⟶ F)
    {V W₀ W : TopologicalSpace.Opens X} (hW₀V : W₀ ≤ V) (hWW₀ : W ≤ W₀) (hWV : W ≤ V)
    (sj : F.val.presheaf.obj (op V)) (tj : G.val.presheaf.obj (op W₀))
    (h : (ConcreteCategory.hom ((underlyingAb φ).app (op W₀))) tj
            = (F.val.presheaf.map (homOfLE hW₀V).op) sj) :
    (ConcreteCategory.hom ((underlyingAb φ).app (op W)))
        ((ConcreteCategory.hom (G.val.presheaf.map (homOfLE hWW₀).op)) tj)
      = (F.val.presheaf.map (homOfLE hWV).op) sj := by
  rw [← ConcreteCategory.comp_apply, (underlyingAb φ).naturality (homOfLE hWW₀).op,
      ConcreteCategory.comp_apply, h,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  rfl

/-- If `φ` is surjective on the stalk at `x`, then finitely many sections lift along `φ` near `x`.
-/
theorem exists_lifts {F G : SheafOfModules.{u} R} (φ : G ⟶ F) (x : X)
    (hx : SurjOnStalk φ x)
    {J₀ : Type v} [Finite J₀] {V : TopologicalSpace.Opens X} (hxV : x ∈ V)
    (s : J₀ → F.val.presheaf.obj (op V)) :
    ∃ (W : TopologicalSpace.Opens X) (hWV : W ≤ V) (_ : x ∈ W)
      (t : J₀ → G.val.presheaf.obj (op W)),
      ∀ j, (ConcreteCategory.hom ((underlyingAb φ).app (op W))) (t j)
            = (F.val.presheaf.map (homOfLE hWV).op) (s j) := by
  choose W hWV hxW t ht using fun j ↦ exists_lift_single φ x hx hxV (s j)
  obtain ⟨W', hxW', hW'⟩ := exists_nbhd_le x W hxW
  exact ⟨W' ⊓ V, inf_le_right, ⟨hxW', hxV⟩, fun j ↦
    G.val.presheaf.map (homOfLE (inf_le_left.trans (hW' j))).op (t j),
    fun j ↦ lift_restrict φ (hWV j) _ inf_le_right (s j) (t j) (ht j)⟩

/-- If the sections `s` generate `F` locally over `V` and lift to `W`, then `φ` is locally
surjective on `W`. -/
theorem locallySurjOn_of_data {F G : SheafOfModules.{u} R} (φ : G ⟶ F)
    {J₀ : Type v} [Fintype J₀] {V W : TopologicalSpace.Opens X} (hWV : W ≤ V)
    (s : J₀ → F.val.presheaf.obj (op V)) (hs : LocalLinComb V s)
    (t : J₀ → G.val.presheaf.obj (op W))
    (ht : ∀ j, (ConcreteCategory.hom ((underlyingAb φ).app (op W))) (t j)
            = (F.val.presheaf.map (homOfLE hWV).op) (s j)) :
    LocallySurjOn φ W := by
  intro U r y hyU hyW
  set U' : TopologicalSpace.Opens X := U ⊓ W with hU'def
  have hU'U : U' ≤ U := inf_le_left
  have hU'W : U' ≤ W := inf_le_right
  have hU'V : U' ≤ V := le_trans hU'W hWV
  have hyU' : y ∈ U' := ⟨hyU, hyW⟩
  set rU' : F.val.presheaf.obj (op U') :=
    (F.val.presheaf.map (homOfLE hU'U).op) r with hrU'def
  obtain ⟨V', hV'U', hyV', a, ha⟩ := hs U' hU'V rU' y hyU'
  have hV'U : V' ≤ U := le_trans hV'U' hU'U
  have hV'W : V' ≤ W := le_trans hV'U' hU'W
  refine ⟨V', hV'U, ⟨∑ j, a j • res G (homOfLE hV'W) (t j), ?_⟩, hyV'⟩
  refine (map_sum (φ.val.app (op V')).hom _ _).trans ?_
  refine (Finset.sum_congr rfl fun j _ ↦ (map_smul (φ.val.app (op V')).hom (a j) _).trans
    (congrArg (a j • ·) (lift_restrict φ hWV hV'W (hV'W.trans hWV) (s j) (t j) (ht j)))).trans ?_
  exact ha.symm.trans (res_res F (homOfLE hU'U) (homOfLE hV'U') r)

/-- If `F` is of finite type and `φ` is surjective on the stalk at `x`, then `φ` is locally
surjective near `x`. -/
theorem exists_nbhd_locallySurjOn {F G : SheafOfModules.{u} R} (φ : G ⟶ F)
    (hF : SheafOfModules.IsFiniteType.{u, u, u} F) (x : X)
    (hx : SurjOnStalk φ x) :
    ∃ W : TopologicalSpace.Opens X, x ∈ W ∧ LocallySurjOn φ W := by
  obtain ⟨V, hxV, J₀, _, s, hs⟩ := exists_local_generators hF x
  obtain ⟨W, hWV, hxW, t, ht⟩ := exists_lifts φ x hx hxV s
  exact ⟨W, hxW, locallySurjOn_of_data φ hWV s hs t ht⟩

/-- If `F` is of finite type and `φ` is surjective on the stalk at `x`, then it is surjective on the
stalks near `x`. -/
@[stacks 01B8, ega "0 5.2.2" "generating sections"]
theorem exists_open_surjOnStalk
    {F G : SheafOfModules.{u} R} (φ : G ⟶ F)
    (hF : SheafOfModules.IsFiniteType.{u, u, u} F) (x : X)
    (hx : SurjOnStalk φ x) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ ∀ y ∈ U, SurjOnStalk φ y := by
  obtain ⟨W, hxW, hW⟩ := exists_nbhd_locallySurjOn φ hF x hx
  exact ⟨W, hxW, fun y hy ↦ surjOnStalk_of_locallySurjOn φ hW hy⟩

end DCAG.SheafOfModules.LocallySurjective
