/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Monoidal.Cartesian.RestrictAction
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforward
public import Preliminaries.Tags.Attribute
public import SchemeTheory.ToricSchemes.BaseChange.Defs
public import SchemeTheory.ToricSchemes.Fans.Basic
public import SchemeTheory.ToricSchemes.Variety.Basic
import SchemeTheory.Varieties.Geometrically.NormalTFAE

/-!
# Tori and toric varieties over an arbitrary field

Let $k$ be a field and $K$ an algebraic closure of $k$. A torus over $k$ is a group scheme over $k$
whose base change to $K$ is a split torus. A scheme of finite presentation over $k$ is an arithmetic
toric variety if its base change to $K$ is a toric variety. The base change of an action is
AxiomMath's `CategoryTheory.Functor.modObjObj`.

## Main results

* `DCAG.Toric.isArithmeticToric_self_iff`: over an algebraically closed field, the
  arithmetic toric varieties are the toric varieties.

## Tags

torus, toric variety, base change
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

open scoped Obj

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

/-- A scheme over $k$ which is isomorphic to a toric variety is a toric variety. -/
theorem IsToric.of_iso {Z Z' : Over (Spec (.of k))} (e : Z ≅ Z') (h : IsToric Z) : IsToric Z' := by
  obtain ⟨T, _, hT, _, i, hi⟩ := h
  have h1 : IsOpenImmersion i.left := hi.toIsOpenImmersion
  let e' : Z.left ≅ Z'.left := (Over.forget _).mapIso e
  have he : IsIso e.inv.left := inferInstanceAs (IsIso e'.inv)
  have he' : IsIso e.hom.left := inferInstanceAs (IsIso e'.hom)
  have hw : e.inv.left ≫ Z.hom = Z'.hom := Over.w e.inv
  have h2 : IsSeparated Z'.hom := hw ▸ inferInstance
  have h3 : LocallyOfFiniteType Z'.hom := hw ▸ inferInstance
  have h4 : QuasiCompact Z'.hom := hw ▸ inferInstance
  have : Nonempty Z'.left := ⟨e.hom.left (Classical.arbitrary Z.left)⟩
  have h5 : IsIntegral Z'.left := isIntegral_of_isOpenImmersion e.inv.left
  have h6 : IsNormal Z'.left := isNormal_of_iso e'.symm
  let a : ModObj T Z' := ModObj.restrict e.inv
    (T ◁ e.inv ≫ ModObj.smul (M := T) (X := Z) ≫ e.hom) (by simp)
  have h7 : IsOpenImmersion (i ≫ e.hom).left := by
    rw [Over.comp_left]
    infer_instance
  refine ⟨T, inferInstance, hT, a, i ≫ e.hom, { toIsVariety := { }, mul_comp := ?_ }⟩
  change _ = T ◁ (i ≫ e.hom) ≫ T ◁ e.inv ≫ ModObj.smul (M := T) (X := Z) ≫ e.hom
  rw [← whiskerLeft_comp_assoc, Category.assoc, e.hom_inv_id, Category.comp_id,
    reassoc_of% hi.mul_comp]

/-- Over an algebraically closed field $k$, the arithmetic toric varieties are the toric
varieties. -/
theorem isArithmeticToric_self_iff {Z : Over (Spec (.of k))} :
    IsArithmeticToric k Z ↔ IsToric Z := by
  have h : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := Spec.map_id _
  have hf : IsIso (pullback.fst Z.hom (Spec.map (CommRingCat.ofHom (algebraMap k k)))) := by
    rw [h]
    infer_instance
  let e : (fieldExtension k).obj Z ≅ Z := Over.isoMk (asIso (pullback.fst _ _)) (by
    change pullback.fst _ _ ≫ Z.hom = pullback.snd _ _
    exact pullback.condition.trans ((congrArg (pullback.snd _ _ ≫ ·) h).trans (Category.comp_id _)))
  refine ⟨fun hZ ↦ hZ.isToric.of_iso e, fun hZ ↦ ?_⟩
  obtain ⟨T, _, _, _, i, hi⟩ := id hZ
  have := hi.toIsVariety
  exact ⟨inferInstance, inferInstance, inferInstance, hZ.of_iso e.symm⟩

end DCAG.Toric
