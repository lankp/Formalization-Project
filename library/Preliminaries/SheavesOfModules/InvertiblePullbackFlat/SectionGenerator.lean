/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertiblePullbackFlat/SectionGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic

/-!
# Sections that generate an invertible module

## Main results

* `DCAG.SheafOfModules.bijective_smul_of_subset_nonvanishingLocus`: a global section of `L` is a
  basis of `L` over the open sets where it does not vanish.
* `DCAG.SheafOfModules.exists_bijective_smul_of_germ_notMem_maximalIdeal_smul_top`: Let the stalks
  of the structure sheaf be local rings and the germ of `t` at `x` lie outside `𝔪_x L_x`.  Then `t`
  is a basis of `L` over the small neighbourhoods of `x`.
* `DCAG.SheafOfModules.restrictₛₗ_smul_presheafMap`: the restriction of `d • w` is the product of
  the restrictions.
* `DCAG.SheafOfModules.injective_smul_of_forall_exists_injective_smul`: if `c ↦ c • u` is injective
  near every point of `V`, then it is injective over `V`.
* `DCAG.SheafOfModules.bijective_smul_of_forall_exists_bijective_smul`: if `c ↦ c • u` is bijective
  over the small neighbourhoods of every point of `V`, then it is bijective over `V`.
* `DCAG.SheafOfModules.exists_le_tensorPairing_eq_unitSection`: Let `ψ : L ⊗ N ≅ 𝒪`. If the germ of
  `t` at `x` generates the stalk of `L`, then `t` has pairing `1` with a section of `N` near `x`.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open CategoryTheory TensorProduct Opposite TopologicalSpace AlgebraicGeometry IsLocalRing
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.SheafOfModules

section LocalToGlobal

variable {X : RingedSpace.{u, u}} {L : SheafOfModules.{u} (structureSheafRing X)}

/-- The restriction of `d • w` is the product of the restrictions. -/
theorem restrictₛₗ_smul_presheafMap {K K' : Opens X.carrier} (i : K ⟶ K')
    (d : X.presheaf.obj (op K')) (w : L.val.obj (op K')) :
    L.val.restrictₛₗ i.op (d • w) = (X.presheaf.map i.op d) • L.val.restrictₛₗ i.op w :=
  L.val.map_smul i.op d w

/-- Two restrictions of a section are the restriction to the smaller open set. -/
private theorem restrictₛₗ_restrictₛₗ_eq {K K' K'' : Opens X.carrier} (i : K ⟶ K') (j : K' ⟶ K'')
    (k : K ⟶ K'') (w : L.val.obj (op K'')) :
    L.val.restrictₛₗ i.op (L.val.restrictₛₗ j.op w) = L.val.restrictₛₗ k.op w := by
  change L.val.map i.op (L.val.map j.op w) = L.val.map k.op w
  rw [← L.val.map_comp_apply]
  congr 1

/-- If `c ↦ c • u` is injective near every point of `V`, then it is injective over `V`. -/
theorem injective_smul_of_forall_exists_injective_smul
    {V : Opens X.carrier} (u : L.val.obj (op V))
    (h : ∀ y ∈ V, ∃ (W : Opens X.carrier) (_ : y ∈ W) (hWV : W ≤ V),
      Function.Injective fun c : X.presheaf.obj (op W) ↦
        c • L.val.restrictₛₗ (homOfLE hWV).op u) :
    Function.Injective fun c : X.presheaf.obj (op V) ↦ c • u := by
  intro c c' hcc
  refine TopCat.Presheaf.section_ext (C := CommRingCat.{u}) ⟨X.presheaf, X.IsSheaf⟩ V c c'
    fun z hz ↦ ?_
  obtain ⟨W, hzW, hWV, hinj⟩ := h z hz
  have key : (X.presheaf.map (homOfLE hWV).op c) • L.val.restrictₛₗ (homOfLE hWV).op u
      = (X.presheaf.map (homOfLE hWV).op c') • L.val.restrictₛₗ (homOfLE hWV).op u := by
    rw [← restrictₛₗ_smul_presheafMap (homOfLE hWV) c u,
      ← restrictₛₗ_smul_presheafMap (homOfLE hWV) c' u]
    exact congrArg (L.val.restrictₛₗ (homOfLE hWV).op) hcc
  rw [← X.presheaf.germ_res_apply (homOfLE hWV) z hzW c,
    ← X.presheaf.germ_res_apply (homOfLE hWV) z hzW c', hinj key]

/-- Two sections of `L` are equal if their restrictions to a neighbourhood of every point are. -/
private theorem eq_of_forall_exists_restrictₛₗ_eq {V : Opens X.carrier} (s m : L.val.obj (op V))
    (h : ∀ z ∈ V, ∃ (W : Opens X.carrier) (_ : z ∈ W) (i : W ⟶ V),
      L.val.restrictₛₗ i.op s = L.val.restrictₛₗ i.op m) : s = m := by
  refine TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u}) ⟨L.val.presheaf, L.isSheaf⟩ V s m
    fun z hz ↦ ?_
  obtain ⟨W, hzW, i, hi⟩ := h z hz
  rw [← TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) L.val.presheaf i z hzW s,
    ← TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) L.val.presheaf i z hzW m]
  exact congrArg _ hi

/-- If `c ↦ c • u` is bijective over the small neighbourhoods of every point of `V`, then it is
bijective over `V`. -/
theorem bijective_smul_of_forall_exists_bijective_smul
    {V : Opens X.carrier} (u : L.val.obj (op V))
    (h : ∀ y ∈ V, ∃ (W : Opens X.carrier) (_ : y ∈ W) (hWV : W ≤ V),
      ∀ (K : Opens X.carrier) (hKW : K ≤ W),
        Function.Bijective fun c : X.presheaf.obj (op K) ↦
          c • L.val.restrictₛₗ (homOfLE (hKW.trans hWV)).op u) :
    Function.Bijective fun c : X.presheaf.obj (op V) ↦ c • u := by
  refine ⟨injective_smul_of_forall_exists_injective_smul u fun y hy ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨W, hyW, hWV, hb⟩ := h y hy
    exact ⟨W, hyW, hWV, (hb W le_rfl).1⟩
  choose W hmemW hWV hb using fun y : V ↦ h y.1 y.2
  choose c hc using fun y : V ↦ (hb y (W y) le_rfl).2
    (L.val.restrictₛₗ (homOfLE (hWV y)).op m)
  have hc' : ∀ y : V, (c y) • L.val.restrictₛₗ (homOfLE (hWV y)).op u
      = L.val.restrictₛₗ (homOfLE (hWV y)).op m := hc
  have step : ∀ (y₀ : V) {K : Opens X.carrier} (i : K ⟶ W y₀) (k : K ⟶ V),
      (X.presheaf.map i.op (c y₀)) • L.val.restrictₛₗ k.op u
        = L.val.restrictₛₗ k.op m := by
    intro y₀ K i k
    rw [← restrictₛₗ_restrictₛₗ_eq i (homOfLE (hWV y₀)) k u,
      ← restrictₛₗ_smul_presheafMap i (c y₀) (L.val.restrictₛₗ (homOfLE (hWV y₀)).op u),
      hc' y₀, restrictₛₗ_restrictₛₗ_eq i (homOfLE (hWV y₀)) k m]
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf (fun y : V ↦ W y) c := by
    intro y y'
    refine (hb y (W y ⊓ W y') inf_le_left).1 ?_
    dsimp only
    exact (step y _ _).trans (step y' _ _).symm
  obtain ⟨d, hd, -⟩ := X.sheaf.existsUnique_gluing' (fun y : V ↦ W y) V
    (fun y ↦ homOfLE (hWV y))
    (fun z hz ↦ Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hmemW ⟨z, hz⟩⟩) c hcompat
  have hd' : ∀ y : V, X.presheaf.map (homOfLE (hWV y)).op
      (show X.presheaf.obj (op V) from d) = c y := hd
  refine ⟨show X.presheaf.obj (op V) from d, ?_⟩
  refine eq_of_forall_exists_restrictₛₗ_eq _ _ fun z hz ↦
    ⟨_, hmemW ⟨z, hz⟩, homOfLE (hWV ⟨z, hz⟩), ?_⟩
  rw [restrictₛₗ_smul_presheafMap (homOfLE (hWV ⟨z, hz⟩)) (show X.presheaf.obj (op V) from d) u,
    hd' ⟨z, hz⟩, hc' ⟨z, hz⟩]


end LocalToGlobal

variable {X : RingedSpace.{u, u}} [∀ x : X.carrier, IsLocalRing (ringStalk X x)]
  {L N : SheafOfModules.{u} (structureSheafRing X)}

/-- Let `ψ : L ⊗ N ≅ 𝒪`.  If the germ of `t` at `x` generates the stalk of `L`, then `t` has pairing
`1` with a section of `N` near `x`. -/
theorem exists_le_tensorPairing_eq_unitSection
    (ψ : (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (L)).obj
      (N)) ≅ SheafOfModules.unit (structureSheafRing X))
    {U : Opens X.carrier} (t : L.val.obj (op U)) (x : X.carrier) (hxU : x ∈ U)
    (ht : grpGerm X L.val x U hxU t ∉
      maximalIdeal (ringStalk X x) • (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x))) :
    ∃ (W : Opens X.carrier) (_ : x ∈ W) (hWU : W ≤ U) (b : N.val.obj (op W)),
      tensorPairing ψ W (L.val.map (homOfLE hWU).op t) b = unitSection X W := by
  obtain ⟨n, hn⟩ := exists_tmul_eq_one (stalkPairing ψ x) _ ht
  obtain ⟨U₂, hx₂, b₂, hb₂⟩ := exists_grpGerm_eq X N.val x n
  set U' : Opens X.carrier := U ⊓ U₂ with hU'
  have hxU' : x ∈ U' := ⟨hxU, hx₂⟩
  set t' : L.val.obj (op U') := L.val.map (homOfLE (inf_le_left : U' ≤ U)).op t with ht'
  obtain ⟨b, hgb⟩ : ∃ b : N.val.obj (op U'), grpGerm X N.val x U' hxU' b = n :=
    ⟨N.val.map (homOfLE (inf_le_right : U' ≤ U₂)).op b₂,
      Eq.trans (TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) N.val.presheaf
        (homOfLE (inf_le_right : U' ≤ U₂)) x hxU' b₂) hb₂⟩
  have hgt : grpGerm X L.val x U' hxU' t' = grpGerm X L.val x U hxU t :=
    TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u}) L.val.presheaf
      (homOfLE (inf_le_left : U' ≤ U)) x hxU' t
  have hring : ringGerm X x U' hxU' (tensorPairing ψ U' t' b) = 1 := by
    rw [← stalkPairing_germ ψ x U' hxU' t' b, hgt, hgb, hn]
  have hgrp : grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x U' hxU'
      (tensorPairing ψ U' t' b)
      = grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x ⊤ (Opens.mem_top x)
        (unitSection X ⊤) := by
    rw [← ringGerm_smul_unitGerm X x U' hxU' (tensorPairing ψ U' t' b), hring, one_smul, unitGerm]
  obtain ⟨W, hxW, iW, jW, hW⟩ := TopCat.Presheaf.germ_eq (C := AddCommGrpCat.{u})
    (SheafOfModules.unit (structureSheafRing X)).val.presheaf x hxU' (Opens.mem_top x)
    (tensorPairing ψ U' t' b) (unitSection X ⊤) hgrp
  have hWU : W ≤ U := iW.le.trans inf_le_left
  have hres : L.val.map iW.op t' = L.val.map (homOfLE hWU).op t := by
    exact restrictₛₗ_restrictₛₗ_eq iW (homOfLE inf_le_left) _ t
  refine ⟨W, hxW, hWU, N.val.map iW.op b, ?_⟩
  rw [← hres, ← tensorPairing_res]
  exact hW.trans (map_one ((structureSheafRing X).obj.map jW.op).hom)

variable (L) in
/-- Let the stalks of the structure sheaf be local rings and the germ of `t` at `x` lie outside `𝔪_x
L_x`.  Then `t` is a basis of `L` over the small neighbourhoods of `x`. -/
theorem exists_bijective_smul_of_germ_notMem_maximalIdeal_smul_top
    [IsInvertible X.presheaf (structureSheafRing X).property L]
    {U : Opens X.carrier} (t : L.val.obj (op U)) (x : X.carrier) (hxU : x ∈ U)
    (ht : grpGerm X L.val x U hxU t ∉
      maximalIdeal (ringStalk X x) • (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x))) :
    ∃ (W : Opens X.carrier) (_ : x ∈ W) (hWU : W ≤ U),
      ∀ (V : Opens X.carrier) (hVW : V ≤ W),
        Function.Bijective fun c : X.presheaf.obj (op V) ↦
          c • (L.val.map (homOfLE (hVW.trans hWU)).op t) := by
  obtain ⟨N, ⟨ψ⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (O := X.presheaf) (hO := (structureSheafRing X).property) L).mp ‹_›
  obtain ⟨W, hxW, hWU, b, hab⟩ := exists_le_tensorPairing_eq_unitSection ψ t x hxU ht
  refine ⟨W, hxW, hWU, fun V hVW ↦ ?_⟩
  have h := bijective_smul_of_tensorPairing_eq_unitSection ψ W
    (L.val.map (homOfLE hWU).op t) b hab V hVW
  have hres : L.val.map (homOfLE hVW).op (L.val.map (homOfLE hWU).op t)
      = L.val.map (homOfLE (hVW.trans hWU)).op t :=
    restrictₛₗ_restrictₛₗ_eq _ _ _ t
  rwa [hres] at h

variable (L) in
/-- If no germ of `u` over `V` lies in `𝔪_x L_x`, then `u` is a basis of `L` over `V`. -/
theorem bijective_smul_of_forall_germ_notMem_maximalIdeal_smul_top
    [IsInvertible X.presheaf (structureSheafRing X).property L]
    {U : Opens X.carrier} (t : L.val.obj (op U)) (V : Opens X.carrier) (hVU : V ≤ U)
    (ht : ∀ (y : X.carrier) (hy : y ∈ V), grpGerm X L.val y U (hVU hy) t ∉
      maximalIdeal (ringStalk X y) • (⊤ : Submodule (ringStalk X y) (grpStalk X L.val y))) :
    Function.Bijective fun c : X.presheaf.obj (op V) ↦
      c • L.val.map (homOfLE hVU).op t := by
  have main : Function.Bijective fun c : X.presheaf.obj (op V) ↦
      c • L.val.restrictₛₗ (homOfLE hVU).op t := by
    refine bijective_smul_of_forall_exists_bijective_smul
      (L.val.restrictₛₗ (homOfLE hVU).op t) fun y hy ↦ ?_
    obtain ⟨W, hyW, hWU, hbij⟩ :=
      exists_bijective_smul_of_germ_notMem_maximalIdeal_smul_top L t y (hVU hy) (ht y hy)
    refine ⟨W ⊓ V, ⟨hyW, hy⟩, inf_le_right, fun K hKW ↦ ?_⟩
    have e : L.val.restrictₛₗ (homOfLE (hKW.trans (inf_le_right : W ⊓ V ≤ V))).op
          (L.val.restrictₛₗ (homOfLE hVU).op t)
        = L.val.restrictₛₗ (homOfLE ((hKW.trans (inf_le_left : W ⊓ V ≤ W)).trans hWU)).op t :=
      restrictₛₗ_restrictₛₗ_eq _ _ _ t
    exact e ▸ hbij K (hKW.trans (inf_le_left : W ⊓ V ≤ W))
  exact main

variable (L) in
/-- A global section of `L` is a basis of `L` over the open sets where it does not vanish. -/
theorem bijective_smul_of_subset_nonvanishingLocus
    [IsInvertible X.presheaf (structureSheafRing X).property L] (s : L.sections)
    (V : Opens X.carrier) (hV : (V : Set X.carrier) ⊆ nonvanishingLocus L s) :
    Function.Bijective fun c : X.presheaf.obj (op V) ↦ c • s.eval (op V) := by
  have h := bijective_smul_of_forall_germ_notMem_maximalIdeal_smul_top L (s.eval (op ⊤)) V le_top
    fun y hy ↦ hV hy
  rwa [show L.val.map (homOfLE (le_top : V ≤ ⊤)).op (s.eval (op ⊤)) = s.eval (op V) from
    PresheafOfModules.sections_property s (homOfLE (le_top : V ≤ ⊤)).op] at h

end DCAG.SheafOfModules

end
