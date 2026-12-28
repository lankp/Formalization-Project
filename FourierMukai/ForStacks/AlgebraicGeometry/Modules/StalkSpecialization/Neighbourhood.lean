/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.StalkSpecialization.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentBaseChange
import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization

/-!
# Coherent modules near a point

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_opens_subsingleton_stalk`: a stalk which is zero is zero
  near the point.
* `AlgebraicGeometry.Scheme.Modules.exists_isAffineOpen_bijective_smul`: a stalk which is free of
  rank one comes from a module which is free of rank one near the point.
-/

public section

open CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange Stacks.ModuleSkyscraper
open Stacks.ModuleStalkSpecialization

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {W : Scheme.{u}} [IsLocallyNoetherian W]

variable (F : W.Modules) [F.IsCoherent]

/-- The points at which the stalk of a coherent module is zero form an open subset. -/
theorem exists_opens_subsingleton_stalk {x : W}
    (h : Subsingleton ((modulesStalkFunctor W x).obj F)) :
    ∃ O : W.Opens, x ∈ O ∧ ∀ z ∈ O, Subsingleton ((modulesStalkFunctor W z).obj F) := by
  have := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := W) (x := x) (U := ⊤) trivial
  obtain ⟨t, ht, h⟩ := exists_forall_smul_eq_smul hU hx (0 : Γ(F, U))
    (Submodule.eq_top_iff'.2 fun s ↦ Subsingleton.elim (0 : (modulesStalkFunctor W x).obj F) s ▸
      zero_mem _)
  refine ⟨W.basicOpen t, (W.mem_basicOpen t x hx).2 (isUnit_germ hU hx ht), fun z hz ↦
    ⟨fun s s' ↦ sub_eq_zero.1 ?_⟩⟩
  have hzU : z ∈ U := W.basicOpen_le t hz
  obtain ⟨n, c, hc, hn⟩ := exists_germ_smul_eq_germ F hU hzU (s - s')
  obtain ⟨b, hb⟩ := h n
  rw [smul_zero] at hb
  have h1 := (germ_smul F hzU t n).symm.trans ((congrArg _ hb).trans (map_zero _))
  rw [← hn] at h1
  exact ((isUnit_germ hU hzU hc).smul_eq_zero).1
    ((((W.mem_basicOpen t z hzU).1 hz).smul_eq_zero).1 h1)

omit [IsLocallyNoetherian W] [F.IsCoherent] in
/-- If every section over the affine open subset `U` is a multiple of `m` after multiplication with
`t`, then `m` generates the sections over $U_t$. -/
private theorem exists_smul_map_eq [F.IsQuasicoherent] {U : W.Opens} (hU : IsAffineOpen U)
    {t : Γ(W, U)} {m : Γ(F, U)} (h : ∀ n : Γ(F, U), ∃ b : Γ(W, U), t • n = b • m)
    (n : Γ(F, W.basicOpen t)) : ∃ b : Γ(W, W.basicOpen t),
      b • F.presheaf.map (homOfLE (W.basicOpen_le t)).op m = n := by
  let i : W.basicOpen t ⟶ U := homOfLE (W.basicOpen_le t)
  let := moduleOfLE F (W.basicOpen_le t)
  have hloc : IsLocalizedModule (.powers t) (restrictₗ F (W.basicOpen_le t)) :=
    isLocalizedModule_restrictₗ F hU t rfl (W.basicOpen_le t)
  obtain ⟨⟨n', s⟩, hs⟩ := hloc.surj n
  obtain ⟨b, hb⟩ := h n'
  obtain ⟨k, hk⟩ := s.2
  let ρ := W.presheaf.map i.op
  have htu : IsUnit (ρ t) := W.toRingedSpace.isUnit_res_basicOpen t
  have hs' : ρ s.1 • n = F.presheaf.map i.op n' := hs
  have hu : IsUnit (ρ t * ρ s.1) := htu.mul (by rw [← hk, map_pow]; exact htu.pow k)
  refine ⟨↑hu.unit⁻¹ * ρ b, ?_⟩
  have h1 : (ρ t * ρ s.1) • n = ρ b • F.presheaf.map i.op m := by
    rw [mul_smul, hs']
    exact (F.map_smul i t n').symm.trans ((congrArg _ hb).trans (F.map_smul i b m))
  exact (mul_smul _ _ _).trans ((congrArg _ h1.symm).trans ((smul_smul _ _ _).trans
    ((congrArg (· • n) hu.val_inv_mul).trans (one_smul _ n))))

/-- A coherent module on an integral scheme whose stalk at `x` is free of rank one is free of rank
one over an affine open neighbourhood of `x`, inside any given one. -/
theorem exists_isAffineOpen_bijective_smul [AlgebraicGeometry.IsIntegral W] {x : W} {O : W.Opens}
    (hO : x ∈ O)
    (e : Nonempty ((modulesStalkFunctor W x).obj F ≅
      ModuleCat.of (W.presheaf.stalk x) (W.presheaf.stalk x))) :
    ∃ U : W.Opens, IsAffineOpen U ∧ x ∈ U ∧ U ≤ O ∧
      ∃ g : Γ(F, U), Function.Bijective fun b : Γ(W, U) ↦ b • g := by
  have := (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).1
  obtain ⟨e⟩ := e
  obtain ⟨U, hU, hx, hUO⟩ := exists_isAffineOpen_mem_and_subset (X := W) hO
  let g : (modulesStalkFunctor W x).obj F := e.inv (1 : W.presheaf.stalk x)
  have hg (a : W.presheaf.stalk x) : e.hom (a • g) = a :=
    (e.hom.hom.map_smul a g).trans ((congrArg (a • ·) (e.inv_hom_id_apply _)).trans (mul_one a))
  have hspan (s : (modulesStalkFunctor W x).obj F) : ∃ a : W.presheaf.stalk x, a • g = s :=
    ⟨e.hom s, e.toLinearEquiv.injective (hg _)⟩
  obtain ⟨m, c, hc, hm⟩ := exists_germ_smul_eq_germ F hU hx g
  have hcu := isUnit_germ hU hx hc
  obtain ⟨t, ht, h⟩ := exists_forall_smul_eq_smul hU hx m (Submodule.eq_top_iff'.2 fun s ↦ by
    obtain ⟨a, rfl⟩ := hspan s
    refine Submodule.mem_span_singleton.2 ⟨a * ↑hcu.unit⁻¹, ?_⟩
    refine (congrArg _ hm.symm).trans ((smul_smul (a * ↑hcu.unit⁻¹) _ g).trans ?_)
    rw [mul_assoc, hcu.val_inv_mul, mul_one])
  have hxt : x ∈ W.basicOpen t := (W.mem_basicOpen t x hx).2 (isUnit_germ hU hx ht)
  let i : W.basicOpen t ⟶ U := homOfLE (W.basicOpen_le t)
  refine ⟨_, hU.basicOpen t, hxt, (W.basicOpen_le t).trans hUO, F.presheaf.map i.op m, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero (LinearMap.toSpanSingleton Γ(W, W.basicOpen t) _
      (F.presheaf.map i.op m))).2 fun b hb ↦ ?_
    refine germ_injective_of_isIntegral W x hxt ((?_ : _ = (0 : W.presheaf.stalk x)).trans
      (map_zero _).symm)
    have h1 := (germ_smul F hxt b _).symm.trans ((congrArg _ hb).trans (map_zero _))
    rw [TopCat.Presheaf.germ_res_apply, ← hm] at h1
    have h2 := (hg _).symm.trans ((congrArg e.hom ((mul_smul _ _ _).trans h1)).trans (map_zero _))
    exact (hcu.mul_left_eq_zero).1 h2
  · exact exists_smul_map_eq F hU h

omit [IsLocallyNoetherian W] in
/-- A generator of the stalk of a quasi-coherent module comes from a section over a given affine
neighbourhood. -/
theorem exists_span_germ_eq_top {O : W.Opens} (hO : IsAffineOpen O) {x : W} (hx : x ∈ O)
    (F : W.Modules) [F.IsQuasicoherent] {t : (modulesStalkFunctor W x).obj F}
    (ht : Submodule.span (W.presheaf.stalk x) {t} = ⊤) :
    ∃ n : Γ(F, O), Submodule.span (M := (modulesStalkFunctor W x).obj F) (W.presheaf.stalk x)
      {F.presheaf.germ O x hx n} = ⊤ := by
  obtain ⟨n, c, hc, hn⟩ := exists_germ_smul_eq_germ F hO hx t
  exact ⟨n, hn ▸ (Submodule.span_singleton_smul_eq (isUnit_germ hO hx hc) t).trans ht⟩

omit [IsLocallyNoetherian W] in
/-- A free generator of the sections over an affine open subset generates the stalks. -/
theorem span_germ_eq_top_of_bijective_smul (F : W.Modules) [F.IsQuasicoherent] {U : W.Opens}
    (hU : IsAffineOpen U) {a₀ : Γ(F, U)} (ha₀ : Function.Bijective fun b : Γ(W, U) ↦ b • a₀)
    {z : W} (hz : z ∈ U) : Submodule.span (M := (modulesStalkFunctor W z).obj F)
      (W.presheaf.stalk z) {F.presheaf.germ U z hz a₀} = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun a ↦ Submodule.mem_span_singleton.2 ?_
  obtain ⟨a', c, hc, h⟩ := exists_germ_smul_eq_germ F hU hz a
  obtain ⟨b, rfl⟩ := ha₀.2 a'
  obtain ⟨v, hv⟩ := isUnit_germ hU hz hc
  refine ⟨↑v⁻¹ * W.presheaf.germ U z hz b, ((mul_smul _ _ _).trans ?_)⟩
  refine (congrArg (fun y : (modulesStalkFunctor W z).obj F ↦
    (↑v⁻¹ : W.presheaf.stalk z) • y) ((germ_smul F hz b a₀).symm.trans h.symm)).trans ?_
  exact (smul_smul _ _ _).trans ((congrArg (· • a) (hv ▸ v.inv_mul)).trans (one_smul _ a))

omit [IsLocallyNoetherian W] in
/-- An element of the stalk at `y`, computed from an element of the stalk at `x` up to a unit
of the local ring at `x`. -/
theorem eq_smul_specializationMap_of_smul_eq {N : W.Modules} {y x : W} (h : y ⤳ x)
    (v : (W.presheaf.stalk x)ˣ) {w a : W.presheaf.stalk y}
    (hw : w = W.presheaf.stalkSpecializes h v)
    {t : (modulesStalkFunctor W y).obj N} {n : (modulesStalkFunctor W x).obj N}
    (ht : w • t = a • specializationMap N h n) :
    t = a • specializationMap N h ((↑v⁻¹ : W.presheaf.stalk x) • n) := by
  have h1 : W.presheaf.stalkSpecializes h (↑v⁻¹ : W.presheaf.stalk x) * w = 1 := by
    rw [hw, ← map_mul, v.inv_mul, map_one]
  rw [specializationMap_smul, smul_comm, ← ht, smul_smul, h1, one_smul]

end AlgebraicGeometry.Scheme.Modules
