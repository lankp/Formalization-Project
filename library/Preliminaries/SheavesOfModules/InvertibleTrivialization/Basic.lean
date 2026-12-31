/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleTrivialization/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CommutativeAlgebra.Module.IdealSmulTop
public import Preliminaries.ModulesOnSites.Sheaf.Invertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk

/-!
# Invertible modules are locally trivial

## Main results

* `DCAG.SheafOfModules.Invertible.bijective_smul_of_notMem_maximalIdeal_smul_top`: Let `M` be an
  invertible module over a local ring and `a` an element outside `𝔪 M`. Then `c ↦ c • a` is
  bijective.
* `DCAG.SheafOfModules.exists_tensorPairing_eq_unitSection`: Let `ψ : L ⊗ N ≅ 𝒪`. Every point has a
  neighbourhood with sections of `L` and `N` whose pairing is `1`.
* `DCAG.SheafOfModules.bijective_smul_germ_of_tensorPairing_eq_unitSection`: if the pairing of `a`
  and `b` is `1`, then so is that of their germs, and the germ of `a` is a basis of the stalk of
  `L`.
* `DCAG.SheafOfModules.bijective_smul_of_tensorPairing_eq_unitSection`: if the pairing of `a` and
  `b` over `W` is `1`, then `a` is a basis of `L` over every open subset of `W`.
* `DCAG.SheafOfModules.exists_bijective_smul_of_isInvertible`: on a ringed space whose stalks are
  local rings, an invertible module has a basis with one element near every point.
* `DCAG.SheafOfModules.exists_nonempty_linearEquiv_of_isInvertible`: on a ringed space whose stalks
  are local rings, every point has a neighbourhood `W` such that `L(V)` is free of rank one for all
  open `V ⊆ W`.
* `DCAG.SheafOfModules.Scheme.exists_nonempty_linearEquiv_of_isInvertible`: the same for a scheme.

## References

* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

open CategoryTheory TensorProduct Opposite TopologicalSpace AlgebraicGeometry IsLocalRing
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.SheafOfModules.Invertible

section LocalAlgebra

variable {R : Type u} [CommRing R] {M P : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P]

/-- Under an isomorphism of `M` with `R`, the submodule `𝔪 M` corresponds to `𝔪`. -/
theorem mem_maximalIdeal_smul_top_iff [IsLocalRing R] (e : M ≃ₗ[R] R) (a : M) :
    a ∈ maximalIdeal R • (⊤ : Submodule R M) ↔ e a ∈ maximalIdeal R := by
  have hmap : Submodule.map (e.symm : R →ₗ[R] M) (maximalIdeal R • (⊤ : Submodule R R))
      = maximalIdeal R • (⊤ : Submodule R M) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  rw [← hmap, Ideal.smul_top_eq_self]
  refine ⟨?_, fun h ↦ ⟨e a, h, e.symm_apply_apply a⟩⟩
  rintro ⟨r, hr, rfl⟩
  simpa using hr

/-- Let `M` be an invertible module over a local ring and `a` an element outside `𝔪 M`.  Then `c ↦ c
• a` is bijective. -/
theorem bijective_smul_of_notMem_maximalIdeal_smul_top [IsLocalRing R] [Module.Invertible R M]
    (a : M) (ha : a ∉ maximalIdeal R • (⊤ : Submodule R M)) :
    Function.Bijective fun c : R ↦ c • a := by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_module_invertible R M
  obtain ⟨v, hv⟩ : ∃ v, e a * v = 1 :=
    (notMem_maximalIdeal.1 (fun h ↦ ha ((mem_maximalIdeal_smul_top_iff e a).2 h))).exists_right_inv
  refine ⟨fun c c' h ↦ ?_, fun m ↦ ⟨e m * v, e.injective ?_⟩⟩
  · have h' : c * e a = c' * e a := by
      simpa only [map_smul, smul_eq_mul] using congrArg e h
    calc c = c * (e a * v) := by rw [hv, mul_one]
      _ = c' * e a * v := by rw [← mul_assoc, h']
      _ = c' * (e a * v) := by rw [mul_assoc]
      _ = c' := by rw [hv, mul_one]
  · rw [map_smul, smul_eq_mul, mul_assoc, mul_comm v (e a), hv, mul_one]

/-- A pairing `Θ : M ⊗ P ≃ R` satisfies `Θ (c • u ⊗ v) = c * Θ (u ⊗ v)`. -/
theorem pairing_smul_tmul (Θ : M ⊗[R] P ≃ₗ[R] R) (c : R) (u : M) (v : P) :
    Θ ((c • u) ⊗ₜ[R] v) = c * Θ (u ⊗ₜ[R] v) := by
  rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul]

end LocalAlgebra

end DCAG.SheafOfModules.Invertible

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}} [∀ x : X.carrier, IsLocalRing (ringStalk X x)]
  {L N : SheafOfModules.{u} (structureSheafRing X)}
  (ψ : (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (L)).obj
    (N)) ≅ SheafOfModules.unit (structureSheafRing X))

/-- Let `ψ : L ⊗ N ≅ 𝒪`.  Every point has a neighbourhood with sections of `L` and `N` whose pairing
is `1`. -/
theorem exists_tensorPairing_eq_unitSection (x : X.carrier) :
    ∃ (W : Opens X.carrier) (_ : x ∈ W) (a : L.val.obj (op W)) (b : N.val.obj (op W)),
      tensorPairing ψ W a b = unitSection X W := by
  have : Module.Invertible (ringStalk X x) (grpStalk X L.val x) := .left (stalkPairing ψ x)
  obtain ⟨e⟩ := Invertible.nonempty_linearEquiv_of_module_invertible
    (ringStalk X x) (grpStalk X L.val x)
  have hl : e.symm 1 ∉ maximalIdeal (ringStalk X x) •
      (⊤ : Submodule (ringStalk X x) (grpStalk X L.val x)) := by
    rw [Invertible.mem_maximalIdeal_smul_top_iff e, e.apply_symm_apply]
    exact fun h ↦ (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal _).ne_top h
  obtain ⟨n, hn⟩ := exists_tmul_eq_one (stalkPairing ψ x) (e.symm 1) hl
  obtain ⟨U, hxU, _, a, b, _, hga, hgb⟩ := exists_germs X x L.val N.val 0 (e.symm 1) n
  have hring : ringGerm X x U hxU (tensorPairing ψ U a b) = 1 := by
    rw [← stalkPairing_germ ψ x U hxU a b, hga, hgb, hn]
  have hgrp : grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x U hxU
      (tensorPairing ψ U a b)
      = grpGerm X (SheafOfModules.unit (structureSheafRing X)).val x ⊤ (Opens.mem_top x)
        (unitSection X ⊤) := by
    rw [← ringGerm_smul_unitGerm X x U hxU (tensorPairing ψ U a b), hring, one_smul, unitGerm]
  obtain ⟨W, hxW, iW, jW, hW⟩ := TopCat.Presheaf.germ_eq (C := AddCommGrpCat.{u})
    (SheafOfModules.unit (structureSheafRing X)).val.presheaf x hxU (Opens.mem_top x)
    (tensorPairing ψ U a b) (unitSection X ⊤) hgrp
  refine ⟨W, hxW, L.val.map iW.op a, N.val.map iW.op b, ?_⟩
  rw [← tensorPairing_res]
  exact hW.trans (map_one ((structureSheafRing X).obj.map jW.op).hom)

/-- If the pairing of `a` and `b` is `1`, then so is that of their germs, and the germ of `a` is a
basis of the stalk of `L`. -/
theorem bijective_smul_germ_of_tensorPairing_eq_unitSection {V : Opens X.carrier}
    (a : L.val.obj (op V)) (b : N.val.obj (op V)) (hab : tensorPairing ψ V a b = unitSection X V)
    (y : X.carrier) (hy : y ∈ V) :
    stalkPairing ψ y (grpGerm X L.val y V hy a ⊗ₜ[ringStalk X y] grpGerm X N.val y V hy b) = 1 ∧
      Function.Bijective fun c : ringStalk X y ↦ c • grpGerm X L.val y V hy a := by
  have h1 : stalkPairing ψ y
      (grpGerm X L.val y V hy a ⊗ₜ[ringStalk X y] grpGerm X N.val y V hy b) = 1 := by
    rw [stalkPairing_germ ψ y V hy a b, hab]
    exact map_one (ringGerm X y V hy)
  have : Module.Invertible (ringStalk X y) (grpStalk X L.val y) := .left (stalkPairing ψ y)
  exact ⟨h1, Invertible.bijective_smul_of_notMem_maximalIdeal_smul_top _
    (notMem_smul_of_tmul_eq_one (stalkPairing ψ y) _ _ h1)⟩

/-- If the pairing of `a` and `b` over `W` is `1`, then `a` is a basis of `L` over every open subset
of `W`. -/
theorem bijective_smul_of_tensorPairing_eq_unitSection (W : Opens X.carrier)
    (a : L.val.obj (op W)) (b : N.val.obj (op W)) (hab : tensorPairing ψ W a b = unitSection X W)
    (V : Opens X.carrier) (hVW : V ≤ W) :
    Function.Bijective fun c : X.presheaf.obj (op V) ↦
      c • (L.val.map (homOfLE hVW).op a) := by
  have hab' : tensorPairing ψ V (L.val.map (homOfLE hVW).op a) (N.val.map (homOfLE hVW).op b)
      = unitSection X V := by
    rw [← tensorPairing_res ψ (homOfLE hVW) a b, hab]
    exact map_one ((structureSheafRing X).obj.map (homOfLE hVW).op).hom
  set a' : L.val.obj (op V) := L.val.map (homOfLE hVW).op a with ha'
  set b' : N.val.obj (op V) := N.val.map (homOfLE hVW).op b with hb'
  constructor
  · intro c c' hc
    refine TopCat.Presheaf.section_ext (C := CommRingCat.{u}) ⟨X.presheaf, X.IsSheaf⟩ V c c'
      fun y hy ↦ ?_
    obtain ⟨h1, hbij⟩ := bijective_smul_germ_of_tensorPairing_eq_unitSection ψ a' b' hab' y hy
    refine hbij.1 (show ringGerm X y V hy c • _ = ringGerm X y V hy c' • _ from ?_)
    rw [← stalkModule_germ_smul X L.val y V hy c a', ← stalkModule_germ_smul X L.val y V hy c' a']
    exact congrArg (grpGerm X L.val y V hy) hc
  · intro m
    set c : X.presheaf.obj (op V) := tensorPairing ψ V m b' with hcdef
    refine ⟨c, ?_⟩
    refine TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u}) ⟨L.val.presheaf, L.isSheaf⟩ V _ m
      fun y hy ↦ ?_
    obtain ⟨h1, hbij⟩ := bijective_smul_germ_of_tensorPairing_eq_unitSection ψ a' b' hab' y hy
    obtain ⟨c₀, hc₀⟩ := hbij.2 (grpGerm X L.val y V hy m)
    have hc₀' : c₀ • grpGerm X L.val y V hy a' = grpGerm X L.val y V hy m := hc₀
    change grpGerm X L.val y V hy (c • a') = _
    rw [stalkModule_germ_smul X L.val y V hy c a', hcdef,
      ← stalkPairing_germ ψ y V hy m b', ← hc₀',
      Invertible.pairing_smul_tmul (stalkPairing ψ y) c₀ _ _, h1, mul_one]
    exact hc₀'

variable (L) in
/-- Let `L` be an invertible module on a ringed space whose stalks are local rings.  Every point has
a neighbourhood `W` with a section `a` that is a basis of `L` over every open subset of `W`. -/
theorem exists_bijective_smul_of_isInvertible
    [IsInvertible X.presheaf (structureSheafRing X).property L] (x : X.carrier) :
    ∃ (W : Opens X.carrier) (_ : x ∈ W) (a : L.val.obj (op W)),
      ∀ (V : Opens X.carrier) (hVW : V ≤ W),
        Function.Bijective fun c : X.presheaf.obj (op V) ↦
          c • (L.val.map (homOfLE hVW).op a) := by
  obtain ⟨N, ⟨ψ⟩⟩ := (isInvertible_iff_exists_tensor_iso_unit
    (O := X.presheaf) (hO := (structureSheafRing X).property) L).mp ‹_›
  obtain ⟨W, hxW, a, b, hab⟩ := exists_tensorPairing_eq_unitSection ψ x
  exact ⟨W, hxW, a, fun V hVW ↦
    bijective_smul_of_tensorPairing_eq_unitSection ψ W a b hab V hVW⟩

variable (L) in
/-- Let `L` be an invertible module on a ringed space whose stalks are local rings.  Every point has
a neighbourhood `W` such that `L(V)` is free of rank one for all open `V ⊆ W`. -/
theorem exists_nonempty_linearEquiv_of_isInvertible
    [IsInvertible X.presheaf (structureSheafRing X).property L] (x : X.carrier) :
    ∃ (W : Opens X.carrier), x ∈ W ∧ ∀ V : Opens X.carrier, V ≤ W →
      Nonempty (L.val.obj (op V) ≃ₗ[X.presheaf.obj (op V)] X.presheaf.obj (op V)) := by
  obtain ⟨W, hxW, a, ha⟩ := exists_bijective_smul_of_isInvertible L x
  refine ⟨W, hxW, fun V hVW ↦ ⟨(LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (X.presheaf.obj (op V)) (L.val.obj (op V))
      (L.val.map (homOfLE hVW).op a)) (ha V hVW)).symm⟩⟩

/-- Let `L` be an invertible module on a scheme.  Every point has a neighbourhood `W` such that
`Γ(V, L)` is free of rank one for all open `V ⊆ W`. -/
theorem Scheme.exists_nonempty_linearEquiv_of_isInvertible (Y : Scheme.{u}) (L : Y.Modules)
    [IsInvertible Y.presheaf (structureSheafRing Y.toRingedSpace).property L] (x : Y) :
    ∃ W : Opens Y, x ∈ W ∧ ∀ V : Opens Y, V ≤ W →
      Nonempty (Γ(L, V) ≃ₗ[Γ(Y, V)] Γ(Y, V)) := by
  have : ∀ z : Y.toRingedSpace.carrier, IsLocalRing (ringStalk Y.toRingedSpace z) :=
    fun z ↦ Y.isLocalRing z
  exact DCAG.SheafOfModules.exists_nonempty_linearEquiv_of_isInvertible
    (X := Y.toRingedSpace) L x

end DCAG.SheafOfModules

end
