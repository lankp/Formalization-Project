/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SheavesOfModules.PicardGroup.Pullback
public import SchemeTheory.Divisors.DivisorSheaf.Operations
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.ModuleOrder.Basic
public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator
import SchemeTheory.Divisors.DivisorSheaf.UnitSection

/-!
# The divisor of a rational section of an invertible sheaf

Let `L` be an invertible sheaf on a normal locally Noetherian scheme `W`, and `s` a rational section
of `L`, nonzero on every component.  If `D` is the divisor of `s`, whose coefficient at a prime
divisor is the order of `s` along it, then $L \cong \mathcal{O}_W(D)$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_iso_divisorSheaf_of_isOrderAt`.

## References

* [GW20] U. Görtz, T. Wedhorn, *Algebraic Geometry I: Schemes*, 2nd ed., Chapter 11.
-/

public section

open CategoryTheory TopologicalSpace Opposite Order
open DCAG.SheafOfModules DCAG.ModuleSkyscraper

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {W : Scheme.{u}}

/-- The germ at `x` of a local generator generates the stalk. -/
private theorem span_germ_eq_top_of_forall_bijective_smul {L : W.Modules} {U : W.Opens}
    {a : Γ(L, U)} (ha : ∀ (V : W.Opens) (hVU : V ≤ U),
      Function.Bijective fun c : Γ(W, V) ↦ c • L.presheaf.map (homOfLE hVU).op a)
    {x : W} (hx : x ∈ U) : Submodule.span (W.presheaf.stalk x)
      {(L.presheaf.germ U x hx a : (modulesStalkFunctor W x).obj L)} = ⊤ :=
  Submodule.eq_top_iff'.2 fun z ↦ by
    obtain ⟨r, hr⟩ := exists_smul_germ_eq_of_forall_surjective_smul
      (fun V hVU ↦ (ha V hVU).2) hx z
    exact Submodule.mem_span_singleton.2 ⟨r, hr.symm⟩

/-- The coordinates of a nonzero element of a module at a generic point with respect to two
generators differ by the ratio of the generators. -/
private theorem mul_eq_of_eq_smul [IsNormal W] {η : W} (hη : η ∈ genericPoints W) {M : Type*}
    [AddCommGroup M] [Module (W.presheaf.stalk η) M] {s m m' : M} {p q r : W.presheaf.stalk η}
    (hs : s ≠ 0) (hp : s = p • m') (hq : s = q • m) (hr : m' = r • m) : r * p = q := by
  refine sub_eq_zero.1 (eq_zero_of_smul_eq_zero_of_mem_genericPoints hη (m := m) ?_
    fun h0 ↦ hs (by rw [hq, h0, smul_zero]))
  rw [sub_smul, sub_eq_zero, mul_comm, mul_smul, ← hr, ← hp, hq]

variable [IsNormal W] [IsLocallyNoetherian W] {L : W.Modules} {D : AlgebraicCycle W ℤ}
  {σ : ∀ η : genericPoints W, (modulesStalkFunctor W η.1).obj L}

/-- The coordinate of a rational section with respect to a local generator is a local equation of
its divisor. -/
private theorem exists_isLocalEquation_of_isOrderAt (hσ : ∀ η, σ η ≠ 0) (hD : D.IsWeilDivisor)
    (h : ∀ x : W, coheight x = 1 → IsOrderAt L x (σ (W.componentGenericPoint x)) (D x))
    {U : W.Opens} {a : Γ(L, U)} (ha : ∀ (V : W.Opens) (hVU : V ≤ U),
      Function.Bijective fun c : Γ(W, V) ↦ c • L.presheaf.map (homOfLE hVU).op a) :
    ∃ ψ : W.GenericFunctions, IsLocalEquation D.toRat 1 U ψ ∧
      ∀ (η : genericPoints W) (hη : η.1 ∈ U),
        σ η = ψ η • (L.presheaf.germ U η.1 hη a : (modulesStalkFunctor W η.1).obj L) := by
  classical
  have key (η : genericPoints W) : ∃ c : W.presheaf.stalk η.1, c ≠ 0 ∧ ∀ hη : η.1 ∈ U,
      σ η = c • (L.presheaf.germ U η.1 hη a : (modulesStalkFunctor W η.1).obj L) := by
    by_cases hη : η.1 ∈ U
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
        (span_germ_eq_top_of_forall_bijective_smul ha hη ▸ Submodule.mem_top : σ η ∈ _)
      exact ⟨c, fun h0 ↦ hσ η (hc.symm.trans (h0 ▸ zero_smul _ _)), fun _ ↦ hc.symm⟩
    · exact ⟨1, one_ne_zero, fun h ↦ absurd h hη⟩
  choose ψ h0 hψ using key
  refine ⟨ψ, ⟨h0, fun x hx ↦ ?_⟩, hψ⟩
  rw [Nat.cast_one, one_mul, AlgebraicCycle.toRat_apply]
  by_cases h1 : coheight x = 1
  · have hη := (W.componentGenericPoint_specializes x).mem_open U.isOpen hx
    refine congrArg _ ((h x h1).unique (hσ _) ⟨_, ψ,
      span_germ_eq_top_of_forall_bijective_smul ha hx,
      h0 _, (hψ _ hη).trans (congrArg _ ?_), rfl⟩)
    exact (TopCat.Presheaf.germ_stalkSpecializes_apply L.presheaf hx
      (W.componentGenericPoint_specializes x) a).symm
  · rw [Scheme.orderAt_of_coheight_ne_one ψ h1, not_not.1 fun h' ↦ h1 (hD h')]

/-- **The invertible sheaf of the divisor of a rational section.**  Let `σ` be a rational section of
an invertible sheaf `L` on a normal locally Noetherian scheme, nonzero on every component, and `D`
the Weil divisor whose coefficient at a prime divisor is the order of `σ`.  Then
$L \cong \mathcal{O}_W(D)$. -/
theorem nonempty_iso_divisorSheaf_of_isOrderAt (hL : DCAG.Ample.IsInvertibleModule W L)
    (hσ : ∀ η, σ η ≠ 0) (hD : D.IsWeilDivisor)
    (h : ∀ x : W, coheight x = 1 → IsOrderAt L x (σ (W.componentGenericPoint x)) (D x)) :
    Nonempty (L ≅ divisorSheaf D) := by
  choose U hU a ha using isInvertibleModule_iff_exists_bijective_smul.1 hL
  choose ψ hψ hψσ using fun x ↦ exists_isLocalEquation_of_isOrderAt hσ hD h (ha x)
  refine nonempty_iso_divisorSheaf L U hU (fun x ↦ ⟨a x, ha x⟩) ψ hψ
    fun x y A hx hy r hr η hη ↦ ?_
  have e : L.presheaf.map (homOfLE hx).op (a x) = r • L.presheaf.map (homOfLE hy).op (a y) := by
    rw [hr.trans (generatorRatioUnit_val (X := W.toRingedSpace) L A _ _)]
    exact generatorRatio_spec (X := W.toRingedSpace) L A
      (generatorRestrict _ hy ⟨a y, ha y⟩) (generatorRestrict _ hx ⟨a x, ha x⟩)
  have e' : (L.presheaf.germ (U x) η.1 (hx hη) (a x) : (modulesStalkFunctor W η.1).obj L) =
      W.presheaf.germ A η.1 hη r •
        (L.presheaf.germ (U y) η.1 (hy hη) (a y) : (modulesStalkFunctor W η.1).obj L) := by
    rw [← TopCat.Presheaf.germ_res_apply L.presheaf (homOfLE hx) η.1 hη (a x), e,
      ← TopCat.Presheaf.germ_res_apply L.presheaf (homOfLE hy) η.1 hη (a y)]
    exact DCAG.ModuleStalk.germ_smul ..
  exact mul_eq_of_eq_smul η.2 (hσ η) (hψσ x η (hx hη)) (hψσ y η (hy hη)) e'

end AlgebraicGeometry.Scheme.Modules
