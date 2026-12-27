/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorSheaf.Invertible
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Basic
public import StacksFrontier.AlgebraicGeometry.NormInvertible.Recognition
public import StacksFrontier.AlgebraicGeometry.NormInvertible.TensorGenerator
public import StacksFrontier.AlgebraicGeometry.Chow.VoevodskyNilpotence.NormGroupTensorChart

/-!
# Sums and pullbacks of Cartier divisors

For locally principal divisors `D` and `D'` the sheaf of $D + D'$ is
$\mathcal{O}_W(D) \otimes \mathcal{O}_W(D')$, and the sheaf of a pullback $h^*D$ is
$h^*\mathcal{O}_W(D)$.

## Main results

* `AlgebraicGeometry.nonempty_iso_divisorSheaf`: a module with local generators whose transition
  functions are those of local equations of `D` is $\mathcal{O}_W(D)$.
* `AlgebraicGeometry.nonempty_tensor_divisorSheaf_iso`: the sheaf of a sum.
* `AlgebraicGeometry.nonempty_pullback_divisorSheaf_iso`: the sheaf of a pullback.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 and
  Remark 9.5 (3).
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Order
open Stacks.SheafOfModules

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

/-! ### Recognition of the sheaf of a divisor -/

/-- **A module with local generators whose transition functions are those of local equations of
`D`** is isomorphic to $\mathcal{O}_W(D)$. -/
theorem nonempty_iso_divisorSheaf {D : AlgebraicCycle W ℤ} (L : W.Modules) (U : W → W.Opens)
    (hU : ∀ x, x ∈ U x) (s : ∀ x, GeneratorSections W.toRingedSpace L (U x))
    (ψ : W → W.GenericFunctions) (hψ : ∀ x, IsLocalEquation D.toRat 1 (U x) (ψ x))
    (h : ∀ (x y : W) (A : W.Opens) (hx : A ≤ U x) (hy : A ≤ U y) (r : Γ(W, A)),
      r = (generatorRatioUnit (X := W.toRingedSpace) L A (generatorRestrict L hy (s y))
        (generatorRestrict L hx (s x))).val →
      ∀ (η : genericPoints W) (hη : η.1 ∈ A), W.presheaf.germ A η.1 hη r * ψ x η = ψ y η) :
    Nonempty (L ≅ divisorSheaf D) := by
  choose a ha hbij using fun x ↦ (hψ x).exists_bijective_smul
  let t (x : W) : GeneratorSections W.toRingedSpace (divisorSheaf D) (U x) :=
    ⟨a x, fun V hV ↦ hbij x V hV⟩
  refine ⟨isoOfChartGenerators (X := W.toRingedSpace) L (divisorSheaf D) s t
    (fun x y A hx hy ↦ generatorRatioUnit_eq _ _ _ _ _ ?_) fun x _ ↦ Opens.mem_iSup.2 ⟨x, hU x⟩⟩
  let r : Γ(W, A) := (generatorRatioUnit (X := W.toRingedSpace) L A (generatorRestrict L hy (s y))
    (generatorRestrict L hx (s x))).val
  have e : (divisorSheaf D).presheaf.map (homOfLE hx).op (a x) =
      r • (divisorSheaf D).presheaf.map (homOfLE hy).op (a y) := by
    refine divisorSheaf_section_ext fun η hη ↦ ?_
    rw [divisorSheafValues_smul _ _ hη, divisorSheafValues_map _ _ hη,
      divisorSheafValues_map _ _ hη]
    have h1 := ha x η (hx hη)
    have h2 := ha y η (hy hη)
    have h3 := h x y A hx hy r rfl η hη
    linear_combination (W.presheaf.germ A η.1 hη r * divisorSheafValues D (U y) (a y) η) * h1 -
      divisorSheafValues D (U x) (a x) η * h2 -
        divisorSheafValues D (U x) (a x) η * divisorSheafValues D (U y) (a y) η * h3
  exact e

/-- The transition function of two local generators of $\mathcal{O}_W(D)$ is the quotient of the
local equations. -/
theorem germ_mul_eq_of_divisorSheafValues_mul_eq_one {D : AlgebraicCycle W ℤ} {U₁ U₂ A : W.Opens}
    {s₁ : GeneratorSections W.toRingedSpace (divisorSheaf D) U₁}
    {s₂ : GeneratorSections W.toRingedSpace (divisorSheaf D) U₂} {ψ₁ ψ₂ : W.GenericFunctions}
    (h₁ : A ≤ U₁) (h₂ : A ≤ U₂) {η : genericPoints W} (hη : η.1 ∈ A)
    (e₁ : divisorSheafValues D U₁ s₁.val η * ψ₁ η = 1)
    (e₂ : divisorSheafValues D U₂ s₂.val η * ψ₂ η = 1) {r : Γ(W, A)}
    (hr : r = (generatorRatioUnit (X := W.toRingedSpace) (divisorSheaf D) A
      (generatorRestrict _ h₂ s₂) (generatorRestrict _ h₁ s₁)).val) :
    W.presheaf.germ A η.1 hη r * ψ₁ η = ψ₂ η := by
  have e : (divisorSheaf D).presheaf.map (homOfLE h₁).op s₁.val =
      r • (divisorSheaf D).presheaf.map (homOfLE h₂).op s₂.val := by
    rw [hr, generatorRatioUnit_val]
    exact generatorRatio_spec (X := W.toRingedSpace) (divisorSheaf D) A
      (generatorRestrict _ h₂ s₂) (generatorRestrict _ h₁ s₁)
  have e' : divisorSheafValues D U₁ s₁.val η =
      W.presheaf.germ A η.1 hη r * divisorSheafValues D U₂ s₂.val η :=
    (divisorSheafValues_map (homOfLE h₁) s₁.val hη).symm.trans
      ((congrArg (divisorSheafValues D A · η) e).trans ((divisorSheafValues_smul r _ hη).trans
        (congrArg (W.presheaf.germ A η.1 hη r * ·)
          (divisorSheafValues_map (homOfLE h₂) s₂.val hη))))
  linear_combination (-(W.presheaf.germ A η.1 hη r) * ψ₁ η) * e₂ + ψ₂ η * e₁ - ψ₁ η * ψ₂ η * e'

/-! ### Sums -/

/-- The product of local equations is a local equation of the sum. -/
theorem IsLocalEquation.mul {D D' : AlgebraicCycle W ℚ} {n : ℕ} {U V : W.Opens}
    {ψ φ : W.GenericFunctions} (hψ : IsLocalEquation D n U ψ) (hφ : IsLocalEquation D' n V φ) :
    IsLocalEquation (D + D') n (U ⊓ V) (ψ * φ) where
  ne_zero := Scheme.isUnit_iff_forall_ne_zero.1 ((Scheme.isUnit_iff_forall_ne_zero.2 hψ.ne_zero).mul
    (Scheme.isUnit_iff_forall_ne_zero.2 hφ.ne_zero))
  mul_apply_eq x hx := by
    rw [Scheme.orderAt_mul (hψ.ne_zero _) (hφ.ne_zero _), Int.cast_add, ← hψ.mul_apply_eq x hx.1,
      ← hφ.mul_apply_eq x hx.2, ← mul_add]
    rfl

/-- **The sheaf of a sum**: $\mathcal{O}_W(D) \otimes \mathcal{O}_W(D') \cong
\mathcal{O}_W(D + D')$ for Cartier divisors `D` and `D'`. -/
theorem nonempty_tensor_divisorSheaf_iso {D D' : AlgebraicCycle W ℤ} (hD : D.IsLocallyPrincipal)
    (hD' : D'.IsLocallyPrincipal) :
    Nonempty (((Tensor.sheafTensor ⟨W.toRingedSpace.presheaf, W.toRingedSpace.IsSheaf⟩).obj
      (divisorSheaf D)).obj (divisorSheaf D') ≅ divisorSheaf (D + D')) := by
  choose U ψ hU hψ using hD
  choose U' ψ' hU' hψ' using hD'
  choose a ha hbij using fun x ↦ (hψ x).exists_bijective_smul
  choose a' ha' hbij' using fun x ↦ (hψ' x).exists_bijective_smul
  let s (x : W) : GeneratorSections W.toRingedSpace (divisorSheaf D) (U x) := ⟨a x, hbij x⟩
  let s' (x : W) : GeneratorSections W.toRingedSpace (divisorSheaf D') (U' x) := ⟨a' x, hbij' x⟩
  have hsum : (D + D').toRat = D.toRat + D'.toRat := by
    ext x
    exact Int.cast_add _ _
  refine nonempty_iso_divisorSheaf (W := W) _ (fun x ↦ U x ⊓ U' x) (fun x ↦ ⟨hU x, hU' x⟩)
    (fun x ↦ tmulGenerator (generatorRestrict _ inf_le_left (s x))
      (generatorRestrict _ inf_le_right (s' x))) (fun x ↦ ψ x * ψ' x)
    (fun x ↦ hsum ▸ (hψ x).mul (hψ' x)) fun x y A hx hy r hr η hη ↦ ?_
  let r₁ : Γ(W, A) := (generatorRatioUnit (X := W.toRingedSpace) (divisorSheaf D) A
    (generatorRestrict _ (hy.trans inf_le_left) (s y))
    (generatorRestrict _ (hx.trans inf_le_left) (s x))).val
  let r₂ : Γ(W, A) := (generatorRatioUnit (X := W.toRingedSpace) (divisorSheaf D') A
    (generatorRestrict _ (hy.trans inf_le_right) (s' y))
    (generatorRestrict _ (hx.trans inf_le_right) (s' x))).val
  have h₁ : W.presheaf.germ A η.1 hη r₁ * ψ x η = ψ y η :=
    germ_mul_eq_of_divisorSheafValues_mul_eq_one _ _ hη (ha x η (hx hη).1) (ha y η (hy hη).1) rfl
  have h₂ : W.presheaf.germ A η.1 hη r₂ * ψ' x η = ψ' y η :=
    germ_mul_eq_of_divisorSheafValues_mul_eq_one _ _ hη (ha' x η (hx hη).2) (ha' y η (hy hη).2) rfl
  have key (z : W) (hz : A ≤ U z ⊓ U' z) := (tmulGenerator_restrict (X := W.toRingedSpace)
    (generatorRestrict _ inf_le_left (s z)) (generatorRestrict _ inf_le_right (s' z)) hz).trans
      (congrArg₂ tmulGenerator (generatorRestrict_trans _ inf_le_left hz (s z))
        (generatorRestrict_trans _ inf_le_right hz (s' z)))
  have e : r = r₁ * r₂ := hr.trans (congrArg Units.val
    ((congrArg₂ (generatorRatioUnit (X := W.toRingedSpace) _ A) (key y hy) (key x hx)).trans
      (generatorRatioUnit_tmulGenerator (X := W.toRingedSpace) _ _ _ _)))
  rw [e, map_mul, Pi.mul_apply, Pi.mul_apply, ← h₁, ← h₂]
  ring

/-! ### Pullbacks -/

variable [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
  (hh : Set.MapsTo h (genericPoints Y) (genericPoints W))

/-- The pullback of a Cartier divisor is Cartier. -/
theorem AlgebraicCycle.IsLocallyPrincipal.of_eq_ratCartierPullback {D : AlgebraicCycle W ℤ}
    {E : AlgebraicCycle Y ℤ}
    (hD : D.IsLocallyPrincipal) (hD' : IsRatCartier D.toRat)
    (hE : E.toRat = ratCartierPullback h hh hD') : E.IsLocallyPrincipal := fun y ↦ by
  obtain ⟨U, ψ, hU, hψ⟩ := hD (h y)
  exact ⟨h ⁻¹ᵁ U, _, hU, hE ▸ isLocalEquation_ratCartierPullback h hh hD' hψ⟩

/-- **The sheaf of a pullback**: $h^*\mathcal{O}_W(D) \cong \mathcal{O}_Y(h^*D)$ for a Cartier
divisor `D`. -/
theorem nonempty_pullback_divisorSheaf_iso {D : AlgebraicCycle W ℤ} {E : AlgebraicCycle Y ℤ}
    (hD : D.IsLocallyPrincipal) (hw : D.IsWeilDivisor) (hD' : IsRatCartier D.toRat)
    (hE : E.toRat = ratCartierPullback h hh hD') :
    Nonempty ((Scheme.Modules.pullback h).obj (divisorSheaf D) ≅ divisorSheaf E) := by
  have hL := (isInvertible_iff_algebraicGeometry _ _ (divisorSheaf D)).mpr
    ((isInvertibleModule_divisorSheaf_iff hw).2 hD)
  choose U ψ hU hψ using hD
  choose a ha hbij using fun x ↦ (hψ x).exists_bijective_smul
  let s (x : W) : GeneratorSections W.toRingedSpace (divisorSheaf D) (U x) := ⟨a x, hbij x⟩
  refine nonempty_iso_divisorSheaf (W := Y) _ (fun y ↦ h ⁻¹ᵁ U (h y)) (fun y ↦ hU (h y))
    (fun y ↦ pullbackGenerator h (divisorSheaf D) hL (U (h y)) (s (h y)))
    (fun y ↦ h.genericPullback hh (ψ (h y)))
    (fun y ↦ hE ▸ isLocalEquation_ratCartierPullback h hh hD' (hψ (h y)))
    fun x y A hx hy r hr η hη ↦ ?_
  let V : W.Opens := U (h x) ⊓ U (h y)
  have hA : A ≤ h ⁻¹ᵁ V := le_inf hx hy
  have key (z : W) (hz : V ≤ U z) (hz' : A ≤ h ⁻¹ᵁ U z) :=
    (generatorRestrict_trans ((Scheme.Modules.pullback h).obj (divisorSheaf D))
      ((Opens.map h.base).map (homOfLE hz)).le hA (pullbackGenerator h _ hL (U z) (s z))).symm.trans
      (congrArg (generatorRestrict _ hA)
        (pullbackGenerator_restrict h (divisorSheaf D) hL hz (s z)))
  let r' : Γ(W, V) := (generatorRatioUnit (X := W.toRingedSpace) (divisorSheaf D) V
    (generatorRestrict _ inf_le_right (s (h y))) (generatorRestrict _ inf_le_left (s (h x)))).val
  have e : r = h.appLE V A hA r' := hr.trans (congrArg Units.val
    ((congrArg₂ (generatorRatioUnit (X := Y.toRingedSpace) _ A) (key _ inf_le_right hy)
      (key _ inf_le_left hx)).trans
        (Stacks.Divisors.generatorRatioUnit_restrict_pullbackGenerator h (divisorSheaf D) hL hA
          _ _)))
  have hη' : h η.1 ∈ V := hA hη
  have h₁ : W.presheaf.germ V (h η.1) hη' r' * ψ (h x) ⟨h η.1, hh η.2⟩ =
      ψ (h y) ⟨h η.1, hh η.2⟩ :=
    germ_mul_eq_of_divisorSheafValues_mul_eq_one (η := ⟨h η.1, hh η.2⟩) _ _ hη' (ha _ _ hη'.1)
      (ha _ _ hη'.2) rfl
  have h₂ : Y.presheaf.germ A η.1 hη r = h.stalkMap η.1 (W.presheaf.germ V (h η.1) hη' r') := by
    rw [e, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h.germ_stalkMap,
      Scheme.Hom.appLE, Category.assoc, Y.presheaf.germ_res]
  rw [h₂, h.genericPullback_apply, h.genericPullback_apply, ← map_mul, h₁]

end AlgebraicGeometry
