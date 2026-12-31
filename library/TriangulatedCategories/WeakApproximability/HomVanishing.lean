/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.WeakApproximability.Closure
public import TriangulatedCategories.WeakApproximability.Compactness

/-!
# Lemma 3.1(4): vanishing of `Hom` on the coproduct/extension envelope

Lemma 3.1(4) of

  P. Lank, B. Pauwels, *Gluing weak approximability along recollements*:
if `Hom(H⟦-k⟧, Y) = 0` for all `a ≤ k ≤ b`, then `Hom(X, Y) = 0` for every
`X ∈ ⟨H⟩^[a,b]`; and, when `H` is compact, the class `{Y : Hom(H, Y) = 0}` is
closed under small coproducts, extensions and direct summands
(`hom_zero_of_mem_envelope`, `homZeroRight_closed`).  Of the three closure properties of the
second claim, only the closure under coproducts uses compactness.

## Main definitions

* `DCAG.WeakApproximability.homZeroLeft`: Objects `X` for which every morphism `X ⟶ Y` is
  zero.

## Main results

* `DCAG.WeakApproximability.homZeroLeft_shift_iff`: `Hom(X⟦n⟧, Y) = 0` if and only if
  `Hom(X, Y⟦-n⟧) = 0`.
* `DCAG.WeakApproximability.hom_zero_of_mem_envelope`: Lemma 3.1(4), first part: If `H⟦-k⟧`
  has no nonzero maps to `Y` for `a ≤ k ≤ b`, then no object of `⟨H⟩^[a,b]` has a nonzero map to
  `Y`.
* `DCAG.WeakApproximability.instClosedUnderSmallCoproductsHomZeroRight`: Lemma 3.1(4),
  compactness part: for a compact object `H` (`IsCompactAb`), `{Y | Hom(H,Y) = 0}` is closed
  under small coproducts.
* `DCAG.WeakApproximability.homZeroRight_closed`: Lemma 3.1(4), compactness part, combined:
  If `H` is compact (`IsCompactAb`), then `{Y | Hom(H,Y) = 0}` is closed
  under small coproducts, extensions and direct summands.

## References

* [LP26, Lemma 3.1 (4)]
-/

@[expose] public section

namespace DCAG.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe w v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Objects `X` for which every morphism `X ⟶ Y` is zero. -/
def homZeroLeft (Y : C) : ObjectProperty C := fun X ↦ ∀ f : X ⟶ Y, f = 0

omit [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- `X` is in `homZeroLeft Y` if and only if every morphism `X ⟶ Y` is zero. -/
theorem homZeroLeft_iff {X Y : C} : homZeroLeft Y X ↔ ∀ f : X ⟶ Y, f = 0 :=
  .rfl

instance instIsClosedUnderIsomorphismsHomZeroLeft (Y : C) :
    (homZeroLeft Y).IsClosedUnderIsomorphisms where
  of_iso e h := by
    intro f
    rw [← cancel_epi e.hom, comp_zero]
    exact h _

/-- The objects `X` with `Hom(X, Y) = 0` are closed under coproducts. -/
instance instIsClosedUnderSmallCoproductsHomZeroLeft (Y : C) (J : Type w) :
    (homZeroLeft Y).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro X ⟨p⟩ f
    apply p.isColimit.hom_ext
    intro j
    rw [comp_zero]
    exact p.prop_diag_obj j _

instance instIsTriangulatedClosed₂HomZeroLeft (Y : C) :
    (homZeroLeft Y).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ ↦ by
    intro f
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ T hT f (h₁ _)
    rw [h₃ g, comp_zero])

instance instIsStableUnderRetractsHomZeroLeft (Y : C) :
    (homZeroLeft Y).IsStableUnderRetracts where
  of_retract r h := by
    intro f
    rw [← cancel_epi r.r, comp_zero]
    exact h _

omit [HasZeroObject C] [Pretriangulated C] in
/-- Every map `X⟦n⟧ ⟶ Y` is zero if and only if every map `X ⟶ Y⟦-n⟧` is. -/
theorem homZeroLeft_shift_iff (X Y : C) (n : ℤ) :
    homZeroLeft Y (X⟦n⟧) ↔ homZeroLeft (Y⟦-n⟧) X := by
  let e : (X⟦n⟧ ⟶ Y) ≃ (X ⟶ Y⟦-n⟧) := (shiftEquiv C n).toAdjunction.homEquiv X Y
  have he : e 0 = 0 := (Adjunction.homEquiv_unit ..).trans
    ((congrArg _ ((shiftFunctor C (-n)).map_zero (X⟦n⟧) Y)).trans comp_zero)
  exact ⟨fun h g ↦ (e.apply_symm_apply g).symm.trans ((congrArg e (h _)).trans he),
    fun h g ↦ e.injective ((h _).trans he.symm)⟩

/-- **Lemma 3.1(4)** (`lem:closures4`), first part. If `H⟦-k⟧` has no nonzero maps to `Y`
for `a ≤ k ≤ b`, then no object of `⟨H⟩^[a,b]` has a nonzero map to `Y`.
No compactness hypothesis is needed.

Source statement: Let $\mathcal{T}$ and $\mathcal{T}^\prime$ be triangulated categories which admit
small coproducts. Choose $H\in \mathcal{T}$ and integers $a\leq b$. […] Let $Y\in \mathcal{T}$. If
$\operatorname{Hom}(H[-k],Y)=0$ for all $a\leq k\leq b$, then $\operatorname{Hom}(X,Y)=0$ for all
$X\in \overline{\langle H\rangle}^{[a,b]}$. -/
@[paper LP26 "lem:closures4" "(first claim)"]
theorem hom_zero_of_mem_envelope {H X Y : C} {a b : ℤ}
    (h : ∀ k : ℤ, a ≤ k → k ≤ b → ∀ f : H⟦-k⟧ ⟶ Y, f = 0)
    (hX : envelope.{v} H a b X) : ∀ f : X ⟶ Y, f = 0 := by
  refine envelope_le_of_shiftInterval_le (Q := homZeroLeft Y) H a b ?_ X hX
  intro Z hZ
  obtain ⟨k, hak, hkb, ⟨e⟩⟩ := shiftInterval_iff.mp hZ
  refine homZeroLeft_iff.mpr fun f ↦ ?_
  rw [← cancel_epi e.inv, comp_zero]
  exact h k hak hkb _

instance instIsClosedUnderIsomorphismsHomZeroRight (H : C) :
    (homZeroRight H).IsClosedUnderIsomorphisms where
  of_iso e h := by
    refine homZeroRight_iff.mpr fun f ↦ ?_
    rw [← cancel_mono e.inv, zero_comp]
    exact homZeroRight_iff.mp h _

instance instIsTriangulatedClosed₂HomZeroRight (H : C) :
    (homZeroRight H).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT h₁ h₃ ↦ by
    refine homZeroRight_iff.mpr fun f ↦ ?_
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ T hT f (homZeroRight_iff.mp h₃ _)
    rw [homZeroRight_iff.mp h₁ g, zero_comp])

instance instIsStableUnderRetractsHomZeroRight (H : C) :
    (homZeroRight H).IsStableUnderRetracts where
  of_retract r h := by
    refine homZeroRight_iff.mpr fun f ↦ ?_
    rw [← cancel_mono r.i, zero_comp]
    exact homZeroRight_iff.mp h _

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [HasShift C ℤ] in
/-- **Lemma 3.1(4), compactness part: coproducts.** For a compact object `H`
(`IsCompactAb`), `{Y | Hom(H,Y) = 0}` is closed under small coproducts. -/
instance instClosedUnderSmallCoproductsHomZeroRight (H : C) [IsCompactAb.{w} H]
    (J : Type w) : (homZeroRight H).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    classical
    rintro Y ⟨p⟩
    refine homZeroRight_iff.mpr fun f ↦ ?_
    let c : Cofan fun j ↦ p.diag.obj ⟨j⟩ := Cofan.mk Y fun j ↦ p.ι.app ⟨j⟩
    have hc : IsColimit c :=
      ((IsColimit.precomposeInvEquiv Discrete.natIsoFunctor p.cocone).symm p.isColimit).ofIsoColimit
        (Cocone.ext (Iso.refl _) fun ⟨j⟩ ↦ by simp [c, Cofan.mk])
    obtain ⟨x, rfl⟩ := (bijective_sumMap_of_isColimit ‹IsCompactAb.{w} H› hc).surjective f
    have hx : x = 0 := DFinsupp.ext fun j ↦
      homZeroRight_iff.mp (p.prop_diag_obj ⟨j⟩) (x j)
    rw [hx, map_zero]

/-- **Lemma 3.1(4)** (`lem:closures4`), compactness part, combined. If `H` is compact
(`IsCompactAb`), then `{Y | Hom(H,Y) = 0}` is closed under
small coproducts, extensions and direct summands.

Source statement: Let $\mathcal{T}$ and $\mathcal{T}^\prime$ be triangulated categories which admit
small coproducts. Choose $H\in \mathcal{T}$ and integers $a\leq b$. […] If $H$ is compact, then
$\{Y\in \mathcal{T} : \operatorname{Hom}(H,Y)=0\}$ is closed under small coproducts, extensions, and
direct summands. -/
@[paper LP26 "lem:closures4" "(second claim)"]
theorem homZeroRight_closed (H : C) [IsCompactAb.{v} H] :
    (∀ J : Type v, (homZeroRight H).IsClosedUnderColimitsOfShape (Discrete J)) ∧
      (homZeroRight H).IsTriangulatedClosed₂ ∧
      (homZeroRight H).IsStableUnderRetracts :=
  ⟨instClosedUnderSmallCoproductsHomZeroRight H, inferInstance, inferInstance⟩

end DCAG.WeakApproximability
