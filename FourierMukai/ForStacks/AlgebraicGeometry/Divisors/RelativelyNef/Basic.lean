/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatAmple.Basic
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Additive
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyNef.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Variety.CurveDegreeImage

/-!
# Pullbacks of relatively nef divisors

## Main results

* `AlgebraicGeometry.isRelativelyNef_iff`: it is enough to test one multiple $rD$ which is Cartier.
* `AlgebraicGeometry.IsRelativelyNef.ratCartierPullback_comp`: the pullback of a `π`-nef divisor
  under `h` is $(\pi \circ h)$-nef.
* `AlgebraicGeometry.isRelativelyNef_ratCartierPullback`: the pullback of a divisor under `h` is
  `h`-nef.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.4 and
  Remark 9.5 (3).

## Tags

nef divisor, degree, curve, pullback
-/

public section

open CategoryTheory TopologicalSpace Limits

universe u

namespace AlgebraicGeometry

variable {Y W X : Scheme.{u}} [IsNormal Y] [IsLocallyNoetherian Y]

/-- **One multiple is enough**: if $rD$ is Cartier for one $r > 0$, then `D` is `h`-nef if and only
if the degree of `D`, computed with this `r`, is nonnegative on every curve in a fibre of `h`. -/
theorem isRelativelyNef_iff (h : Y ⟶ W) [IsProper h] {D : AlgebraicCycle Y ℚ}
    {E : AlgebraicCycle Y ℤ} {r : ℕ} (hr : 0 < r) (hE : E.toRat = r • D) (hl : E.IsLocallyPrincipal)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 (divisorSheaf E)] :
    IsRelativelyNef h D ↔ ∀ (w : W) (C : Scheme.{u}) (i : C ⟶ h.fiber w) (_ : IsClosedImmersion i)
      (_ : IsIntegral C) (hC : topologicalKrullDim C = 1),
      0 ≤ relativeCurveDegree h E r i hC.le := by
  refine ⟨fun hD ↦ hD.2 r E hr hE hl ‹_›, fun hD ↦
    ⟨isRatCartier_iff_exists_isLocallyPrincipal.2 ⟨r, E, hr, hE, hl⟩, ?_⟩⟩
  intro r' E' hr' hE' hl' _ w C i _ _ hC
  rw [relativeCurveDegree_eq_of_toRat_eq h i hC.le hr' hr hE' hE hl' hl]
  exact hD w C i ‹_› ‹_› hC

variable [IsNormal W] [IsLocallyNoetherian W]

/-- The pullback of a Cartier divisor has integral coefficients. -/
theorem exists_toRat_eq_ratCartierPullback (h : Y ⟶ W)
    (hh : Set.MapsTo h (genericPoints Y) (genericPoints W)) {D : AlgebraicCycle W ℤ}
    (hD : D.IsLocallyPrincipal) (hD' : IsRatCartier D.toRat) :
    ∃ E : AlgebraicCycle Y ℤ, E.toRat = ratCartierPullback h hh hD' := by
  refine ⟨(ratCartierPullback h hh hD').roundDown, ?_⟩
  ext y
  obtain ⟨U, ψ, hU, hψ⟩ := hD (h y)
  have e := (isLocalEquation_ratCartierPullback h hh hD' hψ).mul_apply_eq y hU
  rw [Nat.cast_one, one_mul] at e
  rw [AlgebraicCycle.toRat_apply, AlgebraicCycle.roundDown_apply, e, Int.floor_intCast]

/-- For a `ℚ`-Cartier divisor `M` on `W` there are $r > 0$, the Cartier divisor $E = rM$ and the
Cartier divisor $E' = r h^*M$, and $\mathcal{O}_Y(E') \cong h^*\mathcal{O}_W(E)$. -/
theorem IsRatCartier.exists_pullback_divisorSheaf_iso (h : Y ⟶ W)
    (hh : Set.MapsTo h (genericPoints Y) (genericPoints W)) {M : AlgebraicCycle W ℚ}
    (hM : IsRatCartier M) :
    ∃ (r : ℕ) (E : AlgebraicCycle W ℤ) (E' : AlgebraicCycle Y ℤ), 0 < r ∧ E.toRat = r • M ∧
      E.IsLocallyPrincipal ∧ E'.toRat = r • ratCartierPullback h hh hM ∧ E'.IsLocallyPrincipal ∧
      Nonempty ((Scheme.Modules.pullback h).obj (divisorSheaf E) ≅ divisorSheaf E') := by
  obtain ⟨r, E, hr, hE, hl⟩ := isRatCartier_iff_exists_isLocallyPrincipal.1 hM
  have hE' : IsRatCartier E.toRat := hE ▸ hM.nsmul r
  obtain ⟨E', he⟩ := exists_toRat_eq_ratCartierPullback h hh hl hE'
  have key (F : AlgebraicCycle W ℚ) (hF : IsRatCartier F) (e : F = r • M) :
      ratCartierPullback h hh hF = r • ratCartierPullback h hh hM := by
    subst e
    exact ratCartierPullback_nsmul h hh hM r hF
  exact ⟨r, E, E', hr, hE, hl, he.trans (key _ hE' hE), hl.of_eq_ratCartierPullback h hh hE' he,
    nonempty_pullback_divisorSheaf_iso h hh hl hl.isWeilDivisor hE' he⟩

/-- **Remark 9.5 (3)** (`rem:vanishing-divisors`), the pullback of a nef divisor.

Source statement: "Next, let $h\colon Y \to W$ and $\pi\colon W \to X$ be proper morphisms of
Noetherian schemes. Suppose that $Y$ and $W$ are normal, $h$ is birational, and $M$ is a $\pi$-nef
$\mathbb{Q}$-Cartier divisor on $W$. Then $h^\ast M$ is $(\pi \circ h)$-nef".

It is enough that `h` maps generic points to generic points, so that the pullback is defined. -/
theorem IsRelativelyNef.ratCartierPullback_comp (h : Y ⟶ W) (π : W ⟶ X) [IsProper h] [IsProper π]
    (hh : Set.MapsTo h (genericPoints Y) (genericPoints W)) {M : AlgebraicCycle W ℚ}
    (hM : IsRelativelyNef π M) : IsRelativelyNef (h ≫ π) (ratCartierPullback h hh hM.1) := by
  obtain ⟨r, E, E', hr, hE, hl, hE', hl', ⟨e⟩⟩ := hM.1.exists_pullback_divisorSheaf_iso h hh
  have := hl.isInvertible_divisorSheaf
  have := hl'.isInvertible_divisorSheaf
  refine (isRelativelyNef_iff (h ≫ π) hr hE' hl').2 fun x C i _ _ hC ↦ ?_
  let g : (h ≫ π).fiber x ⟶ π.fiber x := pullback.lift ((h ≫ π).fiberι x ≫ h)
    ((h ≫ π).fiberToSpecResidueField x) (by
      rw [Category.assoc]
      exact (h ≫ π).fiber_fac x)
  have hg₁ : g ≫ π.fiberι x = (h ≫ π).fiberι x ≫ h := pullback.lift_fst _ _ _
  have hg₂ : g ≫ π.fiberToSpecResidueField x = (h ≫ π).fiberToSpecResidueField x :=
    pullback.lift_snd _ _ _
  let a : (Scheme.Modules.pullback (i ≫ (h ≫ π).fiberι x)).obj (divisorSheaf E') ≅
      (Scheme.Modules.pullback (i ≫ g)).obj
        ((Scheme.Modules.pullback (π.fiberι x)).obj (divisorSheaf E)) :=
    (Scheme.Modules.pullback _).mapIso e.symm ≪≫
      (Scheme.Modules.pullbackComp _ h).app _ ≪≫
      (Scheme.Modules.pullbackCongr (by rw [Category.assoc, Category.assoc, hg₁])).app _ ≪≫
      ((Scheme.Modules.pullbackComp (i ≫ g) (π.fiberι x)).app _).symm
  refine div_nonneg ?_ (Nat.cast_nonneg r)
  rw [invertibleCurveDegree_eq_of_iso _ _ hC.le a]
  refine Int.cast_nonneg (invertibleCurveDegree_pullback_nonneg (X.residueField x)
    (π.fiberToSpecResidueField x) (i ≫ g) _ (by rw [Category.assoc, hg₂]) hC _ ?_)
  intro C' i' _ _ hC'
  have h0 := hM.2 r E hr hE hl inferInstance x C' i' inferInstance inferInstance hC'
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  rw [relativeCurveDegree, ← zero_div (r : ℚ), div_le_div_iff_of_pos_right hr'] at h0
  let b : (Scheme.Modules.pullback i').obj
      ((Scheme.Modules.pullback (π.fiberι x)).obj (divisorSheaf E)) ≅
      (Scheme.Modules.pullback (i' ≫ π.fiberι x)).obj (divisorSheaf E) :=
    (Scheme.Modules.pullbackComp i' (π.fiberι x)).app (divisorSheaf E)
  rw [invertibleCurveDegree_eq_of_iso _ _ hC'.le b]
  exact_mod_cast h0

/-- **Remark 9.5 (3)** (`rem:vanishing-divisors`), the degree of a pullback on the fibres of `h`.

Source statement: "[…] let $C$ be an integral proper curve in the fiber
$Y \times_W \operatorname{Spec}(\kappa(w))$ of $h$ over a point $w \in W$. […] Hence, the degree of
$h^\ast M$ on $C$ is zero. Thus, $h^\ast M$ is also $h$-nef."

It is enough that `h` maps generic points to generic points, so that the pullback is defined, and
`M` can be any `ℚ`-Cartier divisor. -/
theorem isRelativelyNef_ratCartierPullback (h : Y ⟶ W) [IsProper h]
    (hh : Set.MapsTo h (genericPoints Y) (genericPoints W)) {M : AlgebraicCycle W ℚ}
    (hM : IsRatCartier M) : IsRelativelyNef h (ratCartierPullback h hh hM) := by
  obtain ⟨r, E, E', hr, hE, hl, hE', hl', ⟨e⟩⟩ := hM.exists_pullback_divisorSheaf_iso h hh
  have := hl.isInvertible_divisorSheaf
  have := hl'.isInvertible_divisorSheaf
  refine (isRelativelyNef_iff h hr hE' hl').2 fun w C i _ _ hC ↦ ?_
  let q : C ⟶ Spec (W.residueField w) := i ≫ h.fiberToSpecResidueField w
  let L := (Scheme.Modules.pullback (W.fromSpecResidueField w)).obj (divisorSheaf E)
  let a : (Scheme.Modules.pullback (i ≫ h.fiberι w)).obj (divisorSheaf E') ≅
      (Scheme.Modules.pullback q).obj L :=
    (Scheme.Modules.pullback _).mapIso e.symm ≪≫
      (Scheme.Modules.pullbackComp _ h).app _ ≪≫
      (Scheme.Modules.pullbackCongr (by
        rw [Category.assoc, Category.assoc, h.fiber_fac w])).app _ ≪≫
      ((Scheme.Modules.pullbackComp q (W.fromSpecResidueField w)).app _).symm
  rw [relativeCurveDegree, invertibleCurveDegree_eq_of_iso _ _ hC.le a,
    invertibleCurveDegree_pullback_eq_zero_of_forall_eq (W.residueField w) q hC.le q L default
      fun _ ↦ Subsingleton.elim _ _]
  simp

/-- **Remark 9.5 (3)** (`rem:vanishing-divisors`): the pullback of a `π`-nef divisor under a proper
birational morphism `h` is $(\pi \circ h)$-nef and `h`-nef.

Source statement: "Next, let $h\colon Y \to W$ and $\pi\colon W \to X$ be proper morphisms of
Noetherian schemes. Suppose that $Y$ and $W$ are normal, $h$ is birational, and $M$ is a $\pi$-nef
$\mathbb{Q}$-Cartier divisor on $W$. Then $h^\ast M$ is $(\pi \circ h)$-nef and $h$-nef." -/
@[paper Lan26m "rem:vanishing-divisors" "(3, nef)"]
theorem IsRelativelyNef.ratCartierPullback (h : Y ⟶ W) (π : W ⟶ X) [IsProper h] [IsProper π]
    (hh : IsBirational h) {M : AlgebraicCycle W ℚ} (hM : IsRelativelyNef π M) :
    IsRelativelyNef (h ≫ π) (ratCartierPullback h hh.bijOn.mapsTo hM.1) ∧
      IsRelativelyNef h (ratCartierPullback h hh.bijOn.mapsTo hM.1) :=
  ⟨hM.ratCartierPullback_comp h π _, isRelativelyNef_ratCartierPullback h _ hM.1⟩

end AlgebraicGeometry
