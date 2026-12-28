/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.LocalBase
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.Excellent
public import StacksFrontier.AlgebraicGeometry.Properties.Regular
public import StacksFrontier.RingTheory.KrullDimension.SystemOfParameters.Regular
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.RegularParameters
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Pullback
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Sections
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.SpecToStalk
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.LocalEquation
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Regular
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.Pullback
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.Denominator
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Existence
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.MaximallyDominating
import FourierMukai.ForStacks.AlgebraicGeometry.Properties.Excellent
import FourierMukai.ForStacks.RingTheory.RegularLocalRing.ParameterProduct
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.GenericFibreStalk
import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr
import StacksFrontier.AlgebraicGeometry.Properties.RegularCharacterization

/-!
# Discrepancies of a pair with strict normal crossings

Let `W` be a regular excellent Noetherian scheme, $\Delta = \sum_i d_iD_i$ a `ℚ`-divisor with strict
normal crossings support and $d_i \le 1$, and `F` an exceptional prime divisor of a proper
birational morphism $h \colon Y \to W$.  Then $a(F, W, \Delta)$ is at least one of the numbers 1,
$1 - d_i$ and $1 - d_i - d_j$, where $D_i$ and $D_j$ are different components which contain the
generic point of $h(F)$.  Hence, all discrepancies are greater than $-1$ if all coefficients are
less than one.

## Main results

* `AlgebraicGeometry.exists_sum_mul_sub_one_le_discrepancy`: $a(F, W, \Delta) \ge
  \sum_k (1 - d_k)v(x_k) - 1$ for a regular system of parameters $x_k$.
* `AlgebraicGeometry.exists_le_discrepancy`: the lower bound.
* `AlgebraicGeometry.neg_one_lt_discrepancy_of_isRegular`: [Lan26m, Lemma 9.13 (2)].

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.13 (2).
* [Kol13] J. Kollár, *Singularities of the minimal model program*, 2.10 and Corollary 2.11.

## Tags

discrepancy, strict normal crossings, klt
-/

public section

open CategoryTheory IsDiscreteValuationRing IsLocalRing Order
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y]
  {ω : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}

/-- The inequality `sum_sub_one_le_discrepancy_of_isRegularLocalRing` in terms of the rational
functions on $\operatorname{Spec} R$ defined by the parameters. -/
private theorem sum_orderAt_sub_one_le_discrepancy_of_isRegularLocalRing {R : CommRingCat.{u}}
    [IsRegularLocalRing R] (hR : IsExcellent R) [IsNormal (Spec R)] [IsNoetherian (Spec R)]
    {ω : quasiCoherentDerivedCategory (Spec R)} (h : Y ⟶ Spec R) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (h0 : IsRatCartier (logCanonicalDivisor hω s 0)) {xs : List R}
    (hxs : IsRegularSystemOfParametersList xs) {y : Y} (hy : coheight y = 1)
    (hy' : h y = closedPoint R) (ψ : Fin xs.length → (Spec R).GenericFunctionsˣ)
    (hψ : ∀ i, (ψ i : (Spec R).GenericFunctions) ((Spec R).componentGenericPoint (closedPoint R)) =
      (Spec R).presheaf.germ ⊤ _ trivial ((Scheme.ΓSpecIso R).inv (xs.get i))) :
    (∑ i, Y.orderAt (h.genericPullback hh.isMaximallyDominating (ψ i)) y : ℚ) - 1 ≤
      discrepancy h hh hω s h0 y := by
  have := IsRegularLocalRing.isDomain R
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hy
  have : IsLocalHom (h.specToStalk y).hom := h.isLocalHom_specToStalk hy'
  have e (i) : (ψ i : (Spec R).GenericFunctions) =
      Scheme.Hom.specToGeneric (𝟙 (Spec R)) (xs.get i) := by
    funext η
    obtain rfl := Scheme.eq_componentGenericPoint (specializes_closedPoint η.1)
    refine (hψ i).trans ?_
    simp [Scheme.Hom.specToGeneric, Scheme.Hom.specToStalk]
  have hx0 (i) : h.specToStalk y (xs.get i) ≠ 0 := (map_ne_zero_iff _
    (hh.injective_specToStalk (R := R) y)).2 (hxs.prime_get i).ne_zero
  choose m hm using fun i ↦ ENat.ne_top_iff_exists.1 (mt addVal_eq_top_iff.1 (hx0 i))
  have key := sum_sub_one_le_discrepancy_of_isRegularLocalRing hR hxs.2
    (x := xs.get) (by simpa [Ideal.ofList] using hxs.1) h hh hω s h0 hy hy' fun i ↦ (hm i).symm
  refine .trans (le_of_eq ?_) key
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e, Scheme.Hom.genericPullback_specToGeneric, Category.comp_id,
    h.orderAt_specToGeneric _ hy (hm i).symm, Int.cast_natCast]

/-- The functions on $\operatorname{Spec}(\mathcal{O}_{W,w})$, compared with those on `W`. -/
private theorem stalkMap_fromSpecStalk_stalkSpecializes {W : Scheme.{u}} (w : W)
    (z : Spec (W.presheaf.stalk w)) (hz : W.fromSpecStalk w z ⤳ w) (x : W.presheaf.stalk w) :
    (W.fromSpecStalk w).stalkMap z (W.presheaf.stalkSpecializes hz x) =
      (Spec (W.presheaf.stalk w)).presheaf.germ ⊤ z trivial ((Scheme.ΓSpecIso _).inv x) := by
  obtain ⟨U, hU, a, rfl⟩ := W.presheaf.exists_germ_eq x
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
  refine (Scheme.Hom.germ_stalkMap_apply _ U z (hz.mem_open U.isOpen hU) a).trans ?_
  have e : (W.fromSpecStalk w).app U ≫ (Spec (W.presheaf.stalk w)).presheaf.germ _ z
      (hz.mem_open U.isOpen hU) = W.presheaf.germ U w hU ≫ (Scheme.ΓSpecIso _).inv ≫
        (Spec (W.presheaf.stalk w)).presheaf.germ ⊤ z trivial := by
    rw [Scheme.fromSpecStalk_app hU, Category.assoc, Category.assoc]
    exact congrArg (W.presheaf.germ U w hU ≫ (Scheme.ΓSpecIso _).inv ≫ ·)
      ((Spec (W.presheaf.stalk w)).presheaf.germ_res _ z _)
  exact ConcreteCategory.congr_hom e a

/-- The rational function on $\operatorname{Spec}(\mathcal{O}_{W,w})$ defined by an element `a` of
this ring is the pullback of the one on `W` defined by the germ `a`. -/
private theorem genericPullback_fromSpecStalk_apply (w : W)
    (hp : IsMaximallyDominating (W.fromSpecStalk w)) {ψ : W.GenericFunctions}
    {a : W.presheaf.stalk w} (hψ : ψ (W.componentGenericPoint w) =
      W.presheaf.stalkSpecializes (W.componentGenericPoint_specializes w) a) :
    (W.fromSpecStalk w).genericPullback hp ψ
        ((Spec (W.presheaf.stalk w)).componentGenericPoint (closedPoint (W.presheaf.stalk w))) =
      (Spec (W.presheaf.stalk w)).presheaf.germ ⊤ _ trivial ((Scheme.ΓSpecIso _).inv a) := by
  have key (η : genericPoints W) (hη : (η : W) ⤳ w) :
      ψ η = W.presheaf.stalkSpecializes hη a := by
    obtain rfl := Scheme.eq_componentGenericPoint hη
    exact hψ
  refine (Scheme.Hom.genericPullback_apply _ hp _ _).trans ?_
  rw [key ⟨_, _⟩ (by
    have := Set.mem_range_self (f := W.fromSpecStalk w) ((Spec
      (W.presheaf.stalk w)).componentGenericPoint (closedPoint (W.presheaf.stalk w))).1
    rwa [Scheme.range_fromSpecStalk] at this)]
  exact stalkMap_fromSpecStalk_stalkSpecializes _ _ _ _

/-- The inequality over the local ring of `W` at $h(y)$, in terms of the rational functions on `W`
defined by a regular system of parameters. -/
private theorem sum_orderAt_sub_one_le_discrepancy (hW : IsRegular W)
    (hW' : IsExcellentScheme W) (h : Y ⟶ W) [IsProper h]
    (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (h0 : IsRatCartier (logCanonicalDivisor hω s 0)) {y : Y} (hy : coheight y = 1)
    {xs : List (W.presheaf.stalk (h y))}
    (hxs : IsRegularSystemOfParametersList xs) (ψ : Fin xs.length → W.GenericFunctionsˣ)
    (hψ : ∀ i, (ψ i : W.GenericFunctions) (W.componentGenericPoint (h y)) =
      W.presheaf.stalkSpecializes (W.componentGenericPoint_specializes (h y)) (xs.get i)) :
    (∑ i, Y.orderAt (h.genericPullback hh.isMaximallyDominating (ψ i)) y : ℚ) - 1 ≤
      discrepancy h hh hω s h0 y := by
  obtain ⟨Y', _, _, p', h', _, hh', sq, y', hy₁, hy₂, _, key⟩ :=
    exists_discrepancy_fromSpecStalk_eq h hh hω s h0 y
  let p := W.fromSpecStalk (h y)
  have hR : IsRegularLocalRing (W.presheaf.stalk (h y)) :=
    (((isRegular_tfae W).out 1 2 rfl rfl).1 hW).2 (h y)
  have hp : IsMaximallyDominating p := isMaximallyDominating_of_flat p
  have hq : IsMaximallyDominating p' := by
    have : Flat p' := MorphismProperty.of_isPullback sq.flip inferInstance
    exact isMaximallyDominating_of_flat p'
  rw [← key 0 fun _ ↦ rfl]
  have hord (i) : Y'.orderAt
      (h'.genericPullback hh'.isMaximallyDominating (p.genericPullback hp (ψ i))) y' =
        Y.orderAt (h.genericPullback hh.isMaximallyDominating (ψ i)) y := by
    have h₁ : IsMaximallyDominating (h' ≫ p) := hh'.isMaximallyDominating.comp hp
    have h₂ : IsMaximallyDominating (p' ≫ h) := hq.comp hh.isMaximallyDominating
    rw [← Scheme.Hom.genericPullback_comp h' p _ _ h₁,
      Scheme.Hom.genericPullback_congr sq.w.symm h₁ h₂,
      Scheme.Hom.genericPullback_comp p' h hq hh.isMaximallyDominating,
      Scheme.orderAt_genericPullback, hy₁]
  simp only [← hord]
  refine sum_orderAt_sub_one_le_discrepancy_of_isRegularLocalRing (hW'.isExcellent_stalk _) h' hh'
    _ _ _ hxs ?_ hy₂ (fun i ↦ Units.map (p.genericPullback hp).toMonoidHom (ψ i)) fun i ↦ ?_
  · rw [← hy, ← hy₁]
    exact (coheight_apply_of_isIso_stalkMap p' y').symm
  · exact genericPullback_fromSpecStalk_apply _ hp (hψ i)

/-- The number $\sum_k (1 - d_k)v_k - 1$ is at least $1 - d_i - d_j$ for $i \ne j$, if all $d_k$ are
at most one and all $v_k$ at least one. -/
private theorem one_sub_sub_le_sum {ι : Type*} [Fintype ι] {d : ι → ℚ} (hd : ∀ i, d i ≤ 1)
    {v : ι → ℤ} (hv : ∀ i, 1 ≤ v i) {i j : ι} (hij : i ≠ j) :
    1 - d i - d j ≤ ∑ k, (1 - d k) * v k - 1 := by
  classical
  have h2 (k) : 1 - d k ≤ (1 - d k) * v k :=
    le_mul_of_one_le_right (sub_nonneg.2 (hd k)) (by exact_mod_cast hv k)
  have h3 : ∑ k ∈ {i, j}, (1 - d k) ≤ ∑ k, (1 - d k) * v k :=
    (Finset.sum_le_sum fun k _ ↦ h2 k).trans (Finset.sum_le_univ_sum_of_nonneg fun k ↦
      (sub_nonneg.2 (hd k)).trans (h2 k))
  rw [Finset.sum_pair hij] at h3
  linarith

/-- **The discrepancies of a divisor with strict normal crossings support** ([Kol13, 2.10]).  Let
`W` be regular and excellent, $\Delta$ a `ℚ`-divisor with strict normal crossings support and `y`
the generic point of an exceptional prime divisor.  There are integers $v_k \ge 1$, the orders at
`y` of a regular system of parameters of $\mathcal{O}_{W,h(y)}$ which contains equations of the
components of $\Delta$ through $h(y)$, such that $a(F, W, \Delta) \ge \sum_k (1 - d_k)v_k - 1$.
Here $d_k$ is the coefficient of the component with index `k`, and 0 if there is none; there are at
least two indices. -/
theorem exists_sum_mul_sub_one_le_discrepancy (hW : IsRegular W) (hW' : IsExcellentScheme W)
    (hΔ : Δ.IsWeilDivisor) (hsnc : HasStrictNormalCrossingsSupport Δ.closedSupport) (h : Y ⟶ W)
    [IsProper h] (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hs : IsRatCartier (logCanonicalDivisor hω s Δ)) {y : Y} (hy : h.IsExceptionalPoint y) :
    ∃ (n : ℕ) (e : {t : W // Δ t ≠ 0 ∧ t ⤳ h y} ↪ Fin n) (v : Fin n → ℤ), 2 ≤ n ∧
      (∀ k, 1 ≤ v k) ∧ ∑ k, (1 - Function.extend e (fun t ↦ Δ t.1) 0 k) * v k - 1 ≤
        discrepancy h hh hω s hs y := by
  have h0 : IsRatCartier (logCanonicalDivisor hω s 0) := isRatCartier_of_isRegular hW fun x hx ↦
    s.isWeilDivisor_divisor hω fun h' ↦ hx (by simp [logCanonicalDivisor_apply, h'])
  have hΔ' := isRatCartier_of_isRegular hW hΔ
  obtain ⟨rs, e, hrs, H⟩ :=
    exists_ratCartierPullback_apply_eq_sum h hh.isMaximallyDominating hW hΔ' hsnc y
  have hlen : 2 ≤ rs.length := by
    have h2 := hrs.2
    rw [ringKrullDim_stalk_eq_coheight] at h2
    have h3 : coheight (h y) = rs.length := by exact_mod_cast h2
    by_contra! h4
    exact hy.2 (mem_isoOpen_of_coheight_le_one h hh
      (h3.trans_le (by exact_mod_cast Nat.le_of_lt_succ h4)))
  have := (((isRegular_tfae W).out 1 2 rfl rfl).1 hW).2 (h y)
  choose ψ hψ using fun i ↦ Scheme.exists_units_apply_eq (W.componentGenericPoint (h y))
    (a := W.presheaf.stalkSpecializes (W.componentGenericPoint_specializes (h y)) (rs.get i))
    ((map_ne_zero_iff _ (Scheme.injective_stalkSpecializes_of_mem_genericPoints
      (Subtype.prop _) _)).2 (hrs.prime_get i).ne_zero)
  refine ⟨rs.length, e, fun i ↦ Y.orderAt (h.genericPullback hh.isMaximallyDominating (ψ i)) y,
    hlen,
    fun i ↦ Scheme.one_le_orderAt_genericPullback h _ hy.1 _
      (hrs.mem_maximalIdeal (List.get_mem _ _)) (hψ i), ?_⟩
  refine .trans (le_of_eq ?_) ((sub_le_sub_right (sum_orderAt_sub_one_le_discrepancy hW hW' h hh hω
    s h0 hy.1 hrs ψ hψ) _).trans_eq ((congrArg _ (H ψ hψ).symm).trans
      (discrepancy_eq_sub_ratCartierPullback h hh hω s h0 hΔ' hs y).symm))
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  ring

/-- **The lower bound of [Kol13, Corollary 2.11].**  Let `W` be regular and excellent, $\Delta$ a
`ℚ`-divisor with strict normal crossings support and coefficients at most one, and `y` the generic
point of an exceptional prime divisor `F`.  Then $a(F, W, \Delta)$ is at least 1, or at least
$1 - d$ for the coefficient `d` of a component of $\Delta$ through $h(y)$, or at least
$1 - d - d'$ for the coefficients of two such components. -/
theorem exists_le_discrepancy (hW : IsRegular W) (hW' : IsExcellentScheme W) (hΔ : Δ.IsWeilDivisor)
    (hsnc : HasStrictNormalCrossingsSupport Δ.closedSupport) (h1 : ∀ w, Δ w ≤ 1) (h : Y ⟶ W)
    [IsProper h] (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hs : IsRatCartier (logCanonicalDivisor hω s Δ)) {y : Y} (hy : h.IsExceptionalPoint y) :
    1 ≤ discrepancy h hh hω s hs y ∨
      (∃ t, Δ t ≠ 0 ∧ t ⤳ h y ∧ 1 - Δ t ≤ discrepancy h hh hω s hs y) ∨
      ∃ t t', t ≠ t' ∧ Δ t ≠ 0 ∧ Δ t' ≠ 0 ∧ t ⤳ h y ∧ t' ⤳ h y ∧
        1 - Δ t - Δ t' ≤ discrepancy h hh hω s hs y := by
  obtain ⟨n, e, v, hn, hv, key⟩ :=
    exists_sum_mul_sub_one_le_discrepancy hW hW' hΔ hsnc h hh hω s hs hy
  let d := Function.extend e (fun t ↦ Δ t.1) 0
  have hd (i) : d i = 0 ∨ ∃ t, e t = i ∧ d i = Δ t.1 := by
    by_cases hi : ∃ t, e t = i
    · obtain ⟨t, rfl⟩ := hi
      exact .inr ⟨t, rfl, e.injective.extend_apply _ _ t⟩
    · exact .inl (Function.extend_apply' _ _ _ hi)
  have hd1 (i) : d i ≤ 1 := by
    obtain h' | ⟨t, -, h'⟩ := hd i
    · exact h' ▸ zero_le_one
    · exact h' ▸ h1 t
  have hij : (⟨0, by lia⟩ : Fin n) ≠ ⟨1, by lia⟩ := by simp
  replace key := (one_sub_sub_le_sum hd1 hv hij).trans key
  obtain h' | ⟨t, ht, h'⟩ := hd ⟨0, by lia⟩ <;> obtain h'' | ⟨t', ht', h''⟩ := hd ⟨1, by lia⟩ <;>
    rw [h', h''] at key
  · exact .inl (by simpa using key)
  · exact .inr (.inl ⟨t', t'.2.1, t'.2.2, by simpa using key⟩)
  · exact .inr (.inl ⟨t, t.2.1, t.2.2, by simpa using key⟩)
  · exact .inr (.inr ⟨t, t', fun h3 ↦ hij (ht ▸ ht' ▸ congrArg e (Subtype.ext h3)),
      t.2.1, t'.2.1, t.2.2, t'.2.2, key⟩)

/-- **Lemma 9.13 (2)** (`lem:vanishing-discrepancies`).

Source statement: "Suppose that $W$ is regular and that $\Delta$ has strict normal crossings support
and all coefficients $< 1$.  Then $a(G, W,\Delta) > -1$ for every prime divisor $G$ of $Y$."

The scheme `W` need not be over `ℚ`.  Prime divisors are given by their generic points. -/
@[paper Lan26m "lem:vanishing-discrepancies" "(2)"]
theorem neg_one_lt_discrepancy_of_isRegular (hW : IsRegular W) (hW' : IsExcellentScheme W)
    (hΔ : Δ.IsWeilDivisor) (hsnc : HasStrictNormalCrossingsSupport Δ.closedSupport)
    (h1 : ∀ w, Δ w < 1) (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hs : IsRatCartier (logCanonicalDivisor hω s Δ)) {y : Y} (hy : coheight y = 1) :
    -1 < discrepancy h hh hω s hs y := by
  by_cases hy' : h y ∈ h.isoOpen
  · rw [discrepancy_of_mem_isoOpen h hh hω s hs hy']
    exact neg_lt_neg (h1 _)
  · obtain h' | ⟨t, -, -, h'⟩ | ⟨t, t', -, -, -, -, -, h'⟩ :=
      exists_le_discrepancy hW hW' hΔ hsnc (fun w ↦ (h1 w).le) h hh hω s hs (y := y) ⟨hy, hy'⟩
    · linarith
    · linarith [h1 t]
    · linarith [h1 t, h1 t']

end AlgebraicGeometry
