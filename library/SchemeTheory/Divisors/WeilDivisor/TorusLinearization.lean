/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.WeilDivisor.TorusProduct
import SchemeTheory.Divisors.GenericFunctions.Sections
import SchemeTheory.PropertiesOfSchemes.NormalStalkDvr

/-!
# Linearizing a locally principal divisor along a torus action

For a locally principal Weil divisor `D` on a normal variety `X` with an action `σ` of a split
torus `T` there is a rational function `φ` on `X × T` with `σ^* D = pr^* D + div φ` whose
restriction to `X × {1}` is `1`.  This is the isomorphism $p^*L ≅ σ^*L$ of line bundles, for
`L = O_X(D)`, normalized along the unit section.

## Main results

* `AlgebraicGeometry.exists_linearization`: the linearization, normalized along a section.
* `AlgebraicGeometry.exists_isUnit_stalk_of_forall_orderAt_eq_zero`: a rational function
  without zeros and poles on an open subscheme of a normal scheme is a unit at its points.
* `AlgebraicGeometry.orderAt_genericPullback_comp_eq` and
  `AlgebraicGeometry.orderAt_genericPullback_fst_torusMap`: the orders of the pullbacks of a
  local equation of a divisor.
* `AlgebraicGeometry.stalkMap_stalkMap_of_comp_eq_id` and
  `AlgebraicGeometry.stalkSpecializes_stalkMap_eq_genericPullback_of_germ`: germs of pullbacks.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2, Lemma 1.

## Tags

linearization, torus action, Weil divisor, Sumihiro
-/

public section

open CategoryTheory CategoryTheory.Limits Order

universe u

namespace AlgebraicGeometry

variable {Y : Scheme.{u}}

/-- A Weil divisor vanishes near a point of codimension at most one at which it vanishes. -/
private theorem exists_opens_forall_apply_eq_zero_of_coheight_le_one {E : AlgebraicCycle Y ℤ}
    (hE : E.IsWeilDivisor) {x : Y} (hx : coheight x ≤ 1) (h0 : E x = 0) :
    ∃ V : Y.Opens, x ∈ V ∧ ∀ y ∈ V, E y = 0 := by
  classical
  obtain ⟨W, hW, hfin⟩ := E.supportLocallyFiniteWithinDomain' x trivial
  obtain ⟨W', hW'W, hW', hxW'⟩ := mem_nhds_iff.1 hW
  let S : Set Y := W ∩ E.support
  let C : Set Y := ⋃ t ∈ S, closure {t}
  have hC : IsClosed C := hfin.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hxC : x ∉ C := fun hxC ↦ by
    obtain ⟨t, ht, htx⟩ := Set.mem_iUnion₂.1 hxC
    have ht1 : coheight t = 1 := hE ht.2
    have := eq_of_specializes_of_coheight_le_one (specializes_iff_mem_closure.2 htx)
      ht1.ge hx
    exact ht.2 (this ▸ h0)
  refine ⟨⟨W' ∩ Cᶜ, hW'.inter hC.isOpen_compl⟩, ⟨hxW', hxC⟩, fun y hy ↦ by_contra fun h ↦ ?_⟩
  exact hy.2 (Set.mem_biUnion ⟨hW'W hy.1, h⟩ (subset_closure rfl))

/-- A rational function without zeros and poles on an open subscheme of a normal integral scheme
is a unit at every point of it. -/
theorem exists_isUnit_stalk_of_forall_orderAt_eq_zero [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (F : Y.GenericFunctionsˣ) (W : Y.Opens) {w : Y}
    (hw : w ∈ W) (hF : ∀ y ∈ W, coheight y = 1 → Y.orderAt (F : Y.GenericFunctions) y = 0)
    (η : genericPoints Y) (h : (η : Y) ⤳ w) :
    ∃ a : Y.presheaf.stalk w, IsUnit a ∧
      Y.presheaf.stalkSpecializes h a = (F : Y.GenericFunctions) η := by
  have key (G : Y.GenericFunctionsˣ)
      (hG : ∀ y ∈ W, coheight y = 1 → 0 ≤ Y.orderAt (G : Y.GenericFunctions) y) :
      ∃ a : Y.presheaf.stalk w,
        Y.presheaf.stalkSpecializes h a = (G : Y.GenericFunctions) η := by
    obtain ⟨t, ht⟩ := (Scheme.exists_section_iff_forall_orderAt_nonneg W
      (G : Y.GenericFunctions)).2 hG
    exact ⟨Y.presheaf.germ W w hw t, (TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _).trans
      (ht η (h.mem_open W.isOpen hw))⟩
  obtain ⟨a, ha⟩ := key F fun y hy h1 ↦ (hF y hy h1).ge
  obtain ⟨b, hb⟩ := key F⁻¹ fun y hy h1 ↦ by
    have h' := Scheme.orderAt_units_zpow F (-1) y
    rw [zpow_neg_one, hF y hy h1, mul_zero] at h'
    exact h'.ge
  refine ⟨a, .of_mul_eq_one b ?_, ha⟩
  have hη : (η : Y) = genericPoint Y := by
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using η.2
  have hinj : Function.Injective (Y.presheaf.stalkSpecializes h) :=
    Scheme.injective_stalkSpecializes_of_mem_genericPoints η.2 h
  apply hinj
  rw [map_mul, map_one, ha, hb, ← Pi.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Pi.one_apply]

/-- Pulling back along a retraction and then along its section does nothing to germs. -/
theorem stalkMap_stalkMap_of_comp_eq_id {X Y : Scheme.{u}} (t : X ⟶ Y) (r : Y ⟶ X)
    (h : t ≫ r = 𝟙 X) (x : X) (b : X.presheaf.stalk (r (t x))) (hx : x ⤳ r (t x)) :
    t.stalkMap x (r.stalkMap (t x) b) = X.presheaf.stalkSpecializes hx b := by
  have key := Scheme.Hom.stalkMap_congr_hom (t ≫ r) (𝟙 X) h x
  simp only [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_id] at key
  exact (congr($key b)).trans rfl

/-- Away from the poles of a chart, the order of the pullback of a local equation of `D` along
`Φ ≫ pr₁` is the coefficient of the pullback of `D`. -/
theorem orderAt_genericPullback_comp_eq {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsNormal X]
    [IsLocallyNoetherian X] [IsNormal (pullback f (torusMap k M))]
    [IsLocallyNoetherian (pullback f (torusMap k M))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    {D : AlgebraicCycle X ℤ} (hreg : (pullback.fst f (torusMap k M)).IsRegular)
    (hσ : IsMaximallyDominating (Φ.hom ≫ pullback.fst f (torusMap k M)))
    (h : X.GenericFunctionsˣ) (V : X.Opens)
    (hh : ∀ y ∈ V, D y = X.orderAt (h : X.GenericFunctions) y)
    (w : ↥(pullback f (torusMap k M)))
    (hwV : (Φ.hom ≫ pullback.fst f (torusMap k M)) w ∈ V) (hw : coheight w = 1) :
    (pullback f (torusMap k M)).orderAt
        ((Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ h) w =
      (D.regularPullback hreg) (Φ.hom w) := by
  set p := pullback.fst f (torusMap k M) with hp
  have := hreg.flat
  have hpmax : IsMaximallyDominating p := isMaximallyDominating_of_flat p
  have hco : coheight (Φ.hom w) = 1 := (coheight_iso_apply Φ w).trans hw
  have hle : coheight (p (Φ.hom w)) ≤ 1 := hco ▸ coheight_apply_le_of_flat (p := p) (Φ.hom w)
  have hcomp : (Φ.hom ≫ p).genericPullback hσ h =
      Φ.hom.genericPullback (isMaximallyDominating_of_flat _)
        (p.genericPullback hpmax h) := by
    funext ζ
    change (Φ.hom ≫ p).stalkMap ζ.1 _ = _
    exact ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp Φ.hom p ζ.1) _
  have : IsIso (Φ.hom.stalkMap w) := inferInstance
  rw [hcomp, Scheme.orderAt_genericPullback (h := Φ.hom) _ _ w,
    AlgebraicCycle.regularPullback_apply]
  split_ifs with hc
  · rw [hreg.orderAt_genericPullback hpmax h hc.1 hc.2]
    exact (hh _ hwV).symm
  · have h0 : coheight (p (Φ.hom w)) = 0 :=
      Order.lt_one_iff.1 (lt_of_le_of_ne hle fun e ↦ hc ⟨hco, e⟩)
    exact Scheme.orderAt_genericPullback_eq_zero_of_coheight_eq_zero hpmax
      (fun ζ ↦ Scheme.isUnit_iff_forall_ne_zero.1 h.isUnit ζ) h0

/-- The germ at the generic point of a pullback, computed from a germ of the rational function
at the image of a point. -/
theorem stalkSpecializes_stalkMap_eq_genericPullback_of_germ {A B : Scheme.{u}}
    [IsIntegral B] (q : A ⟶ B) (hq : IsMaximallyDominating q) (v : B.GenericFunctions)
    (w : A) (b : B.presheaf.stalk (q w)) (η : genericPoints A) (ζ : genericPoints B)
    (hζ : (ζ : B) ⤳ q w) (hb : B.presheaf.stalkSpecializes hζ b = v ζ) (hw : (η : A) ⤳ w) :
    A.presheaf.stalkSpecializes hw (q.stalkMap w b) = q.genericPullback hq v η := by
  refine Scheme.stalkSpecializes_stalkMap_eq_genericPullback hq hw ?_
  obtain rfl : ζ = ⟨q η.1, hq.mapsTo η.2⟩ := Subtype.ext (by
    have h1 := hq.mapsTo η.2
    have h2 := ζ.2
    simp only [genericPoints_eq_singleton, Set.mem_singleton_iff] at h1 h2
    exact h2.trans h1.symm)
  exact hb

/-- The generic point of an integral scheme specializes to every point. -/
private theorem specializes_of_mem_genericPoints {X : Scheme.{u}} [IsIntegral X]
    (zX : genericPoints X) (x : X) : (zX : X) ⤳ x := by
  have h : (zX : X) = genericPoint X := by
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using zX.2
  exact h ▸ genericPoint_specializes x

/-- At a point which is generic, a rational function is given by a unit of the local ring. -/
private theorem exists_isUnit_stalk_generic {X : Scheme.{u}}
    (zX : genericPoints X) (g : X.GenericFunctionsˣ) (y : X) (hy : y = zX.1)
    (hzy : (zX : X) ⤳ y) :
    ∃ b : X.presheaf.stalk y, IsUnit b ∧
      X.presheaf.stalkSpecializes hzy b = (g : X.GenericFunctions) zX ∧
      ∀ h : (y : X) ⤳ zX, X.presheaf.stalkSpecializes h ((g : X.GenericFunctions) zX) = b := by
  subst hy
  refine ⟨(g : X.GenericFunctions) zX, ?_, ?_, fun h ↦ ?_⟩
  · exact g.isUnit.map (Pi.evalRingHom _ zX)
  · exact Scheme.stalkSpecializes_apply_eq (g : X.GenericFunctions) (η := zX) (ξ := zX) _
  · exact Scheme.stalkSpecializes_apply_eq (g : X.GenericFunctions) (η := zX) (ξ := zX) h

/-- Let `s` be a section of `q`.  At the image of the generic point under `s`, the pullback along
`q` of a rational function `g` is a unit of the local ring, and it restricts to `g` along `s`. -/
private theorem exists_isUnit_stalk_genericPullback_of_section {X Y : Scheme.{u}}
    [IsIntegral X] (s : X ⟶ Y) (q : Y ⟶ X) (hq : IsMaximallyDominating q)
    (hsq : s ≫ q = 𝟙 X) (zX : genericPoints X) (hqs : q (s zX.1) = zX) (η : genericPoints Y)
    (hη : (η : Y) ⤳ s zX.1) (g : X.GenericFunctionsˣ) :
    ∃ b : Y.presheaf.stalk (s zX.1), IsUnit b ∧
      Y.presheaf.stalkSpecializes hη b = q.genericPullback hq g η ∧
      s.stalkMap zX.1 b = (g : X.GenericFunctions) zX := by
  have h1 : (zX : X) ⤳ q (s zX.1) := by rw [hqs]
  have h2 : (q (s zX.1) : X) ⤳ zX := by rw [hqs]
  obtain ⟨b, hbu, hb, hb'⟩ := exists_isUnit_stalk_generic zX g (q (s zX.1)) hqs h1
  refine ⟨q.stalkMap (s zX.1) b, hbu.map (q.stalkMap (s zX.1)).hom,
    stalkSpecializes_stalkMap_eq_genericPullback_of_germ q hq _ _ b η zX h1 hb hη, ?_⟩
  rw [stalkMap_stalkMap_of_comp_eq_id s q hsq zX.1 b h1, ← hb' h2]
  refine (TopCat.Presheaf.stalkSpecializes_comp_apply _ _ _ _).trans ?_
  exact Scheme.stalkSpecializes_apply_eq (g : X.GenericFunctions) (η := zX) (ξ := zX) _

/-- A Weil divisor is locally the divisor of `1` near the generic point. -/
private theorem exists_opens_forall_apply_eq_orderAt_one {X : Scheme.{u}}
    [IsNormal X] [IsLocallyNoetherian X] {D₁ : AlgebraicCycle X ℤ} (hD₁ : D₁.IsWeilDivisor)
    (zX : genericPoints X) :
    ∃ V : X.Opens, (zX : X) ∈ V ∧
      ∀ y ∈ V, D₁ y = X.orderAt ((1 : X.GenericFunctionsˣ) : X.GenericFunctions) y := by
  have hzX : coheight (zX : X) = 0 := mem_genericPoints_iff_coheight_eq_zero.1 zX.2
  have hD₁z : D₁ zX = 0 := by_contra fun h ↦ by
    have h1 : coheight (zX : X) = 1 := hD₁ h
    rw [hzX] at h1
    exact zero_ne_one h1
  obtain ⟨V, hzV, hV⟩ := exists_opens_forall_apply_eq_zero_of_coheight_le_one hD₁
    (hzX.trans_le zero_le_one) hD₁z
  exact ⟨V, hzV, fun y hy ↦ by rw [hV y hy, Units.val_one, Scheme.orderAt_one]⟩

/-- At a point of codimension one there is a rational function of any given order. -/
private theorem exists_units_orderAt_eq {X : Scheme.{u}} [IsIntegral X] [IsNormal X]
    [IsLocallyNoetherian X] {x : X} (hx : coheight x = 1) (n : ℤ) :
    ∃ g : X.GenericFunctionsˣ, X.orderAt (g : X.GenericFunctions) x = n := by
  let zX : genericPoints X := ⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩
  have hzx : (zX : X) ⤳ x := genericPoint_specializes x
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hx
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk x)
  have hπ0 : X.presheaf.stalkSpecializes hzx π ≠ 0 := fun h0 ↦ hπ.ne_zero
    (Scheme.injective_stalkSpecializes_of_mem_genericPoints zX.2 hzx
      (h0.trans (map_zero _).symm))
  obtain ⟨ψ, hψ⟩ := Scheme.exists_units_apply_eq (W := X) zX hπ0
  refine ⟨ψ ^ n, ?_⟩
  rw [Scheme.orderAt_units_zpow, Scheme.orderAt_eq_one_of_irreducible hzx hx hπ hψ.symm, mul_one]

/-- A Weil divisor on a normal scheme is principal near a point of codimension one. -/
private theorem exists_opens_units_apply_eq_orderAt {X : Scheme.{u}} [IsIntegral X]
    [IsNormal X] [IsLocallyNoetherian X] {D₁ : AlgebraicCycle X ℤ} (hD₁ : D₁.IsWeilDivisor)
    {x : X} (hx : coheight x = 1) :
    ∃ (V : X.Opens) (g : X.GenericFunctionsˣ), x ∈ V ∧
      ∀ y ∈ V, D₁ y = X.orderAt (g : X.GenericFunctions) y := by
  obtain ⟨g, hg⟩ := exists_units_orderAt_eq hx (D₁ x)
  obtain ⟨V, hxV, hV⟩ := exists_opens_forall_apply_eq_zero_of_coheight_le_one
    (E := D₁ - principalCycle (g : X.GenericFunctions))
    (fun y hy ↦ by
      change coheight y = 1
      by_contra hy1
      refine hy ?_
      change D₁ y - principalCycle (g : X.GenericFunctions) y = 0
      rw [show D₁ y = 0 from by_contra fun h' ↦ hy1 (hD₁ h'), principalCycle_apply,
        Scheme.orderAt_of_coheight_ne_one _ hy1, sub_zero])
    (x := x) hx.le (show D₁ x - principalCycle (g : X.GenericFunctions) x = 0 by
      rw [principalCycle_apply, hg, sub_self])
  refine ⟨V, g, hxV, fun y hy ↦ ?_⟩
  have h' : D₁ y - principalCycle (g : X.GenericFunctions) y = 0 := hV y hy
  rwa [principalCycle_apply, sub_eq_zero] at h'

/-- If `h = c v g` at the generic point for a unit `v` of the local ring at `x`, then the order
of `h` at `x` is the sum of the orders of `c` and `g`. -/
private theorem orderAt_eq_add_of_germ_eq {X : Scheme.{u}} [IsNormal X]
    [IsLocallyNoetherian X] (zX : genericPoints X) {x : X} (hzx : (zX : X) ⤳ x)
    (h c g : X.GenericFunctionsˣ) {v : X.presheaf.stalk x} (hv : IsUnit v)
    (hz : (h : X.GenericFunctions) zX =
      (c : X.GenericFunctions) zX * X.presheaf.stalkSpecializes hzx v *
        (g : X.GenericFunctions) zX) :
    X.orderAt (h : X.GenericFunctions) x =
      X.orderAt (c : X.GenericFunctions) x + X.orderAt (g : X.GenericFunctions) x := by
  have h0 : X.orderAt ((h * (c * g)⁻¹ : X.GenericFunctionsˣ) : X.GenericFunctions) x = 0 := by
    refine Scheme.orderAt_eq_zero_of_isUnit_of_specializes hzx hv ?_
    have e : (h : X.GenericFunctions) zX =
        ((c * g : X.GenericFunctionsˣ) : X.GenericFunctions) zX *
          X.presheaf.stalkSpecializes hzx v := by
      rw [hz, Units.val_mul, Pi.mul_apply]
      ring
    have e' : ((c * g : X.GenericFunctionsˣ)⁻¹.val) zX *
        ((c * g : X.GenericFunctionsˣ) : X.GenericFunctions) zX = 1 := by
      rw [← Pi.mul_apply, Units.inv_mul, Pi.one_apply]
    rw [Units.val_mul, Pi.mul_apply, e, mul_comm, ← mul_assoc, e', one_mul]
  have hsum := Scheme.orderAt_units_mul (h * (c * g)⁻¹) (c * g) x
  rwa [inv_mul_cancel_right, h0, zero_add, Scheme.orderAt_units_mul] at hsum

/-- If the germs at the generic point of `a`, `b`, `d` and `e` are `ψ`, `H ψ⁻¹ G⁻¹`, `G`
and `H`, then `e = a b d` as soon as `b` is moved to the local ring of the others. -/
private theorem eq_mul_stalkSpecializes_mul_of_germ_eq {Y : Scheme.{u}}
    [IsNormal Y]
    (η : genericPoints Y) {w w' : Y} (hη : (η : Y) ⤳ w) (hη' : (η : Y) ⤳ w') (hw : w' ⤳ w)
    (ψ H G : Y.GenericFunctionsˣ) {a d e : Y.presheaf.stalk w'} {b : Y.presheaf.stalk w}
    (ha : Y.presheaf.stalkSpecializes hη' a = (ψ : Y.GenericFunctions) η)
    (hb : Y.presheaf.stalkSpecializes hη b =
      ((H * ψ⁻¹ * G⁻¹ : Y.GenericFunctionsˣ) : Y.GenericFunctions) η)
    (hd : Y.presheaf.stalkSpecializes hη' d = (G : Y.GenericFunctions) η)
    (he : Y.presheaf.stalkSpecializes hη' e = (H : Y.GenericFunctions) η) :
    e = a * Y.presheaf.stalkSpecializes hw b * d := by
  refine Scheme.injective_stalkSpecializes_of_mem_genericPoints η.2 hη' ?_
  have h1 : Y.presheaf.stalkSpecializes hη' (Y.presheaf.stalkSpecializes hw b) =
      ((H * ψ⁻¹ * G⁻¹ : Y.GenericFunctionsˣ) : Y.GenericFunctions) η :=
    (TopCat.Presheaf.stalkSpecializes_comp_apply _ _ _ _).trans hb
  rw [map_mul, map_mul, he, ha, h1, hd, ← Pi.mul_apply, ← Pi.mul_apply, ← Units.val_mul,
    ← Units.val_mul]
  have e' : ψ * (H * ψ⁻¹ * G⁻¹) * G = H := by
    rw [mul_assoc, inv_mul_cancel_right, mul_left_comm, mul_inv_cancel, mul_one]
  rw [e']

section Linearization

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
  [Module.Finite ℤ M] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} [LocallyOfFiniteType f]
  [IsIntegral X] [IsNormal X] [IsLocallyNoetherian X]
  [IsNormal (pullback f (torusMap k M))] [IsLocallyNoetherian (pullback f (torusMap k M))]

omit [IsIntegral X] in
/-- The order of the pullback along the projection of a rational function which is a local
equation of `D` at the image of a point of codimension one. -/
theorem orderAt_genericPullback_fst_torusMap
    (hpmax : IsMaximallyDominating (pullback.fst f (torusMap k M))) {D : AlgebraicCycle X ℤ}
    (h : X.GenericFunctionsˣ) (w : ↥(pullback f (torusMap k M))) (hw : coheight w = 1)
    (hh : coheight (pullback.fst f (torusMap k M) w) = 1 →
      D (pullback.fst f (torusMap k M) w) =
        X.orderAt (h : X.GenericFunctions) (pullback.fst f (torusMap k M) w)) :
    (pullback f (torusMap k M)).orderAt
        ((pullback.fst f (torusMap k M)).genericPullback hpmax h) w =
      (D.regularPullback (isRegular_fst_torusMap f)) w := by
  classical
  set p := pullback.fst f (torusMap k M) with hp
  have hreg := isRegular_fst_torusMap (M := M) f
  have := hreg.flat
  rw [AlgebraicCycle.regularPullback_apply]
  split_ifs with hc
  · rw [hreg.orderAt_genericPullback hpmax h hc.1 hc.2]
    exact (hh hc.2).symm
  · have h0 : coheight (p w) = 0 := Order.lt_one_iff.1
      (lt_of_le_of_ne (hw ▸ coheight_apply_le_of_flat (p := p) w) fun e ↦ hc ⟨hw, e⟩)
    exact Scheme.orderAt_genericPullback_eq_zero_of_coheight_eq_zero hpmax
      (fun ζ ↦ Scheme.isUnit_iff_forall_ne_zero.1 h.isUnit ζ) h0

variable (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M)) {D D₁ : AlgebraicCycle X ℤ}

/-- **The translate of a divisor**: the pullback of `D` under `Φ` differs from the pullback of a
Weil divisor on `X` by a principal divisor. -/
private theorem exists_regularPullback_apply_hom_eq_add (D : AlgebraicCycle X ℤ) :
    ∃ (D₁ : AlgebraicCycle X ℤ) (φ : (pullback f (torusMap k M)).GenericFunctionsˣ),
      D₁.IsWeilDivisor ∧ ∀ w,
        (D.regularPullback (isRegular_fst_torusMap f)) (Φ.hom w) =
          (D₁.regularPullback (isRegular_fst_torusMap f)) w +
            (pullback f (torusMap k M)).orderAt
              (φ : (pullback f (torusMap k M)).GenericFunctions) w := by
  have hreg := isRegular_fst_torusMap (M := M) f
  let S := cycleComap Φ (D.regularPullback hreg)
  have hS : S.IsWeilDivisor := fun w hw ↦ by
    change coheight w = 1
    rw [← coheight_iso_apply Φ w]
    exact AlgebraicCycle.isWeilDivisor_regularPullback hreg D hw
  obtain ⟨D₁, φ, hD₁, hdec⟩ := exists_regularPullback_add_principalCycle_eq f hS
  exact ⟨D₁, φ, hD₁, fun w ↦ congrArg (fun C : AlgebraicCycle _ ℤ ↦ C w) hdec⟩

variable [IsIntegral (pullback f (torusMap k M))]
  {φ : (pullback f (torusMap k M)).GenericFunctionsˣ}
  (hdec : ∀ w, (D.regularPullback (isRegular_fst_torusMap f)) (Φ.hom w) =
    (D₁.regularPullback (isRegular_fst_torusMap f)) w +
      (pullback f (torusMap k M)).orderAt
        (φ : (pullback f (torusMap k M)).GenericFunctions) w)
  (hpmax : IsMaximallyDominating (pullback.fst f (torusMap k M)))
  (hσ : IsMaximallyDominating (Φ.hom ≫ pullback.fst f (torusMap k M)))

include hdec

omit [IsIntegral X] in
/-- For local equations `h` of `D` and `g` of `D₁`, the rational function
`(Φ ≫ pr₁)^* h / (φ ⋅ pr₁^* g)` is a unit of the local rings. -/
private theorem exists_isUnit_stalk_div (h g : X.GenericFunctionsˣ) (V V' : X.Opens)
    (hh : ∀ y ∈ V, D y = X.orderAt (h : X.GenericFunctions) y)
    (hg : ∀ y ∈ V', D₁ y = X.orderAt (g : X.GenericFunctions) y)
    (y : ↥(pullback f (torusMap k M)))
    (hyV : (Φ.hom ≫ pullback.fst f (torusMap k M)) y ∈ V)
    (hyV' : pullback.fst f (torusMap k M) y ∈ V')
    (η : genericPoints ↥(pullback f (torusMap k M)))
    (hη : (η : ↥(pullback f (torusMap k M))) ⤳ y) :
    ∃ a : (pullback f (torusMap k M)).presheaf.stalk y, IsUnit a ∧
      (pullback f (torusMap k M)).presheaf.stalkSpecializes hη a =
        ((Units.map ((Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ).toMonoidHom h *
          φ⁻¹ * (Units.map ((pullback.fst f (torusMap k M)).genericPullback hpmax).toMonoidHom
            g)⁻¹ : (pullback f (torusMap k M)).GenericFunctionsˣ) :
              (pullback f (torusMap k M)).GenericFunctions) η := by
  set p := pullback.fst f (torusMap k M) with hp
  set σ := Φ.hom ≫ p with hσdef
  refine exists_isUnit_stalk_of_forall_orderAt_eq_zero _ (σ ⁻¹ᵁ V ⊓ p ⁻¹ᵁ V')
    ⟨hyV, hyV'⟩ (fun w hw hw1 ↦ ?_) η hη
  have hA := orderAt_genericPullback_comp_eq f Φ (isRegular_fst_torusMap f) hσ h V hh w hw.1 hw1
  have hB := orderAt_genericPullback_fst_torusMap hpmax g w hw1 fun _ ↦ hg _ hw.2
  have hinv := Scheme.orderAt_units_zpow φ (-1) w
  rw [zpow_neg_one, neg_one_mul] at hinv
  have hinv' := Scheme.orderAt_units_zpow (Units.map (p.genericPullback hpmax).toMonoidHom g)
    (-1) w
  rw [zpow_neg_one, neg_one_mul] at hinv'
  rw [Scheme.orderAt_units_mul, Scheme.orderAt_units_mul, hinv, hinv']
  change (pullback f (torusMap k M)).orderAt (σ.genericPullback hσ h) w + _ +
    -(pullback f (torusMap k M)).orderAt (p.genericPullback hpmax g) w = 0
  rw [hA, hB, hdec]
  ring

variable (s : X ⟶ pullback f (torusMap k M))
  (hs₁ : s ≫ pullback.fst f (torusMap k M) = 𝟙 X)
  (hs₂ : s ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X)
  (hD₁ : D₁.IsWeilDivisor)
  (hloc : ∀ x : X, ∃ (V : X.Opens) (h : X.GenericFunctionsˣ), x ∈ V ∧
    ∀ y ∈ V, D y = X.orderAt (h : X.GenericFunctions) y)
  (zX : genericPoints X) (η : genericPoints ↥(pullback f (torusMap k M)))
  (hη : (η : ↥(pullback f (torusMap k M))) ⤳ s zX.1)

include hs₁ hs₂ hD₁ hloc hpmax hσ

/-- The rational function `φ` is a unit at the generic point of the section. -/
private theorem exists_isUnit_stalk_factor :
    ∃ a : (pullback f (torusMap k M)).presheaf.stalk (s zX.1), IsUnit a ∧
      (pullback f (torusMap k M)).presheaf.stalkSpecializes hη a =
        (φ : (pullback f (torusMap k M)).GenericFunctions) η := by
  set p := pullback.fst f (torusMap k M) with hp
  set σ := Φ.hom ≫ p with hσdef
  have hsσ : σ (s zX.1) = zX := by rw [← Scheme.Hom.comp_apply, hs₂]; rfl
  have hsp : p (s zX.1) = zX := by rw [← Scheme.Hom.comp_apply, hs₁]; rfl
  obtain ⟨V, h, hzV, hh⟩ := hloc zX.1
  obtain ⟨V0, hzV0, hV0⟩ := exists_opens_forall_apply_eq_orderAt_one hD₁ zX
  obtain ⟨au, hau, hauG⟩ := exists_isUnit_stalk_div Φ hdec hpmax hσ h 1 V V0 hh hV0 (s zX.1)
    (by rwa [← hp, ← hσdef, hsσ]) (by rwa [← hp, hsp]) η hη
  rw [map_one, inv_one, mul_one] at hauG
  obtain ⟨bh, hbhu, hbhG, -⟩ :=
    exists_isUnit_stalk_genericPullback_of_section s σ hσ hs₂ zX hsσ η hη h
  obtain ⟨au', rfl⟩ := hau
  refine ⟨bh * ↑au'⁻¹, hbhu.mul (au'⁻¹).isUnit, ?_⟩
  set U := Units.map (σ.genericPullback hσ).toMonoidHom h * φ⁻¹ with hU
  have h2 : (U : (pullback f (torusMap k M)).GenericFunctions) η *
      (φ : (pullback f (torusMap k M)).GenericFunctions) η = σ.genericPullback hσ h η := by
    exact congrArg (fun u : (pullback f (torusMap k M)).GenericFunctionsˣ ↦ u.val η)
      (inv_mul_cancel_right _ φ)
  have h3 : (pullback f (torusMap k M)).presheaf.stalkSpecializes hη
      (↑au'⁻¹ : (pullback f (torusMap k M)).presheaf.stalk (s zX.1)) *
        (U : (pullback f (torusMap k M)).GenericFunctions) η = 1 := by
    rw [← hauG, ← map_mul, Units.inv_mul, map_one]
  rw [map_mul, hbhG, ← h2, mul_comm, ← mul_assoc, h3, one_mul]

variable {aφ : (pullback f (torusMap k M)).presheaf.stalk (s zX.1)}
  (haφ : (pullback f (torusMap k M)).presheaf.stalkSpecializes hη aφ =
    (φ : (pullback f (torusMap k M)).GenericFunctions) η)
  {c : X.GenericFunctionsˣ} (hc : (c : X.GenericFunctions) zX = s.stalkMap zX.1 aφ)

include haφ hc

/-- `D` and `D₁` differ by the divisor of the restriction `c` of `φ` to the section. -/
private theorem apply_eq_add_orderAt_of_stalkMap_eq (x : X) (hx : coheight x = 1) :
    D x = D₁ x + X.orderAt (c : X.GenericFunctions) x := by
  set p := pullback.fst f (torusMap k M) with hp
  set σ := Φ.hom ≫ p with hσdef
  have hsσ (x : X) : σ (s x) = x := by rw [← Scheme.Hom.comp_apply, hs₂]; rfl
  have hsp (x : X) : p (s x) = x := by rw [← Scheme.Hom.comp_apply, hs₁]; rfl
  obtain ⟨V, h, hxV, hh⟩ := hloc x
  obtain ⟨V', g, hxV', hg⟩ := exists_opens_units_apply_eq_orderAt hD₁ hx
  have hzx : (zX : X) ⤳ x := specializes_of_mem_genericPoints zX x
  have hηx : (η : ↥(pullback f (torusMap k M))) ⤳ s x :=
    specializes_of_mem_genericPoints η _
  have hsx : (s zX.1 : ↥(pullback f (torusMap k M))) ⤳ s x := hzx.map s.continuous
  obtain ⟨aw, haw, hawG⟩ := exists_isUnit_stalk_div Φ hdec hpmax hσ h g V V' hh hg (s x)
    (by rwa [← hp, ← hσdef, hsσ]) (by rwa [← hp, hsp]) η hηx
  obtain ⟨bg, -, hbgG, hbg⟩ :=
    exists_isUnit_stalk_genericPullback_of_section s p hpmax hs₁ zX (hsp _) η hη g
  obtain ⟨bh, -, hbhG, hbh⟩ :=
    exists_isUnit_stalk_genericPullback_of_section s σ hσ hs₂ zX (hsσ _) η hη h
  have hkey : bh = aφ * (pullback f (torusMap k M)).presheaf.stalkSpecializes hsx aw * bg :=
    eq_mul_stalkSpecializes_mul_of_germ_eq η hηx hη hsx φ
      (Units.map (σ.genericPullback hσ).toMonoidHom h)
      (Units.map (p.genericPullback hpmax).toMonoidHom g) haφ hawG hbgG hbhG
  have hz : (h : X.GenericFunctions) zX =
      (c : X.GenericFunctions) zX * X.presheaf.stalkSpecializes hzx (s.stalkMap x aw) *
        (g : X.GenericFunctions) zX := by
    have h1 := congrArg (s.stalkMap zX.1) hkey
    rw [map_mul, map_mul, hbh, hbg, ← hc] at h1
    refine h1.trans ?_
    congr 2
    exact congr($(Scheme.Hom.stalkSpecializes_stalkMap s zX.1 x hzx) aw)
  rw [hh x hxV, hg x hxV', add_comm]
  exact orderAt_eq_add_of_germ_eq zX hzx h c g (haw.map (s.stalkMap x).hom) hz

omit haφ hc in
omit hdec hs₁ hs₂ hD₁ hloc hσ s [IsIntegral X] [IsIntegral (pullback f (torusMap k M))] in
/-- If `D = D₁ + div c` on `X`, then the same holds for the pullbacks to `X × T`. -/
private theorem regularPullback_apply_eq_add_orderAt (c : X.GenericFunctionsˣ)
    (hDD : ∀ x : X, coheight x = 1 → D x = D₁ x + X.orderAt (c : X.GenericFunctions) x)
    (y : ↥(pullback f (torusMap k M))) :
    (D.regularPullback (isRegular_fst_torusMap f)) y =
      (D₁.regularPullback (isRegular_fst_torusMap f)) y +
        (pullback f (torusMap k M)).orderAt
          ((pullback.fst f (torusMap k M)).genericPullback hpmax c) y := by
  classical
  set p := pullback.fst f (torusMap k M) with hp
  have hreg := isRegular_fst_torusMap (M := M) f
  have := hreg.flat
  rw [AlgebraicCycle.regularPullback_apply, AlgebraicCycle.regularPullback_apply]
  split_ifs with hc'
  · rw [hreg.orderAt_genericPullback hpmax c hc'.1 hc'.2]
    exact hDD _ hc'.2
  · by_cases hy : coheight y = 1
    · have h0 : coheight (p y) = 0 := Order.lt_one_iff.1
        (lt_of_le_of_ne (hy ▸ coheight_apply_le_of_flat (p := p) y) fun e ↦ hc' ⟨hy, e⟩)
      rw [Scheme.orderAt_genericPullback_eq_zero_of_coheight_eq_zero hpmax
        (fun ζ ↦ Scheme.isUnit_iff_forall_ne_zero.1 c.isUnit ζ) h0, add_zero]
    · rw [Scheme.orderAt_of_coheight_ne_one _ hy, add_zero]

omit [IsIntegral (pullback f (torusMap k M))] hdec hs₂ hD₁ hloc hσ [Module.Free ℤ M]
  [Module.Finite ℤ M] [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X]
  [IsNormal (pullback f (torusMap k M))] [IsLocallyNoetherian (pullback f (torusMap k M))] in
/-- The quotient `φ / pr₁^* c` restricts to `1` along the section. -/
private theorem exists_stalk_div_genericPullback_eq_one :
    ∃ a : (pullback f (torusMap k M)).presheaf.stalk (s zX.1),
      (pullback f (torusMap k M)).presheaf.stalkSpecializes hη a =
          ((φ * (Units.map ((pullback.fst f (torusMap k M)).genericPullback hpmax).toMonoidHom
            c)⁻¹ : (pullback f (torusMap k M)).GenericFunctionsˣ) :
              (pullback f (torusMap k M)).GenericFunctions) η ∧ s.stalkMap zX.1 a = 1 := by
  set p := pullback.fst f (torusMap k M) with hp
  have hsp : p (s zX.1) = zX := by rw [← Scheme.Hom.comp_apply, hs₁]; rfl
  obtain ⟨bc, hbcu, hbcG, hbc⟩ :=
    exists_isUnit_stalk_genericPullback_of_section s p hpmax hs₁ zX hsp η hη c
  obtain ⟨bu, rfl⟩ := hbcu
  refine ⟨aφ * ↑bu⁻¹, ?_, ?_⟩
  · set P := Units.map (p.genericPullback hpmax).toMonoidHom c with hP
    have h1 : (pullback f (torusMap k M)).presheaf.stalkSpecializes hη
        (↑bu⁻¹ : (pullback f (torusMap k M)).presheaf.stalk (s zX.1)) =
        (P⁻¹ : (pullback f (torusMap k M)).GenericFunctionsˣ).val η := by
      have h2 : (pullback f (torusMap k M)).presheaf.stalkSpecializes hη
          (↑bu⁻¹ : (pullback f (torusMap k M)).presheaf.stalk (s zX.1)) * P.val η = 1 := by
        have h3 : (pullback f (torusMap k M)).presheaf.stalkSpecializes hη
            (bu : (pullback f (torusMap k M)).presheaf.stalk (s zX.1)) = P.val η := hbcG
        rw [← h3, ← map_mul, Units.inv_mul, map_one]
      have h4 : P.val η * (P⁻¹ : (pullback f (torusMap k M)).GenericFunctionsˣ).val η = 1 := by
        rw [← Pi.mul_apply, Units.mul_inv, Pi.one_apply]
      exact left_inv_eq_right_inv h2 h4
    rw [map_mul, haφ, h1]
    exact (congrFun (Units.val_mul φ P⁻¹) η).symm
  · have h1 : s.stalkMap zX.1 (↑bu⁻¹) * s.stalkMap zX.1 ↑bu = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rw [map_mul, ← hc, ← hbc, mul_comm]
    exact h1

end Linearization

/-- **The normalized linearization of a locally principal divisor**: let `Φ` be an automorphism of
`X × T`, and `s` a section of the projection along which `Φ ≫ pr₁` is the identity.  If `D` is a
locally principal divisor on `X`, then `(Φ ≫ pr₁)^* D = pr₁^* D + div φ` for a rational
function `φ` which is regular at the generic point of the image of `s` and restricts to `1` along
`s`.  For the shear `Φ (x, t) = (t x, t)` and the unit section `s x = (x, 1)`, this is the
linearization of $O_X(D)$. -/
theorem exists_linearization {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    [Module.Free ℤ M] [Module.Finite ℤ M] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [IsIntegral X] [IsNormal X] [IsLocallyNoetherian X]
    [IsIntegral (pullback f (torusMap k M))] [IsNormal (pullback f (torusMap k M))]
    [IsLocallyNoetherian (pullback f (torusMap k M))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (s : X ⟶ pullback f (torusMap k M))
    (hs₁ : s ≫ pullback.fst f (torusMap k M) = 𝟙 X)
    (hs₂ : s ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X)
    {D : AlgebraicCycle X ℤ}
    (hloc : ∀ x : X, ∃ (V : X.Opens) (h : X.GenericFunctionsˣ), x ∈ V ∧
      ∀ y ∈ V, D y = X.orderAt (h : X.GenericFunctions) y) :
    ∃ φ : (pullback f (torusMap k M)).GenericFunctionsˣ,
      (∀ y, (D.regularPullback (isRegular_fst_torusMap f)) (Φ.hom y) =
        (D.regularPullback (isRegular_fst_torusMap f)) y +
          (pullback f (torusMap k M)).orderAt
            (φ : (pullback f (torusMap k M)).GenericFunctions) y) ∧
      ∀ (z : genericPoints X) (η : genericPoints ↥(pullback f (torusMap k M)))
        (h : (η : ↥(pullback f (torusMap k M))) ⤳ s z.1),
        ∃ a : (pullback f (torusMap k M)).presheaf.stalk (s z.1),
          (pullback f (torusMap k M)).presheaf.stalkSpecializes h a =
              (φ : (pullback f (torusMap k M)).GenericFunctions) η ∧ s.stalkMap z.1 a = 1 := by
  set p := pullback.fst f (torusMap k M) with hp
  have hreg := isRegular_fst_torusMap (M := M) f
  have := hreg.flat
  have hpmax : IsMaximallyDominating p := isMaximallyDominating_of_flat p
  have : Flat (Φ.hom ≫ p) := inferInstance
  have hσ : IsMaximallyDominating (Φ.hom ≫ p) := isMaximallyDominating_of_flat _
  obtain ⟨D₁, φ, hD₁, hdec⟩ := exists_regularPullback_apply_hom_eq_add Φ D
  let η : genericPoints ↥(pullback f (torusMap k M)) :=
    ⟨genericPoint _, Scheme.genericPoint_mem_genericPoints _⟩
  let zX : genericPoints X := ⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩
  have hη : (η : ↥(pullback f (torusMap k M))) ⤳ s zX.1 := genericPoint_specializes _
  obtain ⟨aφ, haφ, haφG⟩ :=
    exists_isUnit_stalk_factor Φ hdec hpmax hσ s hs₁ hs₂ hD₁ hloc zX η hη
  obtain ⟨c, hc⟩ := Scheme.exists_units_apply_eq (W := X) zX
    (a := s.stalkMap zX.1 aφ) (haφ.map (s.stalkMap zX.1).hom).ne_zero
  have hDD := apply_eq_add_orderAt_of_stalkMap_eq Φ hdec hpmax hσ s hs₁ hs₂ hD₁ hloc zX η hη
    haφG hc
  refine ⟨φ * (Units.map (p.genericPullback hpmax).toMonoidHom c)⁻¹, fun y ↦ ?_, fun z η' h' ↦ ?_⟩
  · have hpb := regularPullback_apply_eq_add_orderAt hpmax c hDD y
    have hinv := Scheme.orderAt_units_zpow
      (Units.map (p.genericPullback hpmax).toMonoidHom c) (-1) y
    rw [zpow_neg_one, neg_one_mul] at hinv
    rw [Scheme.orderAt_units_mul, hinv, hdec, hpb]
    change _ = _ + _ + (_ + -(pullback f (torusMap k M)).orderAt (p.genericPullback hpmax c) y)
    ring
  · obtain rfl : z = zX := Subtype.ext (by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using z.2 :)
    obtain rfl : η' = η := Subtype.ext (by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using η'.2 :)
    exact exists_stalk_div_genericPullback_eq_one hpmax s hs₁ zX η h' haφG hc

end AlgebraicGeometry
