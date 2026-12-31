/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Mathlib.Algebra.Group.Pi.Units
import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.Divisors.GenericFunctions.Defs
import SchemeTheory.PropertiesOfSchemes.Dimension
import SchemeTheory.PropertiesOfSchemes.NormalCodimensionOne
import SchemeTheory.PropertiesOfSchemes.NormalStalkDvr

/-!
# Orders of rational functions on a normal scheme

The order of `AlgebraicGeometry.Scheme.orderAt` is additive, it is Mathlib's order on an integral
scheme, and it is unchanged by a morphism which induces an isomorphism of the local rings.  By the
theorem of Hartogs, a rational function without poles comes from the local ring.

## Main results

* `AlgebraicGeometry.Scheme.genericFunctionsEquiv`, `AlgebraicGeometry.Scheme.orderAt_eq_ord`: on an
  integral scheme rational functions and orders are Mathlib's.
* `AlgebraicGeometry.Scheme.orderAt_genericPullback`: orders are unchanged by a morphism which
  induces an isomorphism of the local rings.
* `AlgebraicGeometry.Scheme.mem_range_stalkSpecializes_of_forall_orderAt_nonneg`: a rational
  function without poles near a point comes from the local ring there.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00PD, 031T.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order Topology

universe u

namespace AlgebraicGeometry.Scheme

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

omit [IsNormal W] [IsLocallyNoetherian W] in
@[simp]
theorem Hom.genericPullback_apply (h : Y ⟶ W)
    (hh : IsMaximallyDominating h) (f : W.GenericFunctions)
    (η : genericPoints Y) :
    h.genericPullback hh f η = h.stalkMap η.1 (f ⟨h η.1, hh.mapsTo η.2⟩) := rfl

theorem orderAt_of_coheight_ne_one (f : W.GenericFunctions) {x : W} (hx : coheight x ≠ 1) :
    W.orderAt f x = 0 := dite_eq_right hx

/-- The order at `x`, computed with any generic point which specializes to `x`. -/
theorem orderAt_eq (f : W.GenericFunctions) {x : W} (hx : coheight x = 1) (η : genericPoints W)
    (h : (η : W) ⤳ x) :
    W.orderAt f x = Multiplicative.toAdd ((genericOrdHom η.2 h hx (f η)).unzeroD 1) := by
  obtain rfl := eq_componentGenericPoint h
  exact dite_eq_left hx

theorem genericOrdHom_ne_zero {η x : W} (hη : η ∈ genericPoints W) (h : η ⤳ x)
    (hx : coheight x = 1) {g : W.presheaf.stalk η} (hg : g ≠ 0) : genericOrdHom hη h hx g ≠ 0 := by
  let : Field (W.presheaf.stalk η) := (isField_stalk_of_mem_genericPoints hη).toField
  exact (map_ne_zero (genericOrdHom hη h hx)).2 hg

@[simp]
theorem orderAt_one (x : W) : W.orderAt 1 x = 0 := by
  by_cases hx : coheight x = 1
  · rw [orderAt_eq 1 hx _ (W.componentGenericPoint_specializes x), Pi.one_apply, map_one]
    exact toAdd_one
  · exact orderAt_of_coheight_ne_one _ hx

/-- The order at `x` depends only on the value on the component of `x`. -/
theorem orderAt_congr {f g : W.GenericFunctions} {x : W}
    (h : f (W.componentGenericPoint x) = g (W.componentGenericPoint x)) :
    W.orderAt f x = W.orderAt g x := by
  by_cases hx : coheight x = 1
  · simp only [orderAt_eq _ hx _ (W.componentGenericPoint_specializes x), h]
  · simp only [orderAt_of_coheight_ne_one _ hx]

/-- The order is zero, by convention, on a component on which the function is zero. -/
theorem orderAt_eq_zero_of_apply_eq_zero {f : W.GenericFunctions} {x : W}
    (h : f (W.componentGenericPoint x) = 0) : W.orderAt f x = 0 := by
  by_cases hx : coheight x = 1
  · rw [orderAt_eq _ hx _ (W.componentGenericPoint_specializes x), h, map_zero]
    exact toAdd_one
  · exact orderAt_of_coheight_ne_one _ hx

/-- A rational function which comes from a unit of the local ring at `x` has order zero. -/
theorem orderAt_eq_zero_of_isUnit {f : W.GenericFunctions} {x : W} {a : W.presheaf.stalk x}
    (ha : IsUnit a) (h : W.presheaf.stalkSpecializes (W.componentGenericPoint_specializes x) a =
      f (W.componentGenericPoint x)) : W.orderAt f x = 0 := by
  by_cases hx : coheight x = 1
  · have hs := W.componentGenericPoint_specializes x
    let : Algebra (W.presheaf.stalk x) (W.presheaf.stalk (W.componentGenericPoint x).1) :=
      (W.presheaf.stalkSpecializes hs).hom.toAlgebra
    have := isFractionRing_stalk_of_mem_genericPoints (W.componentGenericPoint x).2 hs
    have : Ring.KrullDimLE 1 (W.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
    let : Field (W.presheaf.stalk (W.componentGenericPoint x).1) :=
      IsFractionRing.toField (W.presheaf.stalk x)
    have e : genericOrdHom (W.componentGenericPoint x).2 hs hx
        (W.presheaf.stalkSpecializes hs a) = 1 := Ring.ordFrac_of_isUnit ha
    rw [orderAt_eq f hx _ hs, ← h, e]
    exact toAdd_one
  · exact orderAt_of_coheight_ne_one _ hx

/-- The order of a product is the sum of the orders. -/
theorem orderAt_mul {f g : W.GenericFunctions} {x : W} (hf : f (W.componentGenericPoint x) ≠ 0)
    (hg : g (W.componentGenericPoint x) ≠ 0) :
    W.orderAt (f * g) x = W.orderAt f x + W.orderAt g x := by
  by_cases hx : coheight x = 1
  · have h := W.componentGenericPoint_specializes x
    simp only [orderAt_eq _ hx _ h, Pi.mul_apply, map_mul]
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 (genericOrdHom_ne_zero _ h hx hf)
    obtain ⟨b, hb⟩ := WithZero.ne_zero_iff_exists.1 (genericOrdHom_ne_zero _ h hx hg)
    rw [← ha, ← hb, ← WithZero.coe_mul]
    exact toAdd_mul a b
  · simp [orderAt_of_coheight_ne_one _ hx]

omit [IsNormal W] [IsLocallyNoetherian W] in
/-- A rational function is a unit if and only if it is nonzero on every component. -/
theorem isUnit_iff_forall_ne_zero [IsNormal W] {f : W.GenericFunctions} :
    IsUnit f ↔ ∀ η, f η ≠ 0 := by
  refine Pi.isUnit_iff.trans (forall_congr' fun η ↦ ?_)
  let : Field (W.presheaf.stalk η.1) := (isField_stalk_of_mem_genericPoints η.2).toField
  exact isUnit_iff_ne_zero

theorem orderAt_units_inv (f : W.GenericFunctionsˣ) (x : W) :
    W.orderAt ↑f⁻¹ x = -W.orderAt ↑f x := by
  have h := orderAt_mul (x := x) (isUnit_iff_forall_ne_zero.1 f.isUnit _)
    (isUnit_iff_forall_ne_zero.1 f⁻¹.isUnit _)
  rw [f.mul_inv, orderAt_one] at h
  linarith

theorem orderAt_pow {f : W.GenericFunctions} {x : W} (hf : f (W.componentGenericPoint x) ≠ 0)
    (n : ℕ) : W.orderAt (f ^ n) x = n * W.orderAt f x := by
  let : Field (W.presheaf.stalk (W.componentGenericPoint x).1) :=
    (isField_stalk_of_mem_genericPoints (W.componentGenericPoint x).2).toField
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, orderAt_mul (pow_ne_zero n hf) hf, ih]
    push_cast
    ring

/-- On an integral scheme the rational functions are the elements of Mathlib's function field. -/
noncomputable def genericFunctionsEquiv (W : Scheme.{u}) [IsIntegral W] :
    W.GenericFunctions ≃+* W.functionField :=
  letI : Unique (genericPoints W) :=
    { default := ⟨genericPoint W, genericPoint_mem_genericPoints W⟩
      uniq := fun η ↦ Subtype.ext (by simpa [genericPoints_eq_singleton] using η.2) }
  RingEquiv.piUnique fun η : genericPoints W ↦ W.presheaf.stalk η.1

theorem genericFunctionsEquiv_apply (W : Scheme.{u}) [IsIntegral W] (f : W.GenericFunctions) :
    W.genericFunctionsEquiv f = f ⟨genericPoint W, genericPoint_mem_genericPoints W⟩ := rfl

/-- On an integral scheme the order is Mathlib's. -/
theorem orderAt_eq_ord [IsIntegral W] (f : W.GenericFunctions) (x : W) :
    W.orderAt f x = W.ord (W.genericFunctionsEquiv f) x := by
  by_cases hx : coheight x = 1
  · rw [orderAt_eq f hx ⟨genericPoint W, genericPoint_mem_genericPoints W⟩
      ((genericPoint_spec W).specializes (Set.mem_univ x)), ord_eq_ordHom_of_coheight_eq_one hx]
    rfl
  · rw [orderAt_of_coheight_ne_one f hx, ord_eq_zero_of_coheight_neq_one hx]

/-! ### Morphisms which are isomorphisms on local rings -/

omit [IsNormal W] [IsLocallyNoetherian W] in
/-- A morphism which induces an isomorphism of the local rings at a point preserves its
codimension. -/
theorem coheight_apply_of_isIso_stalkMap (h : Y ⟶ W) (y : Y) [IsIso (h.stalkMap y)] :
    coheight (h y) = coheight y := by
  have e := ringKrullDim_eq_of_ringEquiv (asIso (h.stalkMap y)).commRingCatIsoToRingEquiv
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at e
  exact_mod_cast e

section Transfer

variable [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)

theorem genericOrdHom_stalkMap {η y : Y} [IsIso (h.stalkMap y)] (hη : η ∈ genericPoints Y)
    (hη' : h η ∈ genericPoints W) (s : η ⤳ y) (hy : coheight y = 1) (hy' : coheight (h y) = 1)
    (g : W.presheaf.stalk (h η)) :
    genericOrdHom hη s hy (h.stalkMap η g) = genericOrdHom hη' (s.map h.continuous) hy' g := by
  let : Algebra (W.presheaf.stalk (h y)) (W.presheaf.stalk (h η)) :=
    (W.presheaf.stalkSpecializes (s.map h.continuous)).hom.toAlgebra
  let : Algebra (Y.presheaf.stalk y) (Y.presheaf.stalk η) :=
    (Y.presheaf.stalkSpecializes s).hom.toAlgebra
  have := isFractionRing_stalk_of_mem_genericPoints hη s
  have := isFractionRing_stalk_of_mem_genericPoints hη' (s.map h.continuous)
  have : Ring.KrullDimLE 1 (Y.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
  have : Ring.KrullDimLE 1 (W.presheaf.stalk (h y)) := krullDimLE_of_coheight_le hy'.le
  let : Field (W.presheaf.stalk (h η)) := IsFractionRing.toField (W.presheaf.stalk (h y))
  let : Field (Y.presheaf.stalk η) := IsFractionRing.toField (Y.presheaf.stalk y)
  let e := (asIso (h.stalkMap y)).commRingCatIsoToRingEquiv
  have hE : (h.stalkMap η).hom = (IsFractionRing.ringEquivOfRingEquiv (K := W.presheaf.stalk (h η))
      (L := Y.presheaf.stalk η) e : W.presheaf.stalk (h η) →+* Y.presheaf.stalk η) := by
    refine IsFractionRing.ringHom_ext (A := W.presheaf.stalk (h y)) fun a ↦ ?_
    refine (h.stalkSpecializes_stalkMap_apply η y s a).trans ?_
    exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap e a).symm
  refine (congrArg _ (DFunLike.congr_fun hE g)).trans ?_
  exact Ring.ordFrac_ringEquiv e _ (IsFractionRing.ringEquivOfRingEquiv_algebraMap e) g

/-- **Orders are unchanged** by a morphism which induces an isomorphism of the local rings. -/
theorem orderAt_genericPullback (hh : IsMaximallyDominating h)
    (f : W.GenericFunctions) (y : Y) [IsIso (h.stalkMap y)] :
    Y.orderAt (h.genericPullback hh f) y = W.orderAt f (h y) := by
  have e := coheight_apply_of_isIso_stalkMap h y
  by_cases hy : coheight y = 1
  · have s := Y.componentGenericPoint_specializes y
    rw [orderAt_eq _ hy _ s, orderAt_eq f (e.trans hy) ⟨_, hh.mapsTo (Y.componentGenericPoint y).2⟩
      (s.map h.continuous), Hom.genericPullback_apply, genericOrdHom_stalkMap h _
      (hh.mapsTo (Y.componentGenericPoint y).2) s hy (e.trans hy)]
  · rw [orderAt_of_coheight_ne_one _ hy, orderAt_of_coheight_ne_one _ (e ▸ hy)]

end Transfer

/-! ### Rational functions without poles -/

section Integral

variable (V : W.Opens) [IsIntegral V]

omit [IsNormal W] [IsLocallyNoetherian W] in
/-- Over an integral open subscheme, an element of the local ring at the generic point comes from
the local ring at `x` in `W` if and only if it does in `V`. -/
theorem mem_range_stalkSpecializes_iff {x : V.toScheme} (h : V.ι (genericPoint V) ⤳ V.ι x)
    (g : W.presheaf.stalk (V.ι (genericPoint V))) :
    g ∈ Set.range (W.presheaf.stalkSpecializes h) ↔
      V.ι.stalkMap (genericPoint V) g ∈
        (algebraMap (V.toScheme.presheaf.stalk x) V.toScheme.functionField).range := by
  have s : genericPoint V ⤳ x := (genericPoint_spec V).specializes (Set.mem_univ x)
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨V.ι.stalkMap x a, (V.ι.stalkSpecializes_stalkMap_apply _ x s a).symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (V.ι.stalkMap x)).2 b
    refine ⟨a, (ConcreteCategory.bijective_of_isIso (V.ι.stalkMap (genericPoint V))).1 ?_⟩
    exact (V.ι.stalkSpecializes_stalkMap_apply _ x s a).trans hb

theorem orderAt_opens (f : W.GenericFunctions) (x : V.toScheme) :
    V.toScheme.ord (V.ι.stalkMap (genericPoint V)
      (f ⟨_, genericPoint_opens_mem_genericPoints V⟩)) x = W.orderAt f (V.ι x) := by
  have := isLocallyNoetherian_of_isOpenImmersion V.ι
  rw [← orderAt_genericPullback V.ι (isMaximallyDominating_of_flat V.ι) f x, orderAt_eq_ord]
  exact congrArg (V.toScheme.ord · x)
    (Scheme.Hom.genericPullback_apply V.ι (isMaximallyDominating_of_flat V.ι) f
      ⟨_, genericPoint_mem_genericPoints _⟩).symm

end Integral

/-- At a point of codimension one, the order of `f` is nonnegative if and only if `f` comes from the
local ring, unless `f` is zero on the component. -/
theorem orderAt_nonneg_iff {f : W.GenericFunctions} {x : W} (hx : coheight x = 1)
    {η : genericPoints W} (h : (η : W) ⤳ x) (hf : f η ≠ 0) :
    0 ≤ W.orderAt f x ↔ f η ∈ Set.range (W.presheaf.stalkSpecializes h) := by
  obtain ⟨V, hxV, _⟩ := exists_isIntegral_opens_mem x
  have := isLocallyNoetherian_of_isOpenImmersion V.ι
  obtain ⟨x, rfl⟩ : ∃ y : V.toScheme, V.ι y = x := ⟨⟨x, hxV⟩, rfl⟩
  obtain rfl : η = ⟨_, genericPoint_opens_mem_genericPoints V⟩ :=
    Subtype.ext (eq_genericPoint_of_specializes V hxV η.2 h)
  rw [← orderAt_opens V, mem_range_stalkSpecializes_iff V h,
    mem_range_algebraMap_stalk_iff_zero_le_ord
      ((coheight_apply_of_isIso_stalkMap V.ι x).symm.trans hx)]
  exact (map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (V.ι.stalkMap (genericPoint V))).1).2 hf

omit [IsLocallyNoetherian W] in
open scoped Classical in
/-- The rational function that is `a ≠ 0` on one component and `1` on the others is a unit. -/
private theorem isUnit_update_one {η : genericPoints W} {a : W.presheaf.stalk η.1} (ha : a ≠ 0) :
    IsUnit (Function.update (1 : W.GenericFunctions) η a) := by
  refine isUnit_iff_forall_ne_zero.2 fun ζ ↦ ?_
  by_cases h : ζ = η
  · subst h
    rwa [Function.update_self]
  · have : Nontrivial (W.presheaf.stalk ζ.1) := inferInstance
    rw [Function.update_of_ne h]
    exact one_ne_zero

/-- Every integer is the order of a rational function at a given point of codimension one. -/
theorem exists_orderAt_eq {x : W} (hx : coheight x = 1) (n : ℤ) :
    ∃ f : W.GenericFunctionsˣ, W.orderAt f x = n := by
  classical
  have hs := W.componentGenericPoint_specializes x
  let : Algebra (W.presheaf.stalk x) (W.presheaf.stalk (W.componentGenericPoint x).1) :=
    (W.presheaf.stalkSpecializes hs).hom.toAlgebra
  have := isFractionRing_stalk_of_mem_genericPoints (W.componentGenericPoint x).2 hs
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hx
  let : Field (W.presheaf.stalk (W.componentGenericPoint x).1) :=
    IsFractionRing.toField (W.presheaf.stalk x)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (W.presheaf.stalk x)
  let g : W.GenericFunctions := Function.update 1 (W.componentGenericPoint x) (algebraMap _ _ ϖ)
  have hg : g (W.componentGenericPoint x) = algebraMap _ _ ϖ := Function.update_self ..
  have hu : IsUnit g := isUnit_update_one <|
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hϖ.ne_zero
  have h1 : W.orderAt hu.unit x = 1 := by
    have e : genericOrdHom (W.componentGenericPoint x).2 hs hx (g (W.componentGenericPoint x)) =
        WithZero.exp 1 := by
      rw [hg]
      exact Ring.ordFrac_irreducible hϖ
    rw [IsUnit.unit_spec, orderAt_eq g hx _ hs, e]
    exact toAdd_ofAdd _
  refine ⟨hu.unit ^ n, ?_⟩
  have h2 (f g : W.GenericFunctionsˣ) : W.orderAt ↑(f * g) x = W.orderAt f x + W.orderAt g x :=
    orderAt_mul (isUnit_iff_forall_ne_zero.1 f.isUnit _) (isUnit_iff_forall_ne_zero.1 g.isUnit _)
  let φ : W.GenericFunctionsˣ →* Multiplicative ℤ :=
    MonoidHom.mk' (fun f ↦ .ofAdd (W.orderAt f x)) fun f g ↦ congrArg Multiplicative.ofAdd (h2 f g)
  have h3 : φ (hu.unit ^ n) = Multiplicative.ofAdd (n * 1) := by
    rw [map_zpow, ← smul_eq_mul, ofAdd_zsmul]
    exact congrArg (Multiplicative.ofAdd · ^ n) h1
  exact (congrArg Multiplicative.toAdd h3).trans (mul_one n)

/-- The order of a sum is at least the minimum of the orders. -/
theorem min_orderAt_le_orderAt_add {f g : W.GenericFunctions} {x : W}
    (h0 : (f + g) (W.componentGenericPoint x) ≠ 0) :
    min (W.orderAt f x) (W.orderAt g x) ≤ W.orderAt (f + g) x := by
  by_cases hx : coheight x = 1
  swap
  · simp [orderAt_of_coheight_ne_one _ hx]
  obtain ⟨V, hxV, _⟩ := exists_isIntegral_opens_mem x
  have := isLocallyNoetherian_of_isOpenImmersion V.ι
  obtain ⟨x, rfl⟩ : ∃ y : V.toScheme, V.ι y = x := ⟨⟨x, hxV⟩, rfl⟩
  have e : W.componentGenericPoint (V.ι x) = ⟨_, genericPoint_opens_mem_genericPoints V⟩ :=
    Subtype.ext (eq_genericPoint_of_specializes V hxV (Subtype.prop _)
      (W.componentGenericPoint_specializes _))
  have := DCAG.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk
    ((coheight_apply_of_isIso_stalkMap V.ι x).symm.trans hx)
  rw [e] at h0
  simp only [← orderAt_opens V, Pi.add_apply, map_add]
  refine Scheme.ord_add ?_
  rw [← map_add]
  exact (map_ne_zero_iff _ (ConcreteCategory.bijective_of_isIso
    (V.ι.stalkMap (genericPoint V))).1).2 h0

/-- **The theorem of Hartogs at a point**: a rational function whose orders are nonnegative at all
points of codimension one which specialize to `w` comes from the local ring at `w`.  AxiomMath's
`AlgebraicGeometry.Scheme.mem_range_algebraMap_stalk_of_forall_zero_le_ord`, [Stacks, Tag 031T]. -/
theorem mem_range_stalkSpecializes_of_forall_orderAt_nonneg {f : W.GenericFunctions} {w : W}
    {η : genericPoints W} (h : (η : W) ⤳ w)
    (hf : ∀ x : W, coheight x = 1 → x ⤳ w → 0 ≤ W.orderAt f x) :
    f η ∈ Set.range (W.presheaf.stalkSpecializes h) := by
  by_cases h0 : f η = 0
  · exact ⟨0, by rw [h0, map_zero]⟩
  obtain ⟨V, hwV, _⟩ := exists_isIntegral_opens_mem w
  have := isLocallyNoetherian_of_isOpenImmersion V.ι
  obtain ⟨w, rfl⟩ : ∃ y : V.toScheme, V.ι y = w := ⟨⟨w, hwV⟩, rfl⟩
  obtain rfl : η = ⟨_, genericPoint_opens_mem_genericPoints V⟩ :=
    Subtype.ext (eq_genericPoint_of_specializes V hwV η.2 h)
  rw [mem_range_stalkSpecializes_iff V h]
  refine mem_range_algebraMap_stalk_of_forall_zero_le_ord w ((map_ne_zero_iff _
    (ConcreteCategory.bijective_of_isIso (V.ι.stalkMap (genericPoint V))).1).2 h0) fun y hy hyw ↦ ?_
  rw [orderAt_opens V]
  exact hf _ ((coheight_apply_of_isIso_stalkMap V.ι y).trans hy) (hyw.map V.ι.continuous)

/-- **Orders and pullback**: if the order of `f` is at most the order of `g` at all points of
codimension one which specialize to `h y`, then the order of the pullback of `f` at `y` is at most
that of the pullback of `g`. -/
theorem orderAt_genericPullback_mono [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
    (hh : IsMaximallyDominating h) {f g : W.GenericFunctions}
    (hf : ∀ η, f η ≠ 0) (hg : ∀ η, g η ≠ 0) (y : Y)
    (hfg : ∀ x : W, coheight x = 1 → x ⤳ h y → W.orderAt f x ≤ W.orderAt g x) :
    Y.orderAt (h.genericPullback hh f) y ≤ Y.orderAt (h.genericPullback hh g) y := by
  by_cases hy : coheight y = 1
  swap
  · rw [orderAt_of_coheight_ne_one _ hy, orderAt_of_coheight_ne_one _ hy]
  obtain ⟨f, rfl⟩ := isUnit_iff_forall_ne_zero.2 hf
  have hne {k : W.GenericFunctions} (hk : ∀ η, k η ≠ 0) (η) : h.genericPullback hh k η ≠ 0 :=
    isUnit_iff_forall_ne_zero.1 ((isUnit_iff_forall_ne_zero.2 hk).map (h.genericPullback hh)) η
  let q : W.GenericFunctions := g * ↑f⁻¹
  have hq : ∀ η, q η ≠ 0 :=
    isUnit_iff_forall_ne_zero.1 ((isUnit_iff_forall_ne_zero.2 hg).mul f⁻¹.isUnit)
  have s := Y.componentGenericPoint_specializes y
  obtain ⟨a, ha⟩ := mem_range_stalkSpecializes_of_forall_orderAt_nonneg (f := q)
    (η := ⟨_, hh.mapsTo (Y.componentGenericPoint y).2⟩) (s.map h.continuous) fun x hx hxy ↦ by
      rw [orderAt_mul (hg _) (isUnit_iff_forall_ne_zero.1 f⁻¹.isUnit _), orderAt_units_inv]
      linarith [hfg x hx hxy]
  have h0 : 0 ≤ Y.orderAt (h.genericPullback hh q) y := by
    rw [orderAt_nonneg_iff hy s (hne hq _), Hom.genericPullback_apply, ← ha]
    exact ⟨h.stalkMap y a, (h.stalkSpecializes_stalkMap_apply _ y s a).symm⟩
  have e : g = q * f := by simp [q, mul_assoc]
  rw [e, map_mul, orderAt_mul (hne hq _) (hne hf _)]
  linarith

/-- Every point has a neighbourhood with only finitely many points at which the order of a given
rational function is not zero.  On an integral scheme this is AxiomMath's
`DCAG.Chow.locallyFiniteSupport_ord`, [Stacks, Tag 02RL]. -/
theorem exists_mem_nhds_finite_support_orderAt (f : W.GenericFunctions) (w : W) :
    ∃ t ∈ 𝓝 w, (t ∩ Function.support (W.orderAt f)).Finite := by
  obtain ⟨V, hwV, _⟩ := exists_isIntegral_opens_mem w
  have : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  obtain ⟨w, rfl⟩ : ∃ y : V.toScheme, V.ι y = w := ⟨⟨w, hwV⟩, rfl⟩
  obtain ⟨t, ht, hfin⟩ := DCAG.Chow.locallyFiniteSupport_ord V.toScheme
    (V.ι.stalkMap (genericPoint V) (f ⟨_, genericPoint_opens_mem_genericPoints V⟩)) w
  refine ⟨V.ι '' t, V.ι.isOpenEmbedding.isOpenMap.image_mem_nhds ht, (hfin.image V.ι).subset ?_⟩
  rintro _ ⟨⟨x, hx, rfl⟩, h0⟩
  exact ⟨x, ⟨hx, fun h1 ↦ h0 ((orderAt_opens V f x).symm.trans h1)⟩, rfl⟩

end AlgebraicGeometry.Scheme
