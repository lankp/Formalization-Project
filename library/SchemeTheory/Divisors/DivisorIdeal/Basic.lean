/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.DivisorIdeal.Defs
public import SchemeTheory.Divisors.DivisorSheaf.Multiples
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.RatCartier.Support

/-!
# The sections of the ideal sheaf of a divisor

Let `D ≤ 0` be a divisor with integral coefficients on a normal locally Noetherian scheme `W`.  The
sections of the ideal sheaf $\mathcal{O}_W(D)$ over an affine open subset are the functions `t` with
$\operatorname{ord}_F(t) \geq -\operatorname{coeff}_F(D)$ for every prime divisor `F`.  If `D` is
locally principal, then this ideal is invertible.

## Main results

* `AlgebraicGeometry.mem_ideal_divisorIdeal_iff`: the sections over affine open subsets.
* `AlgebraicGeometry.Scheme.mem_maximalIdeal_pow_iff_le_orderAt`: powers of the maximal ideal in
  terms of the order.
* `AlgebraicGeometry.mem_ideal_divisorIdeal_iff_isDivisorSection`: the sections in terms of the
  order.
* `AlgebraicGeometry.isEffectiveCartierDivisor_divisorIdeal`: the ideal is invertible.
* `AlgebraicGeometry.nonempty_idealSheafOfModules_divisorIdeal_iso`: the ideal as a module.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 (1) and
  Remark 10.15.

## Tags

Weil divisor, Cartier divisor, ideal sheaf, invertible ideal
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order Opposite

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}}

/-- A compact subset contains only finitely many points at which the coefficient of a divisor is not
zero. -/
theorem AlgebraicCycle.finite_support_inter_of_isCompact {R : Type*} [Zero R]
    (D : AlgebraicCycle W R) {K : Set W} (hK : IsCompact K) : (D.support ∩ K).Finite := by
  have h := D.locallyFiniteSupport.locallyFinite_support.finite_nonempty_inter_compact hK
  refine (h.image Subtype.val).subset fun x hx ↦ ⟨⟨x, hx.1⟩, ⟨x, ?_, hx.2⟩, rfl⟩
  simp

/-- A function on the open subset `f ≠ 0` of an affine open subset `U` which lies in the powers
$\mathfrak{m}_x^{-D(x)}$ is, up to a power of `f`, the restriction of such a function on `U`. -/
private theorem mem_map_ideal_basicOpen_of_forall (D : AlgebraicCycle W ℤ) (U : W.affineOpens)
    (f : Γ(W, U)) {I : Ideal Γ(W, U)}
    (hI : ∀ t, t ∈ I ↔ ∀ (x : W) (hx : x ∈ U.1), coheight x = 1 →
      W.presheaf.germ U.1 x hx t ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk x) ^ (-D x).toNat)
    {b : Γ(W, W.basicOpen f)} (hb : ∀ (x : W) (hx : x ∈ W.basicOpen f), coheight x = 1 →
      W.presheaf.germ (W.basicOpen f) x hx b ∈
        IsLocalRing.maximalIdeal (W.presheaf.stalk x) ^ (-D x).toNat) :
    b ∈ I.map (W.presheaf.map (homOfLE <| W.basicOpen_le f).op).hom := by
  obtain ⟨n, a, ha⟩ := exists_eq_pow_mul_of_isAffineOpen W U.1 U.2 f b
  have hfin := D.finite_support_inter_of_isCompact U.2.isCompact
  let N : ℕ := ∑ x ∈ hfin.toFinset, (-D x).toNat
  have hN : f ^ N * a ∈ I := (hI _).2 fun x hx h1 ↦ by
    by_cases h0 : D x = 0
    · simp [h0]
    rw [map_mul, map_pow]
    by_cases hxf : x ∈ W.basicOpen f
    · refine Ideal.mul_mem_left _ _ ?_
      rw [← W.presheaf.germ_res_apply (homOfLE <| W.basicOpen_le f) x hxf]
      refine (congrArg (W.presheaf.germ (W.basicOpen f) x hxf) ha).symm ▸ ?_
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (hb x hxf h1)
    · refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (Ideal.pow_mem_pow
        ((IsLocalRing.mem_maximalIdeal _).2 fun h ↦ hxf ((W.mem_basicOpen f x hx).2 h)) N))
      exact Finset.single_le_sum (f := fun x ↦ (-D x).toNat) (fun _ _ ↦ Nat.zero_le _)
        (hfin.mem_toFinset.2 ⟨h0, hx⟩)
  have h1 := Ideal.mem_map_of_mem (W.presheaf.map (homOfLE <| W.basicOpen_le f).op).hom hN
  have hu : IsUnit (W.presheaf.map (homOfLE <| W.basicOpen_le f).op f) :=
    W.toRingedSpace.isUnit_res_basicOpen f
  have e : (W.presheaf.map (homOfLE <| W.basicOpen_le f).op).hom (f ^ N * a) =
      (W.presheaf.map (homOfLE <| W.basicOpen_le f).op f) ^ (N + n) * b := by
    rw [map_mul, map_pow, pow_add, mul_assoc]
    exact congrArg _ ha
  rw [e] at h1
  exact (Ideal.unit_mul_mem_iff_mem _ (hu.pow _)).1 h1

/-- The sections of the ideal sheaf of a divisor over an affine open subset. -/
theorem mem_ideal_divisorIdeal_iff (D : AlgebraicCycle W ℤ) (U : W.affineOpens) (t : Γ(W, U)) :
    t ∈ (divisorIdeal D).ideal U ↔ ∀ (x : W) (hx : x ∈ U.1), coheight x = 1 →
      W.presheaf.germ U.1 x hx t ∈
        IsLocalRing.maximalIdeal (W.presheaf.stalk x) ^ (-D x).toNat := by
  let I (U : W.affineOpens) : Ideal Γ(W, U) := ⨅ (x : W) (hx : x ∈ U.1) (_ : coheight x = 1),
    (IsLocalRing.maximalIdeal (W.presheaf.stalk x) ^ (-D x).toNat).comap
      (W.presheaf.germ U.1 x hx).hom
  have hI (U : W.affineOpens) (t : Γ(W, U)) : t ∈ I U ↔ ∀ (x : W) (hx : x ∈ U.1),
      coheight x = 1 → W.presheaf.germ U.1 x hx t ∈
        IsLocalRing.maximalIdeal (W.presheaf.stalk x) ^ (-D x).toNat := by
    simp only [I, Ideal.mem_iInf, Ideal.mem_comap]
  suffices h : ∀ (U : W.affineOpens) (f : Γ(W, U)),
      (I U).map (W.presheaf.map (homOfLE <| W.basicOpen_le f).op).hom =
        I (W.affineBasicOpen f) by
    let J : W.IdealSheafData := ⟨I, h, _, rfl⟩
    have e : (divisorIdeal D).ideal U = I U :=
      congrArg (fun K : W.IdealSheafData ↦ K.ideal U) (Scheme.IdealSheafData.ofIdeals_ideal J)
    rw [e, hI]
  intro U f
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun a ha ↦
    (hI (W.affineBasicOpen f) _).2 fun x hx h1 ↦ ?_) fun b hb ↦ ?_
  · have h2 := (hI U a).1 ha x (W.basicOpen_le f hx) h1
    rwa [← W.presheaf.germ_res_apply (homOfLE <| W.basicOpen_le f) x hx] at h2
  · exact mem_map_ideal_basicOpen_of_forall D U f (hI _)
      ((hI (W.affineBasicOpen f) b).1 hb)

/-- Every section is given by a rational function. -/
theorem Scheme.exists_genericFunctions_germ_eq {U : W.Opens} (t : Γ(W, U)) :
    ∃ f : W.GenericFunctions, ∀ (η : genericPoints W) (hη : η.1 ∈ U),
      W.presheaf.germ U η.1 hη t = f η := by
  classical
  exact ⟨fun η ↦ if hη : η.1 ∈ U then W.presheaf.germ U η.1 hη t else 0,
    fun η hη ↦ by simp [hη]⟩

variable [IsNormal W] [IsLocallyNoetherian W]

/-- At a point of codimension one, an element of the local ring lies in the `n`-th power of the
maximal ideal if and only if it is zero or its order is at least `n`. -/
theorem Scheme.mem_maximalIdeal_pow_iff_le_orderAt {f : W.GenericFunctions} {x : W}
    (hx : coheight x = 1) {a : W.presheaf.stalk x} (n : ℕ)
    (ha : W.presheaf.stalkSpecializes (W.componentGenericPoint_specializes x) a =
      f (W.componentGenericPoint x)) :
    a ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk x) ^ n ↔
      (f (W.componentGenericPoint x) ≠ 0 → n ≤ W.orderAt f x) := by
  have hs := W.componentGenericPoint_specializes x
  let : Algebra (W.presheaf.stalk x) (W.presheaf.stalk (W.componentGenericPoint x).1) :=
    (W.presheaf.stalkSpecializes hs).hom.toAlgebra
  have := isFractionRing_stalk_of_mem_genericPoints (W.componentGenericPoint x).2 hs
  have := isDiscreteValuationRing_stalk_of_coheight_eq_one hx
  let : Field (W.presheaf.stalk (W.componentGenericPoint x).1) :=
    IsFractionRing.toField (W.presheaf.stalk x)
  have ha' : algebraMap (W.presheaf.stalk x) (W.presheaf.stalk (W.componentGenericPoint x).1) a =
    f (W.componentGenericPoint x) := ha
  by_cases h0 : a = 0
  · simp [← ha', h0]
  have hf : f (W.componentGenericPoint x) ≠ 0 :=
    ha' ▸ (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 h0
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (W.presheaf.stalk x)
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible h0 hϖ
  have e : genericOrdHom (W.componentGenericPoint x).2 hs hx (f (W.componentGenericPoint x)) =
      WithZero.exp (k : ℤ) := by
    rw [← ha', map_mul, map_pow, map_mul, map_pow]
    have h1 : genericOrdHom (W.componentGenericPoint x).2 hs hx
      (algebraMap (W.presheaf.stalk x) _ (u : W.presheaf.stalk x)) = 1 :=
        Ring.ordFrac_of_isUnit u.isUnit
    have h2 : genericOrdHom (W.componentGenericPoint x).2 hs hx
      (algebraMap (W.presheaf.stalk x) _ ϖ) = WithZero.exp 1 := Ring.ordFrac_irreducible hϖ
    rw [h1, h2, one_mul, ← WithZero.exp_nsmul, nsmul_one]
  have hk : W.orderAt f x = k := by
    rw [orderAt_eq f hx _ hs, e]
    exact toAdd_ofAdd _
  rw [hk, Nat.cast_le, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    Units.dvd_mul_left, pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit]
  exact ⟨fun h _ ↦ h, fun h ↦ h hf⟩

/-- **Remark 10.15** (`rem:klt-models-round`), the local sections: over an affine open subset `U`,
the sections of the ideal $\mathcal{O}_W(D)$ are the functions `t` on `U` with
$\operatorname{ord}_F(t) \geq -\operatorname{coeff}_F(D)$ for every prime divisor `F` which meets
`U`. The function `t` is given by its germs `f` at the generic points, and there is no condition on
the components on which it is zero.

Source statement: "Its local sections are the functions $t$ with
$\operatorname{ord}_F(t) \geq \lceil \operatorname{coeff}_F(G) \rceil$ for every prime divisor $F$
(see [Definition 9.2 (1)])."

This is the case $D = -\lceil G \rceil$. -/
@[paper Lan26m "rem:klt-models-round" "(sections)"]
theorem mem_ideal_divisorIdeal_iff_isDivisorSection {D : AlgebraicCycle W ℤ} (h0 : D ≤ 0)
    (U : W.affineOpens) {t : Γ(W, U)} {f : W.GenericFunctions}
    (hf : ∀ (η : genericPoints W) (hη : η.1 ∈ U.1), W.presheaf.germ U.1 η.1 hη t = f η) :
    t ∈ (divisorIdeal D).ideal U ↔ IsDivisorSection D U f := by
  rw [mem_ideal_divisorIdeal_iff]
  refine forall₃_congr fun x hx h1 ↦ ?_
  rw [Scheme.mem_maximalIdeal_pow_iff_le_orderAt h1 (f := f) (-D x).toNat
    (by rw [W.presheaf.germ_stalkSpecializes_apply]; exact hf _ _)]
  refine forall_congr' fun _ ↦ ?_
  have : D x ≤ 0 := h0 x
  lia

/-- If $-D = \operatorname{div}(g)$ on an affine open subset `V`, then the ideal of `D` over `V` is
generated by `g`. -/
theorem IsLocalEquation.ideal_divisorIdeal_eq_span {D : AlgebraicCycle W ℤ} (h0 : D ≤ 0)
    {V : W.affineOpens} {u : W.GenericFunctionsˣ} (hu : IsLocalEquation (-D).toRat 1 V u)
    {s : Γ(W, V)} (hs : ∀ (η : genericPoints W) (hη : η.1 ∈ V.1),
      W.presheaf.germ V.1 η.1 hη s = (u : W.GenericFunctions) η) :
    (divisorIdeal D).ideal V = Ideal.span {s} := by
  have hord (y : W) (hy : y ∈ V.1) : W.orderAt u y = -D y := by
    have := hu.mul_apply_eq y hy
    simp only [Nat.cast_one, one_mul, AlgebraicCycle.toRat_apply] at this
    exact_mod_cast this.symm
  ext t
  obtain ⟨f, hf⟩ := Scheme.exists_genericFunctions_germ_eq t
  rw [mem_ideal_divisorIdeal_iff_isDivisorSection h0 V hf, Ideal.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨r, hr⟩ := (Scheme.exists_section_iff_forall_orderAt_nonneg V.1
      (f * ↑u⁻¹ : W.GenericFunctions)).2 fun y hy h1 ↦ by
        by_cases hy0 : f (W.componentGenericPoint y) = 0
        · rw [Scheme.orderAt_eq_zero_of_apply_eq_zero (by rw [Pi.mul_apply, hy0, zero_mul])]
        · rw [Scheme.orderAt_mul hy0 (Scheme.isUnit_iff_forall_ne_zero.1 u⁻¹.isUnit _),
            Scheme.orderAt_units_inv, hord y hy, neg_neg]
          exact h y hy h1 hy0
    refine ⟨r, Scheme.eq_of_forall_germ_genericPoints_eq fun η hη ↦ ?_⟩
    rw [map_mul, hs η hη, hr η hη, hf η hη, Pi.mul_apply, mul_left_comm, ← Pi.mul_apply, u.mul_inv,
      Pi.one_apply, mul_one]
  · rintro ⟨r, rfl⟩ y hy h1 hy0
    obtain ⟨k, hk⟩ := Scheme.exists_genericFunctions_germ_eq r
    have hy' := (W.componentGenericPoint_specializes y).mem_open V.1.isOpen hy
    have e : f (W.componentGenericPoint y) =
        ((u : W.GenericFunctions) * k) (W.componentGenericPoint y) := by
      rw [← hf _ hy', map_mul, hs _ hy', hk _ hy', Pi.mul_apply]
    rw [e] at hy0
    rw [Scheme.orderAt_congr e, Scheme.orderAt_mul (hu.ne_zero _) (right_ne_zero_of_mul hy0),
      hord y hy]
    have := (Scheme.exists_section_iff_forall_orderAt_nonneg V.1 k).1 ⟨r, hk⟩ y hy h1
    lia

/-- For a locally principal divisor `D ≤ 0` the ideal $\mathcal{O}_W(D)$ of $\mathcal{O}_W$ is
invertible.  In AxiomMath's words, it is the ideal of an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_divisorIdeal {D : AlgebraicCycle W ℤ} (hD : D.IsLocallyPrincipal)
    (h0 : D ≤ 0) : DCAG.Divisors.IsEffectiveCartierDivisor (divisorIdeal D) := by
  refine DCAG.Divisors.isEffectiveCartierDivisor_of_forall_exists_affineOpen _ fun x ↦ ?_
  obtain ⟨Ω, g, hx, hg⟩ := hD.neg x
  obtain ⟨V, hV, hxV, hVΩ⟩ := exists_isAffineOpen_mem_and_subset hx
  have hgV : IsLocalEquation (-D).toRat 1 V g :=
    ⟨hg.ne_zero, fun y hy ↦ hg.mul_apply_eq y (hVΩ hy)⟩
  obtain ⟨s, hs⟩ := hgV.exists_section fun y ↦ by
    have h1 : D y ≤ 0 := h0 y
    simpa using h1
  obtain ⟨u, rfl⟩ := Scheme.isUnit_iff_forall_ne_zero.2 hg.ne_zero
  refine ⟨V, hV, hxV, s, ?_, hgV.ideal_divisorIdeal_eq_span (V := ⟨V, hV⟩) h0 hs⟩
  refine isRegular_iff_mem_nonZeroDivisors.2 (mem_nonZeroDivisors_iff_right.2 fun r hr ↦ ?_)
  refine Scheme.eq_of_forall_germ_genericPoints_eq fun η hη ↦ ?_
  have h1 := congrArg (W.presheaf.germ V η.1 hη) hr
  rw [map_mul, hs η hη, map_zero] at h1
  rw [map_zero]
  exact ((u.isUnit.map (Pi.evalRingHom _ η)).mul_left_eq_zero).1 h1

/-! ### The ideal as a module -/

open DCAG.Divisors in
/-- The sections of the ideal sheaf of a divisor over an open subset, as rational functions. -/
theorem exists_idealSheafSection_eq_iff_isDivisorSection {D : AlgebraicCycle W ℤ} (h0 : D ≤ 0)
    {V : W.Opens} {t : Γ(W, V)} {f : W.GenericFunctions}
    (hf : ∀ (η : genericPoints W) (hη : η.1 ∈ V), W.presheaf.germ V η.1 hη t = f η) :
    (∃ y, idealSheafSection (divisorIdeal D) y = t) ↔ IsDivisorSection D V f := by
  have hres (U : W.affineOpens) (hU : U.1 ≤ V) :
      (divisorIdeal D).subschemeι.app U (W.presheaf.map (homOfLE hU).op t) = 0 ↔
        IsDivisorSection D U f := by
    rw [subschemeι_app_eq_zero_iff_exists_idealSheafSection,
      ← mem_ideal_iff_exists_idealSheafSection]
    refine mem_ideal_divisorIdeal_iff_isDivisorSection h0 U fun η hη ↦ ?_
    rw [← hf η (hU hη), W.presheaf.germ_res_apply]
  have hnat (U : W.affineOpens) (hU : U.1 ≤ V) :
      (divisorIdeal D).subschemeι.app U (W.presheaf.map (homOfLE hU).op t) =
        (divisorIdeal D).subscheme.presheaf.map
          ((Opens.map (divisorIdeal D).subschemeι.base).map (homOfLE hU)).op
            ((divisorIdeal D).subschemeι.app V t) :=
    ConcreteCategory.congr_hom ((divisorIdeal D).subschemeι.naturality (homOfLE hU).op) t
  rw [← subschemeι_app_eq_zero_iff_exists_idealSheafSection]
  constructor
  · intro h x hx
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hx
    exact (hres ⟨U, hU⟩ hUV).1 (by rw [hnat ⟨U, hU⟩ hUV, h, map_zero]) x hxU
  · intro h
    refine TopCat.Presheaf.section_ext (divisorIdeal D).subscheme.sheaf _ _ _ fun z hz ↦ ?_
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset
      (show (divisorIdeal D).subschemeι z ∈ V from hz)
    have h1 := (hres ⟨U, hU⟩ hUV).2 (h.mono hUV)
    rw [hnat ⟨U, hU⟩ hUV] at h1
    have h2 := congrArg ((divisorIdeal D).subscheme.presheaf.germ
      ((divisorIdeal D).subschemeι ⁻¹ᵁ U) z hxU) h1
    exact (((divisorIdeal D).subscheme.presheaf.germ_res_apply _ z hxU _).symm.trans h2).trans
      ((map_zero _).trans (map_zero _).symm)

open DCAG.Divisors in
/-- For a divisor `D ≤ 0`, a section of the ideal sheaf of `D` is a section of $\mathcal{O}_W(D)$
with the same rational function. -/
private theorem exists_divisorSheafValues_eq_germ_idealSheafSection {D : AlgebraicCycle W ℤ}
    (h0 : D ≤ 0) (V : W.Opens) (y : (idealSheafOfModules (divisorIdeal D)).val.obj (op V)) :
    ∃ s : (divisorSheaf D : _root_.SheafOfModules.{u} (structureSheafRing W.toRingedSpace)).val.obj
        (op V), ∀ (η : genericPoints W) (hη : η.1 ∈ V), divisorSheafValues D V s η =
          W.presheaf.germ V η.1 hη (idealSheafSection (divisorIdeal D) y) := by
  obtain ⟨f, hf⟩ := Scheme.exists_genericFunctions_germ_eq (idealSheafSection (divisorIdeal D) y)
  obtain ⟨s, hs⟩ := exists_divisorSheafValues_eq
    ((exists_idealSheafSection_eq_iff_isDivisorSection h0 hf).1 ⟨y, rfl⟩)
  exact ⟨s, fun η hη ↦ (hs η hη).trans (hf η hη).symm⟩

open DCAG.Divisors in
/-- The inclusion of the ideal sheaf of a divisor `D ≤ 0` into the rational functions has values in
$\mathcal{O}_W(D)$. -/
private theorem exists_idealSheafOfModules_hom_divisorSheaf {D : AlgebraicCycle W ℤ} (h0 : D ≤ 0) :
    ∃ g : idealSheafOfModules (divisorIdeal D) ⟶ divisorSheaf D, ∀ (V : W.Opens)
      (y : (idealSheafOfModules (divisorIdeal D)).val.obj (op V)) (η : genericPoints W)
      (hη : η.1 ∈ V), divisorSheafValues D V (g.val.app (op V) y) η =
        W.presheaf.germ V η.1 hη (idealSheafSection (divisorIdeal D) y) := by
  let I := divisorIdeal D
  let N := idealSheafOfModules I
  let F : _root_.SheafOfModules.{u} (structureSheafRing W.toRingedSpace) := divisorSheaf D
  choose φ hφ using exists_divisorSheafValues_eq_germ_idealSheafSection h0
  let g : N ⟶ F := ⟨
    { app V := ModuleCat.ofHom (X := N.val.obj V) (Y := F.val.obj V)
        { toFun := φ V.unop
          map_add' y y' := by
            refine divisorSheaf_section_ext fun η hη ↦ (hφ _ _ η hη).trans ?_
            refine (map_add ((W.presheaf.germ V.unop η.1 hη).hom.toAddMonoidHom.comp
              ((Limits.kernel.ι (subschemeStructureHom I)).val.app V).hom.toAddMonoidHom)
                y y').trans ?_
            exact (congrArg₂ (· + ·) (hφ _ y η hη) (hφ _ y' η hη)).symm.trans
              (congrFun (map_add (divisorSheafValues D V.unop) _ _) η).symm
          map_smul' r y := by
            refine divisorSheaf_section_ext fun η hη ↦ (hφ _ _ η hη).trans ?_
            refine (congrArg (W.presheaf.germ V.unop η.1 hη)
              (idealSheafSection_smulSectionMap I y r)).trans ?_
            exact (map_mul _ _ _).trans ((congrArg _ (hφ _ y η hη)).symm.trans
              (divisorSheafValues_smul (D := D) r (φ V.unop y) hη).symm) }
      naturality {V V'} i := by
        ext y
        refine divisorSheaf_section_ext fun η hη ↦ (hφ _ _ η hη).trans ?_
        have h1 : idealSheafSection I (V := V'.unop) (N.val.map i y) =
            W.presheaf.map i (idealSheafSection I y) :=
          PresheafOfModules.naturality_apply (Limits.kernel.ι (subschemeStructureHom I)).val i y
        refine (congrArg (W.presheaf.germ V'.unop η.1 hη) h1).trans
          ((W.presheaf.germ_res_apply i.unop η.1 hη _).trans ?_)
        exact (hφ _ y η _).symm.trans (divisorSheafValues_map (D := D) i.unop _ hη).symm }⟩
  exact ⟨g, hφ⟩

open DCAG.Divisors in
/-- As a module, the ideal of a divisor `D ≤ 0` is the sheaf $\mathcal{O}_W(D)$, `divisorSheaf D`
([Lan26m, Definition 9.2 (1)]). -/
theorem nonempty_idealSheafOfModules_divisorIdeal_iso {D : AlgebraicCycle W ℤ} (h0 : D ≤ 0) :
    Nonempty (idealSheafOfModules (divisorIdeal D) ≅ divisorSheaf D) := by
  obtain ⟨g, hg⟩ := exists_idealSheafOfModules_hom_divisorSheaf h0
  have : IsIso g := SheafOfModules.isIso_of_bijective_app_of_iSup_eq_top
    (fun _ : Unit ↦ (⊤ : W.Opens)) (by simp) g fun _ V _ ↦ by
      refine ⟨fun y y' h ↦ idealSheafSection_injective _
        (Scheme.eq_of_forall_germ_genericPoints_eq fun η hη ↦ ?_), fun s ↦ ?_⟩
      · rw [← hg V y η hη, ← hg V y' η hη]
        exact congrArg (divisorSheafValues D V · η) h
      · obtain ⟨t, ht, -⟩ := existsUnique_germ_eq_of_mem_divisorSections h0
          (SheafOfModules.Submodule.mem_of_ιModules_app (divisorSubsheaf D) V s)
        obtain ⟨y, rfl⟩ := (exists_idealSheafSection_eq_iff_isDivisorSection h0 ht).2
          (isDivisorSection_divisorSheafValues s)
        exact ⟨y, divisorSheaf_section_ext fun η hη ↦ (hg V y η hη).trans (ht η hη)⟩
  exact ⟨asIso g⟩

end AlgebraicGeometry
