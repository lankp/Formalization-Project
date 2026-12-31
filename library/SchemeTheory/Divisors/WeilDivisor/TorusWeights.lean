/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.WeilDivisor.TorusSections
import SchemeTheory.Divisors.GenericFunctions.Sections

/-!
# The weights of a linearized divisorial sheaf

A rational function `φ` on `X × T` with `σ^* D = pr^* D + div φ` satisfying the cocycle identity
makes the torus act on the sections of `O(n D)`; every section is a sum of semi-invariant ones.

## Main results

* `AlgebraicGeometry.exists_sum_eq_of_linearization`.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2.

## Tags

linearization, weight, semi-invariant, rational representation
-/

public section

open CategoryTheory CategoryTheory.Limits Order

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- A morphism of products with tori pulls a character back to the character given by the
homomorphism of the character lattices. -/
theorem genericPullback_torusCharacter {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [IsIntegral (pullback f (torusMap k M))]
    (q : pullback f (torusMap k N) ⟶ pullback f (torusMap k M))
    (hq : IsMaximallyDominating q) (g : M →+ N)
    (h : q ≫ pullback.snd f (torusMap k M) = pullback.snd f (torusMap k N) ≫ torusHom k g)
    (m : M) : q.genericPullback hq (torusCharacter f m) = torusCharacter f (g m) := by
  funext ξ
  let η : genericPoints ↥(pullback f (torusMap k M)) :=
    ⟨genericPoint _, Scheme.genericPoint_mem_genericPoints _⟩
  have h1 := germ_app_eq_genericPullback q hq (torusCharacter f m) ⊤ (torusMonomial k M f m) η
    trivial rfl ξ ξ.1 trivial (specializes_refl _)
  rw [TopCat.Presheaf.stalkSpecializes_refl] at h1
  refine h1.symm.trans ?_
  have h2 : (torusHom k g).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.single m 1)) =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.single (g m) 1) := by
    refine (congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k g))) (AddMonoidAlgebra.single m 1))).symm.trans ?_
    exact congrArg (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
      AddMonoidAlgebra.mapDomain_single
  have h3 : q.appTop (torusMonomial k M f m) = torusMonomial k N f (g m) := by
    refine Eq.trans ?_ (congrArg (pullback.snd f (torusMap k N)).appTop h2)
    exact congr($(congrArg (fun r : pullback f (torusMap k N) ⟶
      Spec (.of (AddMonoidAlgebra k M)) ↦ r.appTop) h)
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.single m 1)))
  exact congrArg ((pullback f (torusMap k N)).presheaf.germ ⊤ ξ.1 trivial) h3

theorem torusCharacter_add {M : Type u} [AddCommGroup M] (x y : M) :
    torusCharacter f (k := k) (x + y) = torusCharacter f x * torusCharacter f y := by
  funext ξ
  change (pullback f (torusMap k M)).presheaf.germ ⊤ ξ.1 trivial (torusMonomial k M f (x + y)) =
    (pullback f (torusMap k M)).presheaf.germ ⊤ ξ.1 trivial (torusMonomial k M f x) *
      (pullback f (torusMap k M)).presheaf.germ ⊤ ξ.1 trivial (torusMonomial k M f y)
  have h : (AddMonoidAlgebra.single (x + y) 1 : AddMonoidAlgebra k M) =
      AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single y 1 := by
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rw [← map_mul, torusMonomial, torusMonomial, torusMonomial, h, map_mul, map_mul]

variable {M : Type u} [AddCommGroup M] [LocallyOfFiniteType f] [IsIntegral X] [IsNormal X]
  [IsLocallyNoetherian X]

omit [LocallyOfFiniteType f] [IsIntegral X] in
/-- The order along the preimages of the pullback of a rational function. -/
private theorem orderAt_genericPullback_fst_add_nonneg
    [IsNormal (pullback f (torusMap k M))] [IsLocallyNoetherian (pullback f (torusMap k M))]
    {E : AlgebraicCycle X ℤ} (hreg : (pullback.fst f (torusMap k M)).IsRegular)
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M))) (a : X.GenericFunctionsˣ)
    (ha : IsDivisorSection E ⊤ (a : X.GenericFunctions))
    (w : ↥(pullback f (torusMap k M))) (hw : coheight w = 1) :
    0 ≤ (pullback f (torusMap k M)).orderAt
        ((pullback.fst f (torusMap k M)).genericPullback hp a) w +
      (E.regularPullback hreg) w := by
  have := hreg.flat
  rw [AlgebraicCycle.regularPullback_apply]
  split_ifs with hc
  · rw [hreg.orderAt_genericPullback hp a hc.1 hc.2]
    exact ha _ trivial hc.2 (Scheme.isUnit_iff_forall_ne_zero.1 a.isUnit _)
  · have h0 : coheight (pullback.fst f (torusMap k M) w) = 0 := Order.lt_one_iff.1
      (lt_of_le_of_ne (hw ▸ coheight_apply_le_of_flat (p := pullback.fst f (torusMap k M)) w)
        fun e' ↦ hc ⟨hw, e'⟩)
    rw [Scheme.orderAt_genericPullback_eq_zero_of_coheight_eq_zero hp
      (fun ζ ↦ Scheme.isUnit_iff_forall_ne_zero.1 a.isUnit ζ) h0, add_zero]

omit [LocallyOfFiniteType f] [IsIntegral X] in
/-- `φ^n σ^* a` is a section of `pr^* (n D)` for a section `a` of `n D`. -/
theorem isDivisorSection_pow_mul_genericPullback [IsNormal (pullback f (torusMap k M))]
    [IsLocallyNoetherian (pullback f (torusMap k M))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    {D : AlgebraicCycle X ℤ} (hreg : (pullback.fst f (torusMap k M)).IsRegular)
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (hσ : IsMaximallyDominating (Φ.hom ≫ pullback.fst f (torusMap k M)))
    (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hφ : ∀ y, (D.regularPullback hreg) (Φ.hom y) = (D.regularPullback hreg) y +
      (pullback f (torusMap k M)).orderAt
        (φ : (pullback f (torusMap k M)).GenericFunctions) y)
    (n : ℕ) (a : X.GenericFunctionsˣ)
    (ha : IsDivisorSection (n • D) ⊤ (a : X.GenericFunctions)) :
    IsDivisorSection ((n • D).regularPullback hreg) ⊤
      ((φ : (pullback f (torusMap k M)).GenericFunctions) ^ n *
        (Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ a) := by
  intro w _ hw _
  have hco : coheight (Φ.hom w) = 1 := (coheight_iso_apply Φ w).trans hw
  have hsmul (z : ↥(pullback f (torusMap k M))) :
      ((n • D).regularPullback hreg) z = n * (D.regularPullback hreg) z := by
    rw [AlgebraicCycle.regularPullback_apply, AlgebraicCycle.regularPullback_apply]
    split_ifs <;> simp
  have hcomp : (Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ a =
      Φ.hom.genericPullback (isMaximallyDominating_of_flat _)
        ((pullback.fst f (torusMap k M)).genericPullback hp a) :=
    (genericPullback_genericPullback _ _ _ _ _ _ rfl _).symm
  have hiso : (pullback f (torusMap k M)).orderAt
        ((Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ a) w =
      (pullback f (torusMap k M)).orderAt
        ((pullback.fst f (torusMap k M)).genericPullback hp a) (Φ.hom w) := by
    have : IsIso (Φ.hom.stalkMap w) := inferInstance
    rw [hcomp, Scheme.orderAt_genericPullback (h := Φ.hom) _ _ w]
  have h1 := orderAt_genericPullback_fst_add_nonneg f hreg hp a ha (Φ.hom w) hco
  rw [hsmul, hφ] at h1
  have h2 := Scheme.orderAt_units_mul (φ ^ n)
    (Units.map ((Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ).toMonoidHom a) w
  have h3 := Scheme.orderAt_units_zpow φ n w
  rw [zpow_natCast] at h3
  change (pullback f (torusMap k M)).orderAt
    ((φ : (pullback f (torusMap k M)).GenericFunctions) ^ n *
      (Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ a) w = _ at h2
  rw [h2, h3, hsmul]
  change 0 ≤ (n : ℤ) * _ + (pullback f (torusMap k M)).orderAt
    ((Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ a) w + _
  rw [hiso]
  linarith [mul_add (n : ℤ) ((D.regularPullback hreg) w)
    ((pullback f (torusMap k M)).orderAt
      (φ : (pullback f (torusMap k M)).GenericFunctions) w)]

omit [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X] in
/-- Pullback of rational functions along a dominant morphism of integral schemes is injective. -/
private theorem genericPullback_injective {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ X)
    (hq : IsMaximallyDominating q) : Function.Injective (q.genericPullback hq) := by
  intro v w h
  funext ζ
  let ξ : genericPoints Y := ⟨genericPoint _, Scheme.genericPoint_mem_genericPoints _⟩
  obtain rfl : ζ = ⟨q ξ.1, hq.mapsTo ξ.2⟩ := Subtype.ext (by
    have h1 := ζ.2
    have h2 := hq.mapsTo ξ.2
    simp only [genericPoints_eq_singleton, Set.mem_singleton_iff] at h1 h2
    exact h1.trans h2.symm)
  have hfield : IsField (X.presheaf.stalk (q ξ.1)) := by
    have h2 := hq.mapsTo ξ.2
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at h2
    rw [h2]
    exact Field.toIsField X.functionField
  have hinj : Function.Injective (q.stalkMap ξ.1).hom := by
    refine (injective_iff_map_eq_zero _).2 fun z hz ↦ by_contra fun h0 ↦ ?_
    obtain ⟨w, hw⟩ := hfield.mul_inv_cancel h0
    have h1 := congrArg (q.stalkMap ξ.1).hom hw
    rw [map_mul, hz, zero_mul, map_one] at h1
    exact zero_ne_one h1
  exact hinj (congrFun h ξ)

omit [LocallyOfFiniteType f] [IsIntegral X] in
/-- A multiple of a locally principal divisor is locally principal. -/
private theorem exists_local_equation_nsmul {D : AlgebraicCycle X ℤ}
    (hD : ∀ x : X, ∃ (V : X.Opens) (h : X.GenericFunctionsˣ), x ∈ V ∧
      ∀ y ∈ V, D y = X.orderAt (h : X.GenericFunctions) y) (n : ℕ) (x : X) :
    ∃ (V : X.Opens) (h : X.GenericFunctionsˣ), x ∈ V ∧
      ∀ y ∈ V, (n • D) y = X.orderAt (h : X.GenericFunctions) y := by
  obtain ⟨V, h, hx, hh⟩ := hD x
  refine ⟨V, h ^ n, hx, fun y hy ↦ ?_⟩
  have h1 := Scheme.orderAt_units_zpow h n y
  rw [zpow_natCast] at h1
  rw [h1, ← hh y hy]
  simp

omit [LocallyOfFiniteType f] in
/-- The weight decomposition of `φ^n σ^* b` for a section `b` of `n D`, possibly zero. -/
private theorem exists_sum_genericPullback_pow_mul [IsIntegral (pullback f (torusMap k M))]
    [IsNormal (pullback f (torusMap k M))] [IsLocallyNoetherian (pullback f (torusMap k M))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    {D : AlgebraicCycle X ℤ}
    (hD : ∀ x : X, ∃ (V : X.Opens) (h : X.GenericFunctionsˣ), x ∈ V ∧
      ∀ y ∈ V, D y = X.orderAt (h : X.GenericFunctions) y)
    (hreg : (pullback.fst f (torusMap k M)).IsRegular)
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (hσ : IsMaximallyDominating (Φ.hom ≫ pullback.fst f (torusMap k M)))
    (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hφ : ∀ y, (D.regularPullback hreg) (Φ.hom y) = (D.regularPullback hreg) y +
      (pullback f (torusMap k M)).orderAt
        (φ : (pullback f (torusMap k M)).GenericFunctions) y)
    (n : ℕ) (b : X.GenericFunctions) (hb : IsDivisorSection (n • D) ⊤ b) :
    ∃ d : M →₀ X.GenericFunctions,
      ((φ : (pullback f (torusMap k M)).GenericFunctions) ^ n *
          (Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ b =
        d.sum fun m c ↦ (pullback.fst f (torusMap k M)).genericPullback hp c *
          torusCharacter f m) ∧
      (∀ j, IsDivisorSection (n • D) ⊤ (d j)) ∧ (b = 0 → d = 0) := by
  by_cases h0 : b = 0
  · exact ⟨0, by simp [h0], fun j x _ _ h ↦ absurd rfl h, fun _ ↦ rfl⟩
  have hne : ∀ ζ, b ζ ≠ 0 := fun ζ h ↦ h0 (by
    funext ζ'
    obtain rfl : ζ' = ζ := Subtype.ext (by
      have h1 := ζ'.2
      have h2 := ζ.2
      simp only [genericPoints_eq_singleton, Set.mem_singleton_iff] at h1 h2
      exact h1.trans h2.symm)
    exact h)
  obtain ⟨u, hu⟩ := Scheme.isUnit_iff_forall_ne_zero.2 hne
  have h := isDivisorSection_pow_mul_genericPullback f Φ hreg hp hσ φ hφ n u (hu ▸ hb)
  obtain ⟨d, hd, hdsec⟩ := exists_sum_genericPullback_mul_torusCharacter_eq f
    (exists_local_equation_nsmul hD n) hreg hp
    (φ ^ n * Units.map ((Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ).toMonoidHom u)
    h
  rw [← hu]
  exact ⟨d, hd, hdsec, fun h ↦ absurd (hu.symm.trans h) (hu ▸ h0)⟩

/-- The combination `∑ r^* b_m χ^m` of characters, as a homomorphism of the coefficients. -/
private noncomputable def characterSum {N : Type u} [AddCommGroup N]
    (hr : IsMaximallyDominating (pullback.fst f (torusMap k N))) :
    (N →₀ X.GenericFunctions) →+ (pullback f (torusMap k N)).GenericFunctions :=
  Finsupp.liftAddHom fun x ↦ (AddMonoidHom.mulRight (torusCharacter f x)).comp
    ((pullback.fst f (torusMap k N)).genericPullback hr).toAddMonoidHom

omit [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X] [IsIntegral X] in
private theorem characterSum_single {N : Type u} [AddCommGroup N]
    (hr : IsMaximallyDominating (pullback.fst f (torusMap k N))) (x : N)
    (b : X.GenericFunctions) :
    characterSum f hr (Finsupp.single x b) =
      (pullback.fst f (torusMap k N)).genericPullback hr b * torusCharacter f x :=
  Finsupp.liftAddHom_apply_single _ _ _

omit [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X] [IsIntegral X] in
/-- The multiplication of the torus, as a morphism `X × T × T → X × T`, is dominant. -/
private theorem isMaximallyDominating_torusProductMap_diagonal
    [IsIntegral (pullback f (torusMap k M))] [IsIntegral (pullback f (torusMap k (M × M)))] :
    IsMaximallyDominating
      (torusProductMap f ((AddMonoidHom.id M).prod (AddMonoidHom.id M))) := by
  refine isMaximallyDominating_of_comp_eq_id (torusProductMap f (AddMonoidHom.fst M M)) _ ?_
  rw [torusProductMap_comp,
    show (AddMonoidHom.fst M M).comp ((AddMonoidHom.id M).prod (AddMonoidHom.id M)) =
      AddMonoidHom.id M from rfl, torusProductMap_id]

omit [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X] [IsIntegral X] in
/-- The projection forgetting the first torus factor of `X × T × T` is dominant. -/
private theorem isMaximallyDominating_torusProductMap_inr
    [IsIntegral (pullback f (torusMap k M))] [IsIntegral (pullback f (torusMap k (M × M)))] :
    IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M)) := by
  refine isMaximallyDominating_of_comp_eq_id (torusProductMap f (AddMonoidHom.snd M M)) _ ?_
  rw [torusProductMap_comp,
    show (AddMonoidHom.snd M M).comp (AddMonoidHom.inr M M) = AddMonoidHom.id M from rfl,
    torusProductMap_id]

omit [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X] [IsIntegral X] in
/-- The shear morphism `X × T × T → X × T` is dominant. -/
private theorem isMaximallyDominating_torusShearMap
    [IsIntegral (pullback f (torusMap k M))] [IsIntegral (pullback f (torusMap k (M × M)))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦf : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
    (hΦe : torusUnitSection f ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X) :
    IsMaximallyDominating (torusShearMap f Φ hΦf) := by
  set u₁ := torusProductMap f (AddMonoidHom.fst M M) with hu₁def
  have h1π₁ : u₁ ≫ torusProductMap f (AddMonoidHom.inl M M) = 𝟙 _ := by
    rw [hu₁def, torusProductMap_comp,
      show (AddMonoidHom.fst M M).comp (AddMonoidHom.inl M M) = AddMonoidHom.id M from rfl,
      torusProductMap_id]
  have h1π : u₁ ≫ torusProductMap f (AddMonoidHom.inr M M) =
      pullback.fst f (torusMap k M) ≫ torusUnitSection f := by
    rw [hu₁def, torusProductMap_comp,
      show (AddMonoidHom.fst M M).comp (AddMonoidHom.inr M M) = 0 from rfl,
      torusProductMap_zero]
  refine isMaximallyDominating_of_comp_eq_id u₁ _ (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, torusShearMap_fst f Φ hΦf, ← Category.assoc, h1π, Category.assoc,
      hΦe, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, torusShearMap_snd f Φ hΦf, ← Category.assoc, h1π₁]

omit [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X] [IsIntegral X] in
/-- The expansion of `(mult)^* (φ^n σ^* a)` given by pulling back that of `φ^n σ^* a`. -/
private theorem genericPullback_diagonal_eq_sum [IsIntegral (pullback f (torusMap k M))]
    (hμ : IsMaximallyDominating
      (torusProductMap f ((AddMonoidHom.id M).prod (AddMonoidHom.id M))))
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (hr : IsMaximallyDominating (pullback.fst f (torusMap k (M × M))))
    (c : M →₀ X.GenericFunctions) (v : (pullback f (torusMap k M)).GenericFunctions)
    (hv : v = c.sum fun m b ↦ (pullback.fst f (torusMap k M)).genericPullback hp b *
      torusCharacter f m) :
    (torusProductMap f ((AddMonoidHom.id M).prod (AddMonoidHom.id M))).genericPullback hμ v =
      ∑ j ∈ c.support, characterSum f hr (Finsupp.single (j, j) (c j)) := by
  rw [hv, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, genericPullback_genericPullback _ (pullback.fst f (torusMap k M)) hμ hp _ hr
      (torusProductMap_fst f _),
    genericPullback_torusCharacter f _ hμ _ (torusProductMap_snd f _) j, characterSum_single]
  rfl

omit [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X] in
/-- A morphism `X × T × T → X × T` given by a homomorphism `g` with a retraction of lattices,
followed by the action, is dominant. -/
private theorem isMaximallyDominating_comp_of_section
    [IsIntegral (pullback f (torusMap k (M × M)))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦe : torusUnitSection f ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X)
    (g : M →+ M × M) (r : M × M →+ M) (h : r.comp g = AddMonoidHom.id M) :
    IsMaximallyDominating (torusProductMap f g ≫ Φ.hom ≫ pullback.fst f (torusMap k M)) := by
  refine isMaximallyDominating_of_comp_eq_id (torusUnitSection f ≫ torusProductMap f r) _ ?_
  rw [Category.assoc, ← Category.assoc (torusProductMap f r), torusProductMap_comp, h,
    torusProductMap_id, Category.id_comp]
  exact hΦe

omit [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X] [IsIntegral X] in
/-- Pulling a weight decomposition back to the second torus factor and multiplying by the
character `χ^j` of the first one places it in the row `j`. -/
private theorem genericPullback_inr_sum_mul_torusCharacter [IsIntegral (pullback f (torusMap k M))]
    (hπ : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M)))
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (hr : IsMaximallyDominating (pullback.fst f (torusMap k (M × M))))
    (j : M) (d : M →₀ X.GenericFunctions) :
    (torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ
        (d.sum fun i b ↦ (pullback.fst f (torusMap k M)).genericPullback hp b *
          torusCharacter f i) * torusCharacter f (j, (0 : M)) =
      characterSum f hr (d.mapDomain (Prod.mk j)) := by
  rw [Finsupp.sum, map_sum, Finset.sum_mul, Finsupp.mapDomain, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, genericPullback_genericPullback _ (pullback.fst f (torusMap k M)) hπ hp _ hr
      (torusProductMap_fst f _),
    genericPullback_torusCharacter f _ hπ _ (torusProductMap_snd f _) i, characterSum_single,
    mul_assoc, ← torusCharacter_add]
  change _ * torusCharacter f ((0 : M) + j, i + (0 : M)) = _
  rw [zero_add, add_zero]

omit [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X] in
/-- The expansion of `(mult)^* (φ^n σ^* a)` given by the cocycle identity and the expansions of
the `φ^n σ^* c_j`. -/
private theorem genericPullback_diagonal_eq_sum_of_cocycle
    [IsIntegral (pullback f (torusMap k M))] [IsIntegral (pullback f (torusMap k (M × M)))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦf : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
    (hΦe : torusUnitSection f ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X)
    (hass : torusProductMap f ((AddMonoidHom.id M).prod (AddMonoidHom.id M)) ≫
        Φ.hom ≫ pullback.fst f (torusMap k M) =
      torusShearMap f Φ hΦf ≫ Φ.hom ≫ pullback.fst f (torusMap k M))
    (hμ : IsMaximallyDominating
      (torusProductMap f ((AddMonoidHom.id M).prod (AddMonoidHom.id M))))
    (hα : IsMaximallyDominating (torusShearMap f Φ hΦf))
    (hπ : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M)))
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (hσ : IsMaximallyDominating (Φ.hom ≫ pullback.fst f (torusMap k M)))
    (hr : IsMaximallyDominating (pullback.fst f (torusMap k (M × M))))
    (φ : (pullback f (torusMap k M)).GenericFunctions)
    (hcoc : (torusProductMap f ((AddMonoidHom.id M).prod
        (AddMonoidHom.id M))).genericPullback hμ φ =
      (torusShearMap f Φ hΦf).genericPullback hα φ *
        (torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ φ)
    (n : ℕ) (a : X.GenericFunctions) (c : M →₀ X.GenericFunctions)
    (hc : φ ^ n * (Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ a =
      c.sum fun m b ↦ (pullback.fst f (torusMap k M)).genericPullback hp b * torusCharacter f m)
    (d : M → M →₀ X.GenericFunctions)
    (hd : ∀ m, φ ^ n * (Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ (c m) =
      (d m).sum fun j b ↦ (pullback.fst f (torusMap k M)).genericPullback hp b *
        torusCharacter f j) :
    (torusProductMap f ((AddMonoidHom.id M).prod (AddMonoidHom.id M))).genericPullback hμ
        (φ ^ n * (Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ a) =
      ∑ j ∈ c.support, characterSum f hr ((d j).mapDomain (Prod.mk j)) := by
  set p := pullback.fst f (torusMap k M) with hpdef
  set σ := Φ.hom ≫ p with hσdef
  set μ := torusProductMap f ((AddMonoidHom.id M).prod (AddMonoidHom.id M)) with hμdef
  set α := torusShearMap f Φ hΦf with hαdef
  set π := torusProductMap f (AddMonoidHom.inr M M) with hπdef
  have hμσmax : IsMaximallyDominating (μ ≫ σ) :=
    isMaximallyDominating_comp_of_section f Φ hΦe _ (AddMonoidHom.fst M M) rfl
  have hπσmax : IsMaximallyDominating (π ≫ σ) :=
    isMaximallyDominating_comp_of_section f Φ hΦe _ (AddMonoidHom.snd M M) rfl
  have αp (b : X.GenericFunctions) : α.genericPullback hα (p.genericPullback hp b) =
      π.genericPullback hπ (σ.genericPullback hσ b) :=
    (genericPullback_genericPullback α p _ _ (π ≫ σ) hπσmax (torusShearMap_fst f Φ hΦf) b).trans
      (genericPullback_genericPullback π σ _ _ (π ≫ σ) hπσmax rfl b).symm
  have μσ (b : X.GenericFunctions) : μ.genericPullback hμ (σ.genericPullback hσ b) =
      α.genericPullback hα (σ.genericPullback hσ b) :=
    (genericPullback_genericPullback μ σ _ _ (μ ≫ σ) hμσmax rfl b).trans
      (genericPullback_genericPullback α σ _ _ (μ ≫ σ) hμσmax hass.symm b).symm
  have χα (j : M) : α.genericPullback hα (torusCharacter f j) = torusCharacter f (j, 0) :=
    genericPullback_torusCharacter f α hα (AddMonoidHom.inl M M)
      ((torusShearMap_snd f Φ hΦf).trans (torusProductMap_snd f _)) j
  have e1 : μ.genericPullback hμ (φ ^ n * σ.genericPullback hσ a) =
      π.genericPullback hπ φ ^ n * α.genericPullback hα (φ ^ n * σ.genericPullback hσ a) := by
    rw [map_mul, map_mul, map_pow, map_pow, μσ, hcoc, mul_pow]
    ring
  rw [e1, hc, Finsupp.sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have e2 : π.genericPullback hπ φ ^ n * α.genericPullback hα
        (p.genericPullback hp (c j) * torusCharacter f j) =
      π.genericPullback hπ (φ ^ n * σ.genericPullback hσ (c j)) *
        torusCharacter f (j, (0 : M)) := by
    rw [map_mul, map_mul, map_pow, αp, χα, mul_assoc]
  rw [e2, hd j]
  exact genericPullback_inr_sum_mul_torusCharacter f hπ hp hr j (d j)

/-- If `∑_j (c_j at (j, j) - (d_j placed in the row j))` vanishes, then `d_m` is `c_m` at `m`. -/
private theorem eq_single_of_sum_single_sub_mapDomain_eq_zero {M V : Type*} [AddCommGroup V]
    (c : M →₀ V) (d : M → M →₀ V) (hd0 : ∀ m, c m = 0 → d m = 0)
    (hG : (∑ j ∈ c.support, (Finsupp.single (j, j) (c j) - (d j).mapDomain (Prod.mk j))) = 0)
    (m : M) : d m = Finsupp.single m (c m) := by
  classical
  by_cases hm : c m = 0
  · rw [hd0 m hm, hm, Finsupp.single_zero]
  refine Finsupp.ext fun j ↦ ?_
  have h3 := DFunLike.congr_fun hG (m, j)
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m, Finsupp.sub_apply,
    Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective m), Finsupp.zero_apply,
    sub_eq_zero] at h3
  · rw [← h3]
    by_cases hj : j = m
    · subst hj
      rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (by simpa using hj), Finsupp.single_eq_of_ne hj]
  · intro i _ hi
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne (by simp [Ne.symm hi]),
      Finsupp.mapDomain_of_notMem_range, sub_zero]
    rintro ⟨y, hy⟩
    exact hi (congrArg Prod.fst hy)
  · exact fun h ↦ absurd hm (by simpa using h)

omit [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X] in
/-- **The cocycle identity separates the weights**: the weight decomposition of the component
`c_m` of `φ^n σ^* a` has the single term `c_m χ^m`. -/
private theorem weight_eq_single_of_cocycle [IsIntegral (pullback f (torusMap k M))]
    [IsIntegral (pullback f (torusMap k (M × M)))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦf : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
    (hΦe : torusUnitSection f ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X)
    (hass : torusProductMap f ((AddMonoidHom.id M).prod (AddMonoidHom.id M)) ≫
        Φ.hom ≫ pullback.fst f (torusMap k M) =
      torusShearMap f Φ hΦf ≫ Φ.hom ≫ pullback.fst f (torusMap k M))
    (φ : (pullback f (torusMap k M)).GenericFunctions)
    (hcoc : ∀ (hμ : IsMaximallyDominating
        (torusProductMap f ((AddMonoidHom.id M).prod (AddMonoidHom.id M))))
      (hα : IsMaximallyDominating (torusShearMap f Φ hΦf))
      (hπ : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M))),
      (torusProductMap f ((AddMonoidHom.id M).prod
          (AddMonoidHom.id M))).genericPullback hμ φ =
        (torusShearMap f Φ hΦf).genericPullback hα φ *
          (torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ φ)
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (hσ : IsMaximallyDominating (Φ.hom ≫ pullback.fst f (torusMap k M)))
    (n : ℕ) (a : X.GenericFunctions) (c : M →₀ X.GenericFunctions)
    (hc : φ ^ n * (Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ a =
      c.sum fun m b ↦ (pullback.fst f (torusMap k M)).genericPullback hp b * torusCharacter f m)
    (d : M → M →₀ X.GenericFunctions)
    (hd : ∀ m, φ ^ n * (Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ (c m) =
      (d m).sum fun j b ↦ (pullback.fst f (torusMap k M)).genericPullback hp b *
        torusCharacter f j)
    (hd0 : ∀ m, c m = 0 → d m = 0) (m : M) : d m = Finsupp.single m (c m) := by
  have hμ := isMaximallyDominating_torusProductMap_diagonal (M := M) f
  have hπ := isMaximallyDominating_torusProductMap_inr (M := M) f
  have hα := isMaximallyDominating_torusShearMap f Φ hΦf hΦe
  have hr : IsMaximallyDominating (pullback.fst f (torusMap k (M × M))) :=
    isMaximallyDominating_of_comp_eq_id (torusUnitSection f) _ (torusUnitSection_fst f)
  refine eq_single_of_sum_single_sub_mapDomain_eq_zero c d hd0 ?_ m
  refine eq_zero_of_sum_genericPullback_mul_torusCharacter f hr _ ?_
  change characterSum f hr _ = 0
  rw [map_sum]
  simp only [map_sub]
  rw [Finset.sum_sub_distrib,
    ← genericPullback_diagonal_eq_sum f hμ hp hr c _ hc,
    ← genericPullback_diagonal_eq_sum_of_cocycle f Φ hΦf hΦe hass hμ hα hπ hp hσ hr φ
      (hcoc hμ hα hπ) n a c hc d hd, sub_self]

omit [LocallyOfFiniteType f] in
/-- **The weights of a section**: a nonzero section `a` of `n D` is the sum of sections `c_m` of
`n D` with `φ^n σ^* c_m = pr^* c_m χ^m`. -/
theorem exists_sum_eq_of_linearization [IsIntegral (pullback f (torusMap k M))]
    [IsNormal (pullback f (torusMap k M))] [IsLocallyNoetherian (pullback f (torusMap k M))]
    [IsIntegral (pullback f (torusMap k (M × M)))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦf : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
    (hΦe : torusUnitSection f ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X)
    (hass : torusProductMap f ((AddMonoidHom.id M).prod (AddMonoidHom.id M)) ≫
        Φ.hom ≫ pullback.fst f (torusMap k M) =
      torusShearMap f Φ hΦf ≫ Φ.hom ≫ pullback.fst f (torusMap k M))
    {D : AlgebraicCycle X ℤ}
    (hD : ∀ x : X, ∃ (V : X.Opens) (h : X.GenericFunctionsˣ), x ∈ V ∧
      ∀ y ∈ V, D y = X.orderAt (h : X.GenericFunctions) y)
    (hreg : (pullback.fst f (torusMap k M)).IsRegular)
    (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hφ₁ : ∀ y, (D.regularPullback hreg) (Φ.hom y) = (D.regularPullback hreg) y +
      (pullback f (torusMap k M)).orderAt
        (φ : (pullback f (torusMap k M)).GenericFunctions) y)
    (hφ₃ : ∀ (hμ : IsMaximallyDominating
        (torusProductMap f ((AddMonoidHom.id M).prod (AddMonoidHom.id M))))
      (hα : IsMaximallyDominating (torusShearMap f Φ hΦf))
      (hπ : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M))),
      (torusProductMap f ((AddMonoidHom.id M).prod
          (AddMonoidHom.id M))).genericPullback hμ φ =
        (torusShearMap f Φ hΦf).genericPullback hα φ *
          (torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ φ)
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (hσ : IsMaximallyDominating (Φ.hom ≫ pullback.fst f (torusMap k M)))
    (n : ℕ) (a : X.GenericFunctionsˣ)
    (ha : IsDivisorSection (n • D) ⊤ (a : X.GenericFunctions)) :
    ∃ c : M →₀ X.GenericFunctions, (c.sum fun _ b ↦ b) = a ∧
      (∀ m, IsDivisorSection (n • D) ⊤ (c m)) ∧
      ∀ m, (φ : (pullback f (torusMap k M)).GenericFunctions) ^ n *
          (Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσ (c m) =
        (pullback.fst f (torusMap k M)).genericPullback hp (c m) * torusCharacter f m := by
  classical
  set p := pullback.fst f (torusMap k M) with hpdef
  set σ := Φ.hom ≫ p with hσdef
  have hψ (b : X.GenericFunctions) (hb : IsDivisorSection (n • D) ⊤ b) :=
    exists_sum_genericPullback_pow_mul f Φ hD hreg hp hσ φ hφ₁ n b hb
  obtain ⟨c, hc, hcsec, -⟩ := hψ a ha
  -- each component has its own decomposition
  choose d hd hdsec hd0 using fun m ↦ hψ (c m) (hcsec m)
  have key (m : M) : d m = Finsupp.single m (c m) :=
    weight_eq_single_of_cocycle f Φ hΦf hΦe hass _ hφ₃ hp hσ n a c hc d hd hd0 m
  have hsemi (m : M) : (φ : (pullback f (torusMap k M)).GenericFunctions) ^ n *
      σ.genericPullback hσ (c m) = p.genericPullback hp (c m) * torusCharacter f m := by
    rw [hd m, key m, Finsupp.sum_single_index]
    rw [map_zero, zero_mul]
  refine ⟨c, ?_, hcsec, hsemi⟩
  -- the sum of the components
  have h : (φ : (pullback f (torusMap k M)).GenericFunctions) ^ n *
        σ.genericPullback hσ (c.sum fun _ b ↦ b) =
      (φ : (pullback f (torusMap k M)).GenericFunctions) ^ n * σ.genericPullback hσ a := by
    rw [hc]
    simp only [Finsupp.sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ hsemi m
  exact genericPullback_injective σ hσ ((φ.isUnit.pow n).mul_left_cancel h)

end AlgebraicGeometry
