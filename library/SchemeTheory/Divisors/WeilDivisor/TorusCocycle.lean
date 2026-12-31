/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.WeilDivisor.TorusLinearization
import SchemeTheory.Divisors.GenericFunctions.Sections

/-!
# The cocycle identity of the linearization

The normalized rational function `φ` on `X × T` with `σ^* D = pr^* D + div φ` satisfies
`φ (x, s t) = φ (t x, s) φ (x, t)`.

## Main definitions

* `AlgebraicGeometry.torusProductMap`: the morphism `X × T_N ⟶ X × T_M` of a homomorphism
  `M →+ N` of the character lattices.

## Main results

* `AlgebraicGeometry.linearization_cocycle`: the cocycle identity.
* `AlgebraicGeometry.torusProductMap_comp`, `AlgebraicGeometry.torusProductMap_id`,
  `AlgebraicGeometry.torusProductMap_zero`: the functoriality of `X × T` in the character lattice.
* `AlgebraicGeometry.germ_app_eq_genericPullback` and
  `AlgebraicGeometry.genericPullback_genericPullback`: pullbacks of rational functions.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2, Lemma 1.

## Tags

linearization, cocycle, torus action, Sumihiro
-/

public section

open CategoryTheory CategoryTheory.Limits Order

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

variable (k) in
/-- The morphism of tori given by a homomorphism of their character lattices. -/
noncomputable abbrev torusHom (g : M →+ N) :
    Spec (.of (AddMonoidAlgebra k N)) ⟶ Spec (.of (AddMonoidAlgebra k M)) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k g))

theorem torusHom_torusMap (g : M →+ N) : torusHom k g ≫ torusMap k M = torusMap k N := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun c ↦ by
    simp [AddMonoidAlgebra.coe_algebraMap]

/-- The morphism `X × T_N ⟶ X × T_M` of a homomorphism of the character lattices. -/
noncomputable def torusProductMap (g : M →+ N) :
    pullback f (torusMap k N) ⟶ pullback f (torusMap k M) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ torusHom k g)
    (by rw [Category.assoc, torusHom_torusMap, pullback.condition])

@[reassoc (attr := simp)]
theorem torusProductMap_fst (g : M →+ N) :
    torusProductMap f g ≫ pullback.fst f (torusMap k M) = pullback.fst f (torusMap k N) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem torusProductMap_snd (g : M →+ N) :
    torusProductMap f g ≫ pullback.snd f (torusMap k M) =
      pullback.snd f (torusMap k N) ≫ torusHom k g :=
  pullback.lift_snd _ _ _

theorem torusProductMap_comp (g : M →+ N) (h : N →+ P) :
    torusProductMap f h ≫ torusProductMap f g = torusProductMap f (h.comp g) := by
  refine pullback.hom_ext (by simp) ?_
  rw [Category.assoc, torusProductMap_snd, torusProductMap_snd_assoc, torusProductMap_snd]
  congr 1
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact (AddMonoidAlgebra.mapDomainRingHom_comp h g).symm

theorem torusProductMap_id : torusProductMap f (AddMonoidHom.id M) = 𝟙 _ := by
  refine pullback.hom_ext (by simp) ?_
  rw [torusProductMap_snd, Category.id_comp]
  have : torusHom k (AddMonoidHom.id M) = 𝟙 _ := by
    have h : AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.id M) = RingHom.id _ :=
      AddMonoidAlgebra.mapDomainRingHom_id
    change Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (AddMonoidHom.id M))) = 𝟙 _
    rw [h, CommRingCat.ofHom_id, Spec.map_id]
  rw [this, Category.comp_id]

/-- The pullback of the character `χ^m` is the character `χ^{g m}`. -/
theorem torusProductMap_appTop_character (g : M →+ N) (m : M) :
    (torusProductMap f g).appTop ((pullback.snd f (torusMap k M)).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.single m 1))) =
      (pullback.snd f (torusMap k N)).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
          (AddMonoidAlgebra.single (g m) 1)) := by
  have h1 : (torusHom k g).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.single m 1)) =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.single (g m) 1) := by
    refine (congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k g))) (AddMonoidAlgebra.single m 1))).symm.trans ?_
    exact congrArg (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
      AddMonoidAlgebra.mapDomain_single
  rw [← h1]
  exact congr($(congrArg (fun q : pullback f (torusMap k N) ⟶
        Spec (.of (AddMonoidAlgebra k M)) ↦ q.appTop) (torusProductMap_snd f g))
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.single m 1)))

/-- The unit section `x ↦ (x, 1)` of `X × T`. -/
noncomputable def torusUnitSection : X ⟶ pullback f (torusMap k M) :=
  pullback.lift (𝟙 X) (f ≫ Spec.map (CommRingCat.ofHom
    (AddMonoidAlgebra.lift k k M (1 : Multiplicative M →* k)).toRingHom)) (by
    rw [Category.id_comp, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    conv_lhs => rw [← Category.comp_id f]
    congr 1
    rw [← Spec.map_id]
    congr 1
    ext c
    simp)

@[reassoc (attr := simp)]
theorem torusUnitSection_fst :
    torusUnitSection f (M := M) ≫ pullback.fst f (torusMap k M) = 𝟙 X :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem torusUnitSection_snd :
    torusUnitSection f (M := M) ≫ pullback.snd f (torusMap k M) =
      f ≫ Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.lift k k M (1 : Multiplicative M →* k)).toRingHom) :=
  pullback.lift_snd _ _ _

theorem torusProductMap_zero :
    torusProductMap f (0 : M →+ N) =
      pullback.fst f (torusMap k N) ≫ torusUnitSection f (M := M) := by
  refine pullback.hom_ext (by simp) ?_
  rw [torusProductMap_snd, Category.assoc, torusUnitSection, pullback.lift_snd,
    pullback.condition_assoc]
  congr 1
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  refine congrArg (fun g : AddMonoidAlgebra k M →+* AddMonoidAlgebra k N ↦
    Spec.map (CommRingCat.ofHom g)) ?_
  refine AddMonoidAlgebra.ringHom_ext (fun c ↦ ?_) fun m ↦ ?_
  · change AddMonoidAlgebra.mapDomain (0 : M →+ N) (AddMonoidAlgebra.single 0 c) =
      algebraMap k _ (AddMonoidAlgebra.lift k k M (1 : Multiplicative M →* k)
        (AddMonoidAlgebra.single 0 c))
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.lift_single, MonoidHom.one_apply,
      smul_eq_mul, mul_one, AddMonoidHom.zero_apply, AddMonoidAlgebra.coe_algebraMap]
    rfl
  · change AddMonoidAlgebra.mapDomain (0 : M →+ N) (AddMonoidAlgebra.single m 1) =
      algebraMap k _ (AddMonoidAlgebra.lift k k M (1 : Multiplicative M →* k)
        (AddMonoidAlgebra.single m 1))
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.lift_single, MonoidHom.one_apply,
      one_smul, AddMonoidHom.zero_apply, map_one, AddMonoidAlgebra.one_def]

/-- The characters are `1` on the unit section. -/
theorem torusUnitSection_appTop_character (m : M) :
    (torusUnitSection f).appTop ((pullback.snd f (torusMap k M)).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.single m 1))) =
      1 := by
  let aug := CommRingCat.ofHom
    (AddMonoidAlgebra.lift k k M (1 : Multiplicative M →* k)).toRingHom
  have h1 : (Spec.map aug).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.single m 1)) = 1 := by
    refine (congr($(Scheme.ΓSpecIso_inv_naturality aug)
      (AddMonoidAlgebra.single m 1))).symm.trans ?_
    have : aug (AddMonoidAlgebra.single m 1) = 1 := by
      change AddMonoidAlgebra.lift k k M (1 : Multiplicative M →* k)
        (AddMonoidAlgebra.single m 1) = 1
      rw [AddMonoidAlgebra.lift_single, MonoidHom.one_apply, one_smul]
    change (Scheme.ΓSpecIso _).inv (aug _) = 1
    rw [this, map_one]
  have h2 : torusUnitSection f ≫ pullback.snd f (torusMap k M) = f ≫ Spec.map aug :=
    pullback.lift_snd _ _ _
  refine (congr($(congrArg (fun q : X ⟶ Spec (.of (AddMonoidAlgebra k M)) ↦ q.appTop) h2)
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.single m 1)))).trans ?_
  change f.appTop ((Spec.map aug).appTop _) = 1
  rw [h1, map_one]

/-- A morphism with a section, from an integral scheme to an integral scheme, maps the generic
point to the generic point. -/
theorem isMaximallyDominating_of_comp_eq_id {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    (u : B ⟶ A) (q : A ⟶ B) (h : u ≫ q = 𝟙 B) : IsMaximallyDominating q := by
  refine ⟨fun a ha ↦ ?_⟩
  rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at ha ⊢
  have h1 : (q a : B) ⤳ genericPoint B := by
    have h2 : (a : A) ⤳ u (genericPoint B) := ha ▸ genericPoint_specializes _
    have h3 := h2.map q.continuous
    have h4 : q (u (genericPoint B)) = genericPoint B := by
      rw [← Scheme.Hom.comp_apply, h]
      rfl
    rwa [h4] at h3
  exact (h1.antisymm (genericPoint_specializes _)).eq

/-- The germ of a section along a morphism depends only on the morphism. -/
private theorem germ_app_congr {A B : Scheme.{u}} {q r : A ⟶ B} (h : q = r) (W : B.Opens)
    (g : Γ(B, W)) (x : A) (hq : x ∈ q ⁻¹ᵁ W) (hr : x ∈ r ⁻¹ᵁ W) :
    A.presheaf.germ (q ⁻¹ᵁ W) x hq (q.app W g) =
      A.presheaf.germ (r ⁻¹ᵁ W) x hr (r.app W g) := by
  subst h
  rfl

/-- Pulling a germ of a section back along two morphisms. -/
private theorem stalkMap_germ_app {A B C : Scheme.{u}} (u : A ⟶ B) (q : B ⟶ C) (W : C.Opens)
    (g : Γ(C, W)) (x : A) (hx : u x ∈ q ⁻¹ᵁ W) :
    u.stalkMap x (B.presheaf.germ (q ⁻¹ᵁ W) (u x) hx (q.app W g)) =
      A.presheaf.germ ((u ≫ q) ⁻¹ᵁ W) x hx ((u ≫ q).app W g) :=
  Scheme.Hom.germ_stalkMap_apply u (q ⁻¹ᵁ W) x hx _

/-- The germ at the generic point of the pullback of a rational function given by a section. -/
theorem germ_app_eq_genericPullback {A B : Scheme.{u}} [IsIntegral B]
    (q : A ⟶ B) (hq : IsMaximallyDominating q) (v : B.GenericFunctions) (W : B.Opens)
    (g : Γ(B, W)) (η : genericPoints B) (hηW : (η : B) ∈ W)
    (hg : B.presheaf.germ W η.1 hηW g = v η) (ξ : genericPoints A) (w : A)
    (hw : q w ∈ W) (hξw : (ξ : A) ⤳ w) :
    A.presheaf.stalkSpecializes hξw (A.presheaf.germ (q ⁻¹ᵁ W) w hw (q.app W g)) =
      q.genericPullback hq v ξ := by
  have h1 : (η : B) = genericPoint B := by
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using η.2
  have h2 : (η : B) ⤳ q w := h1 ▸ genericPoint_specializes _
  rw [show A.presheaf.germ (q ⁻¹ᵁ W) w hw (q.app W g) =
    q.stalkMap w (B.presheaf.germ W (q w) hw g) from
      (Scheme.Hom.germ_stalkMap_apply q W w hw g).symm]
  refine stalkSpecializes_stalkMap_eq_genericPullback_of_germ q hq v w _ ξ η h2 ?_ hξw
  exact (TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _).trans hg

/-- Pullbacks of rational functions compose. -/
theorem genericPullback_genericPullback {A B C : Scheme.{u}} (q : A ⟶ B) (g : B ⟶ C)
    (hq : IsMaximallyDominating q) (hg : IsMaximallyDominating g)
    (r : A ⟶ C) (hr : IsMaximallyDominating r) (h : q ≫ g = r) (v : C.GenericFunctions) :
    q.genericPullback hq (g.genericPullback hg v) = r.genericPullback hr v := by
  subst h
  funext ζ
  change _ = (q ≫ g).stalkMap ζ.1 _
  rw [Scheme.Hom.stalkMap_comp]
  rfl

/-- The morphism `α (x, s, t) = (t x, s)` of `X × T × T`. -/
noncomputable def torusShearMap (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦ : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f) :
    pullback f (torusMap k (M × M)) ⟶ pullback f (torusMap k M) :=
  pullback.lift
    (torusProductMap f (AddMonoidHom.inr M M) ≫ Φ.hom ≫ pullback.fst f (torusMap k M))
    (torusProductMap f (AddMonoidHom.inl M M) ≫ pullback.snd f (torusMap k M)) (by
      rw [Category.assoc, Category.assoc, hΦ, torusProductMap_fst_assoc, Category.assoc,
        torusProductMap_snd_assoc, torusHom_torusMap, pullback.condition])

/-- `φ` is a unit against a chart of `D` at `σ y` and a chart at `p y`. -/
private theorem exists_isUnit_stalk_chart {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X]
    [IsIntegral (pullback f (torusMap k M))] [IsNormal (pullback f (torusMap k M))]
    [IsLocallyNoetherian (pullback f (torusMap k M))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    {D : AlgebraicCycle X ℤ}
    (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hφ₁ : ∀ y, (D.regularPullback (isRegular_fst_torusMap f)) (Φ.hom y) =
      (D.regularPullback (isRegular_fst_torusMap f)) y +
        (pullback f (torusMap k M)).orderAt
          (φ : (pullback f (torusMap k M)).GenericFunctions) y)
    (hpmax : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (hσmax : IsMaximallyDominating (Φ.hom ≫ pullback.fst f (torusMap k M)))
    (h₁ h₂ : X.GenericFunctionsˣ) (V₁ V₂ : X.Opens)
    (hh₁ : ∀ x ∈ V₁, D x = X.orderAt (h₁ : X.GenericFunctions) x)
    (hh₂ : ∀ x ∈ V₂, D x = X.orderAt (h₂ : X.GenericFunctions) x)
    (y : ↥(pullback f (torusMap k M)))
    (hy₁ : (Φ.hom ≫ pullback.fst f (torusMap k M)) y ∈ V₁)
    (hy₂ : pullback.fst f (torusMap k M) y ∈ V₂)
    (η : genericPoints ↥(pullback f (torusMap k M)))
    (hηy : (η : ↥(pullback f (torusMap k M))) ⤳ y) :
    ∃ b : (pullback f (torusMap k M)).presheaf.stalk y, IsUnit b ∧
      (pullback f (torusMap k M)).presheaf.stalkSpecializes hηy b =
        ((φ * Units.map ((pullback.fst f (torusMap k M)).genericPullback hpmax).toMonoidHom h₂ *
          (Units.map ((Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback
            hσmax).toMonoidHom h₁)⁻¹ : (pullback f (torusMap k M)).GenericFunctionsˣ) :
              (pullback f (torusMap k M)).GenericFunctions) η := by
  classical
  set p := pullback.fst f (torusMap k M) with hp
  set σ := Φ.hom ≫ p with hσ
  refine exists_isUnit_stalk_of_forall_orderAt_eq_zero _ (σ ⁻¹ᵁ V₁ ⊓ p ⁻¹ᵁ V₂)
    ⟨hy₁, hy₂⟩ (fun w hw hw1 ↦ ?_) η hηy
  have hA := orderAt_genericPullback_comp_eq f Φ (isRegular_fst_torusMap f) hσmax h₁ V₁ hh₁ w
    hw.1 hw1
  have hB := orderAt_genericPullback_fst_torusMap hpmax h₂ w hw1 fun _ ↦ hh₂ _ hw.2
  have hinv := Scheme.orderAt_units_zpow
    (Units.map (σ.genericPullback hσmax).toMonoidHom h₁) (-1) w
  rw [zpow_neg_one, neg_one_mul] at hinv
  rw [Scheme.orderAt_units_mul, Scheme.orderAt_units_mul, hinv]
  change _ + (pullback f (torusMap k M)).orderAt (p.genericPullback hpmax h₂) w +
    -(pullback f (torusMap k M)).orderAt (σ.genericPullback hσmax h₁) w = 0
  rw [hB, hA, hφ₁ w]
  ring

@[reassoc]
theorem torusShearMap_fst (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦ : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f) :
    torusShearMap f Φ hΦ ≫ pullback.fst f (torusMap k M) =
      torusProductMap f (AddMonoidHom.inr M M) ≫ Φ.hom ≫ pullback.fst f (torusMap k M) :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem torusShearMap_snd (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦ : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f) :
    torusShearMap f Φ hΦ ≫ pullback.snd f (torusMap k M) =
      torusProductMap f (AddMonoidHom.inl M M) ≫ pullback.snd f (torusMap k M) :=
  pullback.lift_snd _ _ _

/-- The addition `M × M →+ M` is written as the pair of identities: `torusProductMap f Δ[M]`
is the multiplication `(x, s, t) ↦ (x, s t)` of `X × T × T`. -/
local notation "Δ[" M "]" => AddMonoidHom.prod (AddMonoidHom.id M) (AddMonoidHom.id M)

private theorem torusProductMap_comp_eq {g : M →+ N} {h : N →+ P} {l : M →+ P}
    (hl : h.comp g = l) : torusProductMap f h ≫ torusProductMap f g = torusProductMap f l := by
  rw [torusProductMap_comp, hl]

private theorem torusProductMap_comp_eq_id {g : M →+ N} {h : N →+ M}
    (hg : h.comp g = AddMonoidHom.id M) :
    torusProductMap f h ≫ torusProductMap f g = 𝟙 _ := by
  rw [torusProductMap_comp_eq f hg, torusProductMap_id]

private theorem torusProductMap_fst_comp_inr :
    torusProductMap f (AddMonoidHom.fst M M) ≫ torusProductMap f (AddMonoidHom.inr M M) =
      pullback.fst f (torusMap k M) ≫ torusUnitSection f := by
  rw [torusProductMap_comp_eq f (l := 0) rfl, torusProductMap_zero]

private theorem torusProductMap_snd_comp_inl :
    torusProductMap f (AddMonoidHom.snd M M) ≫ torusProductMap f (AddMonoidHom.inl M M) =
      pullback.fst f (torusMap k M) ≫ torusUnitSection f := by
  rw [torusProductMap_comp_eq f (l := 0) rfl, torusProductMap_zero]

/-- `α (x, s, 1) = (x, s)`. -/
private theorem torusProductMap_fst_comp_torusShearMap
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦ : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
    (hΦe : torusUnitSection f ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X) :
    torusProductMap f (AddMonoidHom.fst M M) ≫ torusShearMap f Φ hΦ = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, torusShearMap_fst, ← Category.assoc, torusProductMap_fst_comp_inr,
      Category.assoc, hΦe, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, torusShearMap_snd, ← Category.assoc,
      torusProductMap_comp_eq_id f (M := M) (g := AddMonoidHom.inl M M) rfl]

/-- `α (x, 1, t) = (t x, 1)`. -/
private theorem torusProductMap_snd_comp_torusShearMap
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦ : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f) :
    torusProductMap f (AddMonoidHom.snd M M) ≫ torusShearMap f Φ hΦ =
      (Φ.hom ≫ pullback.fst f (torusMap k M)) ≫ torusUnitSection f := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, torusShearMap_fst, ← Category.assoc,
      torusProductMap_comp_eq_id f (M := M) (g := AddMonoidHom.inr M M) rfl, Category.id_comp,
      Category.assoc, torusUnitSection_fst, Category.comp_id]
  · rw [Category.assoc, torusShearMap_snd, ← Category.assoc, torusProductMap_snd_comp_inl,
      Category.assoc, Category.assoc, torusUnitSection_snd, ← Category.assoc
      (pullback.fst f (torusMap k M)), ← Category.assoc (Φ.hom ≫ pullback.fst f (torusMap k M)),
      show (Φ.hom ≫ pullback.fst f (torusMap k M)) ≫ f = pullback.fst f (torusMap k M) ≫ f by
        rw [Category.assoc, hΦ]]

/-- If `q` has a section `u` and `q'` has a section `e`, then `q ≫ q'` is dominating. -/
private theorem isMaximallyDominating_comp_of_sections {A B C : Scheme.{u}} [IsIntegral A]
    [IsIntegral C] {q : A ⟶ B} {q' : B ⟶ C} (u : B ⟶ A) (e : C ⟶ B) (hu : u ≫ q = 𝟙 B)
    (he : e ≫ q' = 𝟙 C) : IsMaximallyDominating (q ≫ q') :=
  isMaximallyDominating_of_comp_eq_id (e ≫ u) _ (by
    rw [Category.assoc, ← Category.assoc u, hu, Category.id_comp, he])

/-- The function on `X × T × T` given by the character `χ^m`. -/
private noncomputable abbrev torusCharacterSection (m : M) :
    Γ(pullback f (torusMap k M), ⊤) :=
  (pullback.snd f (torusMap k M)).appTop
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.single m 1))

private theorem torusCharacterSection_eq_one (m : M × M)
    (h₁ : torusCharacterSection f m.1 = 1) (h₂ : torusCharacterSection f m.2 = 1) :
    torusCharacterSection f m = 1 := by
  have e1 : (torusProductMap f (AddMonoidHom.inl M M)).appTop (torusCharacterSection f m.1) =
      torusCharacterSection f ((m.1, 0) : M × M) :=
    torusProductMap_appTop_character f (AddMonoidHom.inl M M) m.1
  have e2 : (torusProductMap f (AddMonoidHom.inr M M)).appTop (torusCharacterSection f m.2) =
      torusCharacterSection f ((0, m.2) : M × M) :=
    torusProductMap_appTop_character f (AddMonoidHom.inr M M) m.2
  rw [h₁, map_one] at e1
  rw [h₂, map_one] at e2
  have h3 : (AddMonoidAlgebra.single m 1 : AddMonoidAlgebra k (M × M)) =
      AddMonoidAlgebra.single (m.1, 0) 1 * AddMonoidAlgebra.single (0, m.2) 1 := by
    rw [AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, add_zero, zero_add, one_mul]
  change (pullback.snd f (torusMap k (M × M))).appTop
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (M × M)))).inv (AddMonoidAlgebra.single m 1)) = 1
  rw [h3, map_mul, map_mul]
  exact (congrArg₂ (· * ·) e1.symm e2.symm).trans (one_mul 1)

private theorem mul_mul_inv_eq_mul_inv_mul {G : Type*} [CommGroup G] (m a b r s t : G) :
    m * r * s⁻¹ = m * (a * b)⁻¹ * (a * t * s⁻¹ * (b * r * t⁻¹)) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, mul_inv_rev]
  abel

/-- The quotient `μ^* φ / (α^* φ ⋅ π^* φ)`. -/
private noncomputable def torusCocycleQuotient
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦf : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
    (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hμ : IsMaximallyDominating (torusProductMap f Δ[M]))
    (hα : IsMaximallyDominating (torusShearMap f Φ hΦf))
    (hπ : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M))) :
    (pullback f (torusMap k (M × M))).GenericFunctionsˣ :=
  Units.map ((torusProductMap f Δ[M]).genericPullback hμ).toMonoidHom φ *
    (Units.map ((torusShearMap f Φ hΦf).genericPullback hα).toMonoidHom φ *
      Units.map ((torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ).toMonoidHom φ)⁻¹

section Quotient

variable [IsIntegral X] [IsIntegral (pullback f (torusMap k M))]
  [IsIntegral (pullback f (torusMap k (M × M)))]
  (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
  (hΦf : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
  (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
  (hμ : IsMaximallyDominating (torusProductMap f Δ[M]))
  (hα : IsMaximallyDominating (torusShearMap f Φ hΦf))
  (hπ : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M)))

variable (hΦe : torusUnitSection f ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X)
  (hass : (torusProductMap f Δ[M]) ≫ Φ.hom ≫ pullback.fst f (torusMap k M) =
    torusShearMap f Φ hΦf ≫ Φ.hom ≫ pullback.fst f (torusMap k M))
  (hpmax : IsMaximallyDominating (pullback.fst f (torusMap k M)))
  (hσmax : IsMaximallyDominating (Φ.hom ≫ pullback.fst f (torusMap k M)))

include hμ hΦe hass

omit [IsIntegral (pullback f (torusMap k M))] in
/-- The quotient `F` expressed by the units `φ ⋅ pr₁^* h / σ^* h'` of the charts. -/
private theorem genericPullback_chart_eq_torusCocycleQuotient_mul
    (h₁ h₂ h₃ : X.GenericFunctionsˣ) :
    let P := Units.map ((pullback.fst f (torusMap k M)).genericPullback hpmax).toMonoidHom
    let S := Units.map
      ((Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback hσmax).toMonoidHom
    Units.map ((torusProductMap f Δ[M]).genericPullback hμ).toMonoidHom (φ * P h₂ * (S h₁)⁻¹) =
      torusCocycleQuotient f Φ hΦf φ hμ hα hπ *
        (Units.map ((torusShearMap f Φ hΦf).genericPullback hα).toMonoidHom
            (φ * P h₃ * (S h₁)⁻¹) *
          Units.map ((torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ).toMonoidHom
            (φ * P h₂ * (S h₃)⁻¹)) := by
  intro P S
  set p := pullback.fst f (torusMap k M) with hp
  set r := pullback.fst f (torusMap k (M × M)) with hr
  set σ := Φ.hom ≫ p with hσ
  set e := torusUnitSection f (M := M) with he
  have hrmax : IsMaximallyDominating r :=
    isMaximallyDominating_of_comp_eq_id _ r (torusUnitSection_fst f)
  have hμσmax : IsMaximallyDominating (torusProductMap f Δ[M] ≫ σ) :=
    isMaximallyDominating_comp_of_sections (torusProductMap f (AddMonoidHom.fst M M)) e
      (torusProductMap_comp_eq_id f (M := M) rfl) hΦe
  have hπσmax : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M) ≫ σ) :=
    isMaximallyDominating_comp_of_sections (torusProductMap f (AddMonoidHom.snd M M)) e
      (torusProductMap_comp_eq_id f (M := M) rfl) hΦe
  have c₁ : Units.map ((torusProductMap f Δ[M]).genericPullback hμ).toMonoidHom (P h₂) =
      Units.map (r.genericPullback hrmax).toMonoidHom h₂ :=
    Units.ext (genericPullback_genericPullback (torusProductMap f Δ[M]) p hμ hpmax r hrmax
      (torusProductMap_fst f _) _)
  have c₂ : Units.map ((torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ).toMonoidHom (P
    h₂) =
      Units.map (r.genericPullback hrmax).toMonoidHom h₂ :=
    Units.ext (genericPullback_genericPullback (torusProductMap f (AddMonoidHom.inr M M)) p hπ hpmax
      r hrmax (torusProductMap_fst f _) _)
  have c₃ : Units.map ((torusShearMap f Φ hΦf).genericPullback hα).toMonoidHom (S h₁) =
      Units.map ((torusProductMap f Δ[M]).genericPullback hμ).toMonoidHom (S h₁) :=
    Units.ext ((genericPullback_genericPullback (torusShearMap f Φ hΦf) σ hα hσmax ((torusProductMap
      f Δ[M]) ≫ σ) hμσmax hass.symm _).trans
      (genericPullback_genericPullback (torusProductMap f Δ[M]) σ hμ hσmax ((torusProductMap f Δ[M])
        ≫ σ) hμσmax rfl _).symm)
  have c₄ : Units.map ((torusShearMap f Φ hΦf).genericPullback hα).toMonoidHom (P h₃) =
      Units.map ((torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ).toMonoidHom (S
        h₃) :=
    Units.ext ((genericPullback_genericPullback (torusShearMap f Φ hΦf) p hα hpmax ((torusProductMap
      f (AddMonoidHom.inr M M)) ≫ σ) hπσmax
      (torusShearMap_fst f Φ hΦf) _).trans
      (genericPullback_genericPullback (torusProductMap f (AddMonoidHom.inr M M)) σ hπ hσmax
        ((torusProductMap f (AddMonoidHom.inr M M)) ≫ σ) hπσmax rfl _).symm)
  rw [torusCocycleQuotient]
  simp only [map_mul, map_inv, c₁, c₂, c₃, c₄]
  exact mul_mul_inv_eq_mul_inv_mul _ _ _ _ _ _

variable [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] [IsNormal X]
  [IsLocallyNoetherian X] [IsNormal (pullback f (torusMap k M))]
  [IsLocallyNoetherian (pullback f (torusMap k M))] {D : AlgebraicCycle X ℤ}
  (hloc : ∀ x : X, ∃ (V : X.Opens) (h : X.GenericFunctionsˣ), x ∈ V ∧
    ∀ y ∈ V, D y = X.orderAt (h : X.GenericFunctions) y)
  (hφ₁ : ∀ y, (D.regularPullback (isRegular_fst_torusMap f)) (Φ.hom y) =
    (D.regularPullback (isRegular_fst_torusMap f)) y +
      (pullback f (torusMap k M)).orderAt (φ : (pullback f (torusMap k M)).GenericFunctions) y)

include hloc hφ₁ hpmax hσmax

omit [IsIntegral X] [IsIntegral (pullback f (torusMap k (M × M)))] in
omit hμ hΦe hass hloc in
/-- The pullback of the unit `φ ⋅ pr₁^* h' / σ^* h` of a pair of charts is a unit. -/
private theorem exists_isUnit_stalk_genericPullback_chart
    (q : pullback f (torusMap k (M × M)) ⟶ pullback f (torusMap k M))
    (hq : IsMaximallyDominating q) (h h' : X.GenericFunctionsˣ) (V V' : X.Opens)
    (hh : ∀ x ∈ V, D x = X.orderAt (h : X.GenericFunctions) x)
    (hh' : ∀ x ∈ V', D x = X.orderAt (h' : X.GenericFunctions) x)
    (w : ↥(pullback f (torusMap k (M × M))))
    (hw : (Φ.hom ≫ pullback.fst f (torusMap k M)) (q w) ∈ V)
    (hw' : pullback.fst f (torusMap k M) (q w) ∈ V')
    (ξ : genericPoints ↥(pullback f (torusMap k (M × M))))
    (hξw : (ξ : ↥(pullback f (torusMap k (M × M)))) ⤳ w) :
    ∃ b : (pullback f (torusMap k (M × M))).presheaf.stalk w, IsUnit b ∧
      (pullback f (torusMap k (M × M))).presheaf.stalkSpecializes hξw b =
        q.genericPullback hq
          ((φ * Units.map ((pullback.fst f (torusMap k M)).genericPullback hpmax).toMonoidHom h' *
            (Units.map ((Φ.hom ≫ pullback.fst f (torusMap k M)).genericPullback
              hσmax).toMonoidHom h)⁻¹ : (pullback f (torusMap k M)).GenericFunctionsˣ) :
                (pullback f (torusMap k M)).GenericFunctions) ξ := by
  let η : genericPoints ↥(pullback f (torusMap k M)) :=
    ⟨genericPoint _, Scheme.genericPoint_mem_genericPoints _⟩
  have hηq : (η : ↥(pullback f (torusMap k M))) ⤳ q w := genericPoint_specializes _
  obtain ⟨b, hb, hb'⟩ := exists_isUnit_stalk_chart f Φ φ hφ₁ hpmax hσmax h h' V V' hh hh'
    (q w) hw hw' η hηq
  exact ⟨q.stalkMap w b, hb.map (q.stalkMap w).hom,
    stalkSpecializes_stalkMap_eq_genericPullback_of_germ q hq _ w b ξ η hηq hb' hξw⟩

/-- The quotient `μ^* φ / (α^* φ ⋅ π^* φ)` is a unit at every point of `X × T × T`. -/
private theorem exists_isUnit_stalk_torusCocycleQuotient
    (w : ↥(pullback f (torusMap k (M × M))))
    (ξ : genericPoints ↥(pullback f (torusMap k (M × M))))
    (hξw : (ξ : ↥(pullback f (torusMap k (M × M)))) ⤳ w) :
    ∃ b : (pullback f (torusMap k (M × M))).presheaf.stalk w, IsUnit b ∧
      (pullback f (torusMap k (M × M))).presheaf.stalkSpecializes hξw b =
        (torusCocycleQuotient f Φ hΦf φ hμ hα hπ :
          (pullback f (torusMap k (M × M))).GenericFunctions) ξ := by
  set p := pullback.fst f (torusMap k M) with hp
  set σ := Φ.hom ≫ p with hσ
  obtain ⟨V₁, h₁, hx₁, hh₁⟩ := hloc (σ ((torusProductMap f Δ[M]) w))
  obtain ⟨V₂, h₂, hx₂, hh₂⟩ := hloc (pullback.fst f (torusMap k (M × M)) w)
  obtain ⟨V₃, h₃, hx₃, hh₃⟩ := hloc (σ ((torusProductMap f (AddMonoidHom.inr M M)) w))
  have e1 : p ((torusProductMap f Δ[M]) w) = pullback.fst f (torusMap k (M × M)) w := by
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans (by rw [torusProductMap_fst])
  have e2 : σ ((torusShearMap f Φ hΦf) w) = σ ((torusProductMap f Δ[M]) w) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hass]
  have e3 : p ((torusShearMap f Φ hΦf) w) = σ ((torusProductMap f (AddMonoidHom.inr M M)) w) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, torusShearMap_fst]
  have e4 : p ((torusProductMap f (AddMonoidHom.inr M M)) w) = pullback.fst f (torusMap k (M × M))
    w := by
    rw [← Scheme.Hom.comp_apply, torusProductMap_fst]
  obtain ⟨b₁, hb₁, g₁⟩ := exists_isUnit_stalk_genericPullback_chart f Φ φ hpmax hσmax hφ₁
    _ hμ h₁ h₂ V₁ V₂ hh₁ hh₂ w hx₁ (e1 ▸ hx₂) ξ hξw
  obtain ⟨b₂, hb₂, g₂⟩ := exists_isUnit_stalk_genericPullback_chart f Φ φ hpmax hσmax hφ₁
    _ hα h₁ h₃ V₁ V₃ hh₁ hh₃ w (e2 ▸ hx₁) (e3 ▸ hx₃) ξ hξw
  obtain ⟨b₃, hb₃, g₃⟩ := exists_isUnit_stalk_genericPullback_chart f Φ φ hpmax hσmax hφ₁
    _ hπ h₃ h₂ V₃ V₂ hh₃ hh₂ w hx₃ (e4 ▸ hx₂) ξ hξw
  obtain ⟨c, hc⟩ := hb₂.mul hb₃
  refine ⟨b₁ * ↑c⁻¹, hb₁.mul (c⁻¹).isUnit, ?_⟩
  have key := genericPullback_chart_eq_torusCocycleQuotient_mul f Φ hΦf φ hμ hα hπ hΦe hass
    hpmax hσmax h₁ h₂ h₃
  have h4 := (congrFun (congrArg Units.val key) ξ).trans
    (congrArg _ ((congrArg₂ (· * ·) g₂ g₃).symm.trans ((map_mul _ _ _).symm.trans
      (congrArg _ hc.symm))))
  rw [map_mul, g₁]
  refine (congrArg (· * _) h4).trans ?_
  exact (mul_assoc _ _ _).trans (by rw [← map_mul, Units.mul_inv, map_one, mul_one])

end Quotient

/-- The identity `μ^* φ = pr₁^* a ⋅ χ^m ⋅ α^* φ ⋅ π^* φ` as an identity of germs:
`a χ^m ⋅ α^* φ ⋅ π^* φ = μ^* φ`. -/
private theorem germ_mul_germ_eq_germ_mul
    [IsIntegral X] [IsIntegral (pullback f (torusMap k M))]
    [IsIntegral (pullback f (torusMap k (M × M)))] [IsNormal (pullback f (torusMap k (M × M)))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦf : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
    (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hμ : IsMaximallyDominating (torusProductMap f Δ[M]))
    (hα : IsMaximallyDominating (torusShearMap f Φ hΦf))
    (hπ : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M)))
    (hrmax : IsMaximallyDominating (pullback.fst f (torusMap k (M × M))))
    {a : X.GenericFunctionsˣ} {m : M × M}
    (ham : (torusProductMap f Δ[M]).genericPullback hμ φ =
      (pullback.fst f (torusMap k (M × M))).genericPullback hrmax a * torusCharacter f m *
        ((torusShearMap f Φ hΦf).genericPullback hα φ *
          (torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ φ))
    (W : (pullback f (torusMap k M)).Opens) (g : Γ(pullback f (torusMap k M), W))
    (η : genericPoints ↥(pullback f (torusMap k M)))
    (hηW : (η : ↥(pullback f (torusMap k M))) ∈ W)
    (hgη : (pullback f (torusMap k M)).presheaf.germ W η.1 hηW g =
      (φ : (pullback f (torusMap k M)).GenericFunctions) η)
    (V : X.Opens) (a₀ : Γ(X, V)) (zX : genericPoints X) (hV : (zX : X) ∈ V)
    (ha₀ : X.presheaf.germ V zX.1 hV a₀ = (a : X.GenericFunctions) zX)
    (w : ↥(pullback f (torusMap k (M × M)))) (hμw : (torusProductMap f Δ[M]) w ∈ W)
    (hαw : torusShearMap f Φ hΦf w ∈ W)
    (hπw : torusProductMap f (AddMonoidHom.inr M M) w ∈ W)
    (hrw : pullback.fst f (torusMap k (M × M)) w ∈ V) :
    (pullback f (torusMap k (M × M))).presheaf.germ
          (pullback.fst f (torusMap k (M × M)) ⁻¹ᵁ V) w hrw
          ((pullback.fst f (torusMap k (M × M))).app V a₀) *
        (pullback f (torusMap k (M × M))).presheaf.germ ⊤ w trivial
          (torusCharacterSection f m) *
      ((pullback f (torusMap k (M × M))).presheaf.germ (torusShearMap f Φ hΦf ⁻¹ᵁ W) w hαw
          ((torusShearMap f Φ hΦf).app W g) *
        (pullback f (torusMap k (M × M))).presheaf.germ
          (torusProductMap f (AddMonoidHom.inr M M) ⁻¹ᵁ W) w hπw
          ((torusProductMap f (AddMonoidHom.inr M M)).app W g)) =
    (pullback f (torusMap k (M × M))).presheaf.germ ((torusProductMap f Δ[M]) ⁻¹ᵁ W) w hμw
      ((torusProductMap f Δ[M]).app W g) := by
  let ξ : genericPoints ↥(pullback f (torusMap k (M × M))) :=
    ⟨genericPoint _, Scheme.genericPoint_mem_genericPoints _⟩
  have hξw : (ξ : ↥(pullback f (torusMap k (M × M)))) ⤳ w := genericPoint_specializes w
  apply Scheme.injective_stalkSpecializes_of_mem_genericPoints ξ.2 hξw
  have hr' := germ_app_eq_genericPullback (pullback.fst f (torusMap k (M × M))) hrmax a.1 V a₀ zX hV
    ha₀ ξ w hrw hξw
  have hχξ : (pullback f (torusMap k (M × M))).presheaf.stalkSpecializes hξw
      ((pullback f (torusMap k (M × M))).presheaf.germ ⊤ w trivial
        (torusCharacterSection f m)) = torusCharacter f m ξ :=
    TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _
  rw [map_mul, map_mul, map_mul, hr', hχξ,
    germ_app_eq_genericPullback (torusShearMap f Φ hΦf) hα _ W g η hηW hgη ξ w hαw hξw,
    germ_app_eq_genericPullback (torusProductMap f (AddMonoidHom.inr M M)) hπ _ W g η hηW hgη ξ w
      hπw hξw,
    germ_app_eq_genericPullback (torusProductMap f Δ[M]) hμ _ W g η hηW hgη ξ w hμw hξw]
  exact (congrFun ham ξ).symm

/-- Restricting `F = pr₁^* a ⋅ χ^m` along a section `u` of the multiplication for which
`u^* α^* φ ⋅ u^* π^* φ = φ` gives `pr₁^* a ⋅ u^* χ^m = 1`. -/
private theorem germ_mul_germ_eq_one_of_section
    [IsIntegral X] [IsIntegral (pullback f (torusMap k M))]
    [IsIntegral (pullback f (torusMap k (M × M)))] [IsNormal (pullback f (torusMap k (M × M)))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦf : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
    (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hμ : IsMaximallyDominating (torusProductMap f Δ[M]))
    (hα : IsMaximallyDominating (torusShearMap f Φ hΦf))
    (hπ : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M)))
    (hrmax : IsMaximallyDominating (pullback.fst f (torusMap k (M × M))))
    {a : X.GenericFunctionsˣ} {m : M × M}
    (ham : (torusProductMap f Δ[M]).genericPullback hμ φ =
      (pullback.fst f (torusMap k (M × M))).genericPullback hrmax a * torusCharacter f m *
        ((torusShearMap f Φ hΦf).genericPullback hα φ *
          (torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ φ))
    (W : (pullback f (torusMap k M)).Opens) (g : Γ(pullback f (torusMap k M), W))
    (η : genericPoints ↥(pullback f (torusMap k M)))
    (hηW : (η : ↥(pullback f (torusMap k M))) ∈ W)
    (hgη : (pullback f (torusMap k M)).presheaf.germ W η.1 hηW g =
      (φ : (pullback f (torusMap k M)).GenericFunctions) η)
    (V : X.Opens) (a₀ : Γ(X, V)) (zX : genericPoints X) (hV : (zX : X) ∈ V)
    (ha₀ : X.presheaf.germ V zX.1 hV a₀ = (a : X.GenericFunctions) zX)
    (u : pullback f (torusMap k M) ⟶ pullback f (torusMap k (M × M)))
    (hur : u ≫ pullback.fst f (torusMap k (M × M)) = pullback.fst f (torusMap k M))
    (huμ : u ≫ (torusProductMap f Δ[M]) = 𝟙 _) (n : M)
    (hun : u.appTop (torusCharacterSection f m) = torusCharacterSection f n)
    (y : ↥(pullback f (torusMap k M))) (hyW : y ∈ W) (hyV : pullback.fst f (torusMap k M) y ∈ V)
    (hg0 : (pullback f (torusMap k M)).presheaf.germ W y hyW g ≠ 0)
    (huα : u y ∈ torusShearMap f Φ hΦf ⁻¹ᵁ W)
    (huπ : u y ∈ torusProductMap f (AddMonoidHom.inr M M) ⁻¹ᵁ W)
    (h1 : (pullback f (torusMap k M)).presheaf.germ ((u ≫ torusShearMap f Φ hΦf) ⁻¹ᵁ W) y huα
          ((u ≫ torusShearMap f Φ hΦf).app W g) *
        (pullback f (torusMap k M)).presheaf.germ
          ((u ≫ torusProductMap f (AddMonoidHom.inr M M)) ⁻¹ᵁ W) y huπ
          ((u ≫ torusProductMap f (AddMonoidHom.inr M M)).app W g) =
      (pullback f (torusMap k M)).presheaf.germ W y hyW g) :
    (pullback f (torusMap k M)).presheaf.germ (pullback.fst f (torusMap k M) ⁻¹ᵁ V) y hyV
        ((pullback.fst f (torusMap k M)).app V a₀) *
      (pullback f (torusMap k M)).presheaf.germ ⊤ y trivial (torusCharacterSection f n) = 1 := by
  have hμ' : y ∈ (u ≫ (torusProductMap f Δ[M])) ⁻¹ᵁ W := by rw [huμ]; exact hyW
  have hμw : (torusProductMap f Δ[M]) (u y) ∈ W := by rwa [← Scheme.Hom.comp_apply]
  have hr' : y ∈ (u ≫ (pullback.fst f (torusMap k (M × M)))) ⁻¹ᵁ V := by rw [hur]; exact hyV
  have hrw : (pullback.fst f (torusMap k (M × M))) (u y) ∈ V := by
    change y ∈ (u ≫ (pullback.fst f (torusMap k (M × M)))) ⁻¹ᵁ V
    exact hr'
  have hy' := congrArg (u.stalkMap y) (germ_mul_germ_eq_germ_mul f Φ hΦf φ hμ hα hπ
    hrmax ham W g η hηW hgη V a₀ zX hV ha₀ (u y) hμw huα huπ hrw)
  simp only [map_mul] at hy'
  rw [stalkMap_germ_app u (pullback.fst f (torusMap k (M × M))) V a₀ y hrw, stalkMap_germ_app u
    (torusShearMap f Φ hΦf) W g y huα,
    stalkMap_germ_app u (torusProductMap f (AddMonoidHom.inr M M)) W g y huπ, stalkMap_germ_app u
      (torusProductMap f Δ[M]) W g y hμw, h1] at hy'
  have hid : (pullback f (torusMap k M)).presheaf.germ ((u ≫ (torusProductMap f Δ[M])) ⁻¹ᵁ W) y hμ'
      ((u ≫ (torusProductMap f Δ[M])).app W g) = (pullback f (torusMap k M)).presheaf.germ W y hyW
        g := by
    rw [germ_app_congr huμ W g y hμ' hyW]
    rfl
  have hχy : u.stalkMap y ((pullback f (torusMap k (M × M))).presheaf.germ ⊤ (u y) trivial
        (torusCharacterSection f m)) =
      (pullback f (torusMap k M)).presheaf.germ ⊤ y trivial (torusCharacterSection f n) := by
    rw [← hun]
    exact Scheme.Hom.germ_stalkMap_apply u ⊤ y trivial _
  rw [hχy, hid] at hy'
  replace hy' := (mul_eq_right₀ hg0).1 hy'
  rwa [germ_app_congr hur V a₀ y hr' hyV] at hy'

/-- If `pr₁^* a ⋅ χ^n = 1` at the image of the generic point under the unit section, then
`a = 1` and `χ^n = 1`. -/
private theorem germ_eq_one_and_torusCharacterSection_eq_one
    [IsIntegral (pullback f (torusMap k M))] (V : X.Opens) (a₀ : Γ(X, V))
    (zX : genericPoints X) (hV : (zX : X) ∈ V) (n : M)
    (hyV : pullback.fst f (torusMap k M) (torusUnitSection f zX.1) ∈ V)
    (h : (pullback f (torusMap k M)).presheaf.germ (pullback.fst f (torusMap k M) ⁻¹ᵁ V)
          (torusUnitSection f zX.1) hyV ((pullback.fst f (torusMap k M)).app V a₀) *
        (pullback f (torusMap k M)).presheaf.germ ⊤ (torusUnitSection f zX.1) trivial
          (torusCharacterSection f n) = 1) :
    X.presheaf.germ V zX.1 hV a₀ = 1 ∧ torusCharacterSection f n = 1 := by
  set p := pullback.fst f (torusMap k M) with hp
  set e := torusUnitSection f (M := M) with he
  set y := e zX.1 with hy
  have hep : e ≫ p = 𝟙 X := torusUnitSection_fst f
  have hpy : p y = zX.1 := by rw [hy, ← Scheme.Hom.comp_apply, hep]; rfl
  have hx : zX.1 ∈ (e ≫ p) ⁻¹ᵁ V := by rw [hep]; exact hV
  have hz := congrArg (e.stalkMap zX.1) h
  rw [map_mul, map_one, stalkMap_germ_app e p V a₀ zX.1 hyV,
    germ_app_congr hep V a₀ zX.1 hx hV] at hz
  have hχz : e.stalkMap zX.1 ((pullback f (torusMap k M)).presheaf.germ ⊤ y trivial
      (torusCharacterSection f n)) = 1 := by
    refine (Scheme.Hom.germ_stalkMap_apply e ⊤ zX.1 trivial _).trans ?_
    exact (congrArg (X.presheaf.germ ⊤ zX.1 trivial)
      (torusUnitSection_appTop_character f n)).trans (map_one _)
  rw [hχz, mul_one] at hz
  have ha1 : X.presheaf.germ V zX.1 hV a₀ = 1 := hz
  have hpa : (pullback f (torusMap k M)).presheaf.germ (p ⁻¹ᵁ V) y hyV (p.app V a₀) = 1 := by
    have : ∀ (x : X) (_ : x = zX.1) (hm : x ∈ V), X.presheaf.germ V x hm a₀ = 1 := by
      rintro x rfl hm
      exact ha1
    refine (Scheme.Hom.germ_stalkMap_apply p V y hyV a₀).symm.trans ?_
    exact (congrArg (p.stalkMap y) (this _ hpy hyV)).trans (map_one _)
  rw [hpa, one_mul] at h
  refine ⟨ha1, germ_injective_of_isIntegral _ y (U := ⊤) trivial ?_⟩
  rw [h, map_one]

/-- A morphism which factors through the unit section pulls the germ of `φ` back to `1`, if `φ`
restricts to `1` along the unit section. -/
private theorem germ_app_eq_one_of_eq_comp_torusUnitSection
    (W : (pullback f (torusMap k M)).Opens) (g : Γ(pullback f (torusMap k M), W))
    (z : X) (hyW : torusUnitSection f z ∈ W)
    (hc₁ : (torusUnitSection f (M := M)).stalkMap z
      ((pullback f (torusMap k M)).presheaf.germ W (torusUnitSection f z) hyW g) = 1)
    (q : pullback f (torusMap k M) ⟶ pullback f (torusMap k M))
    (t : pullback f (torusMap k M) ⟶ X) (hq : q = t ≫ torusUnitSection f)
    (y : ↥(pullback f (torusMap k M))) (ht : t y = z) (hm : y ∈ q ⁻¹ᵁ W) :
    (pullback f (torusMap k M)).presheaf.germ (q ⁻¹ᵁ W) y hm (q.app W g) = 1 := by
  subst hq
  have heg (x : X) (hx : x = z) (hm : x ∈ torusUnitSection f (M := M) ⁻¹ᵁ W) :
      X.presheaf.germ (torusUnitSection f (M := M) ⁻¹ᵁ W) x hm
        ((torusUnitSection f).app W g) = 1 := by
    subst hx
    rw [← hc₁]
    exact (Scheme.Hom.germ_stalkMap_apply (torusUnitSection f) W _ hyW g).symm
  exact (stalkMap_germ_app t (torusUnitSection f) W g y hm).symm.trans
    ((congrArg (t.stalkMap y) (heg _ ht _)).trans (map_one _))

/-- Restricting `pr₁^* a ⋅ χ^m` along the section `(x, s) ↦ (x, s, 1)` shows `a = 1` and
`χ^{m.1} = 1`. -/
private theorem germ_eq_one_and_torusCharacterSection_fst_eq_one
    [IsIntegral X] [IsIntegral (pullback f (torusMap k M))]
    [IsIntegral (pullback f (torusMap k (M × M)))] [IsNormal (pullback f (torusMap k (M × M)))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦf : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
    (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hμ : IsMaximallyDominating (torusProductMap f Δ[M]))
    (hα : IsMaximallyDominating (torusShearMap f Φ hΦf))
    (hπ : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M)))
    (hrmax : IsMaximallyDominating (pullback.fst f (torusMap k (M × M))))
    {a : X.GenericFunctionsˣ} {m : M × M}
    (ham : (torusProductMap f Δ[M]).genericPullback hμ φ =
      (pullback.fst f (torusMap k (M × M))).genericPullback hrmax a * torusCharacter f m *
        ((torusShearMap f Φ hΦf).genericPullback hα φ *
          (torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ φ))
    (hΦe : torusUnitSection f ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X)
    (zX : genericPoints X) (η : genericPoints ↥(pullback f (torusMap k M)))
    (W : (pullback f (torusMap k M)).Opens) (g : Γ(pullback f (torusMap k M), W))
    (hηW : (η : ↥(pullback f (torusMap k M))) ∈ W)
    (hgη : (pullback f (torusMap k M)).presheaf.germ W η.1 hηW g =
      (φ : (pullback f (torusMap k M)).GenericFunctions) η)
    (hyW : torusUnitSection f zX.1 ∈ W)
    (hc₁ : (torusUnitSection f).stalkMap zX.1
      ((pullback f (torusMap k M)).presheaf.germ W (torusUnitSection f zX.1) hyW g) = 1)
    (V : X.Opens) (a₀ : Γ(X, V)) (hV : (zX : X) ∈ V)
    (ha₀ : X.presheaf.germ V zX.1 hV a₀ = (a : X.GenericFunctions) zX) :
    X.presheaf.germ V zX.1 hV a₀ = 1 ∧ torusCharacterSection f m.1 = 1 := by
  set p := pullback.fst f (torusMap k M) with hp
  set α := torusShearMap f Φ hΦf with hαdef
  set π := torusProductMap f (AddMonoidHom.inr M M) with hπdef
  set u₁ := torusProductMap f (AddMonoidHom.fst M M) with hudef
  have h1α : u₁ ≫ α = 𝟙 _ := torusProductMap_fst_comp_torusShearMap f Φ hΦf hΦe
  have h1π : u₁ ≫ π = p ≫ torusUnitSection f := torusProductMap_fst_comp_inr f
  have hpy : p (torusUnitSection f zX.1) = zX.1 := by
    rw [← Scheme.Hom.comp_apply, torusUnitSection_fst]; rfl
  have hyV : p (torusUnitSection f zX.1) ∈ V := by rw [hpy]; exact hV
  have hg0 : (pullback f (torusMap k M)).presheaf.germ W (torusUnitSection f zX.1) hyW g ≠ 0 :=
    fun h0 ↦ by
      rw [h0, map_zero] at hc₁
      exact zero_ne_one hc₁
  have hmem {q : pullback f (torusMap k M) ⟶ pullback f (torusMap k M)}
      (hq : q (torusUnitSection f zX.1) = torusUnitSection f zX.1) :
      torusUnitSection f zX.1 ∈ q ⁻¹ᵁ W := by
    change q (torusUnitSection f zX.1) ∈ W
    rw [hq]
    exact hyW
  have hqey : (p ≫ torusUnitSection f (M := M)) (torusUnitSection f zX.1) =
      torusUnitSection f zX.1 := by rw [Scheme.Hom.comp_apply, hpy]
  have hgy : (pullback f (torusMap k M)).presheaf.germ
      ((𝟙 (pullback f (torusMap k M))) ⁻¹ᵁ W) (torusUnitSection f zX.1) (hmem (q := 𝟙 _) rfl)
      ((𝟙 (pullback f (torusMap k M)) :).app W g) =
        (pullback f (torusMap k M)).presheaf.germ W (torusUnitSection f zX.1) hyW g := rfl
  have H := germ_mul_germ_eq_one_of_section f Φ hΦf φ hμ hα hπ hrmax ham W g η hηW hgη V a₀
    zX hV ha₀ u₁ (torusProductMap_fst f _) (torusProductMap_comp_eq_id f (M := M) rfl) m.1
    (torusProductMap_appTop_character f (AddMonoidHom.fst M M) m) (torusUnitSection f zX.1)
    hyW hyV hg0
    (by change torusUnitSection f zX.1 ∈ (u₁ ≫ α) ⁻¹ᵁ W; rw [h1α]; exact hyW)
    (by change torusUnitSection f zX.1 ∈ (u₁ ≫ π) ⁻¹ᵁ W; rw [h1π]; exact hmem hqey)
    ((congrArg₂ (· * ·) (germ_app_congr h1α W g (torusUnitSection f zX.1) _ (hmem (q := 𝟙 _) rfl))
      (germ_app_eq_one_of_eq_comp_torusUnitSection f W g zX.1 hyW hc₁ (u₁ ≫ π) p h1π _ hpy _)).trans
      ((mul_one _).trans hgy))
  exact germ_eq_one_and_torusCharacterSection_eq_one f V a₀ zX hV m.1 hyV H

/-- Restricting `pr₁^* a ⋅ χ^m` along the section `(x, t) ↦ (x, 1, t)` shows `a = 1` and
`χ^{m.2} = 1`. -/
private theorem germ_eq_one_and_torusCharacterSection_snd_eq_one
    [IsIntegral X] [IsIntegral (pullback f (torusMap k M))]
    [IsIntegral (pullback f (torusMap k (M × M)))] [IsNormal (pullback f (torusMap k (M × M)))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦf : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
    (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hμ : IsMaximallyDominating (torusProductMap f Δ[M]))
    (hα : IsMaximallyDominating (torusShearMap f Φ hΦf))
    (hπ : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M)))
    (hrmax : IsMaximallyDominating (pullback.fst f (torusMap k (M × M))))
    {a : X.GenericFunctionsˣ} {m : M × M}
    (ham : (torusProductMap f Δ[M]).genericPullback hμ φ =
      (pullback.fst f (torusMap k (M × M))).genericPullback hrmax a * torusCharacter f m *
        ((torusShearMap f Φ hΦf).genericPullback hα φ *
          (torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ φ))
    (hΦe : torusUnitSection f ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X)
    (zX : genericPoints X) (η : genericPoints ↥(pullback f (torusMap k M)))
    (W : (pullback f (torusMap k M)).Opens) (g : Γ(pullback f (torusMap k M), W))
    (hηW : (η : ↥(pullback f (torusMap k M))) ∈ W)
    (hgη : (pullback f (torusMap k M)).presheaf.germ W η.1 hηW g =
      (φ : (pullback f (torusMap k M)).GenericFunctions) η)
    (hyW : torusUnitSection f zX.1 ∈ W)
    (hc₁ : (torusUnitSection f).stalkMap zX.1
      ((pullback f (torusMap k M)).presheaf.germ W (torusUnitSection f zX.1) hyW g) = 1)
    (V : X.Opens) (a₀ : Γ(X, V)) (hV : (zX : X) ∈ V)
    (ha₀ : X.presheaf.germ V zX.1 hV a₀ = (a : X.GenericFunctions) zX) :
    X.presheaf.germ V zX.1 hV a₀ = 1 ∧ torusCharacterSection f m.2 = 1 := by
  set p := pullback.fst f (torusMap k M) with hp
  set α := torusShearMap f Φ hΦf with hαdef
  set π := torusProductMap f (AddMonoidHom.inr M M) with hπdef
  set u₂ := torusProductMap f (AddMonoidHom.snd M M) with hudef
  set σ := Φ.hom ≫ p with hσdef
  have h2α : u₂ ≫ α = σ ≫ torusUnitSection f := torusProductMap_snd_comp_torusShearMap f Φ hΦf
  have h2π : u₂ ≫ π = 𝟙 _ := torusProductMap_comp_eq_id f (M := M) rfl
  have hpy : p (torusUnitSection f zX.1) = zX.1 := by
    rw [← Scheme.Hom.comp_apply, torusUnitSection_fst]; rfl
  have hyV : p (torusUnitSection f zX.1) ∈ V := by rw [hpy]; exact hV
  have hg0 : (pullback f (torusMap k M)).presheaf.germ W (torusUnitSection f zX.1) hyW g ≠ 0 :=
    fun h0 ↦ by
      rw [h0, map_zero] at hc₁
      exact zero_ne_one hc₁
  have hmem {q : pullback f (torusMap k M) ⟶ pullback f (torusMap k M)}
      (hq : q (torusUnitSection f zX.1) = torusUnitSection f zX.1) :
      torusUnitSection f zX.1 ∈ q ⁻¹ᵁ W := by
    change q (torusUnitSection f zX.1) ∈ W
    rw [hq]
    exact hyW
  have hσy : σ (torusUnitSection f zX.1) = zX.1 := by
    rw [← Scheme.Hom.comp_apply, show torusUnitSection f ≫ σ = 𝟙 X from hΦe]; rfl
  have hqey : (σ ≫ torusUnitSection f (M := M)) (torusUnitSection f zX.1) =
      torusUnitSection f zX.1 := by rw [Scheme.Hom.comp_apply, hσy]
  have hgy : (pullback f (torusMap k M)).presheaf.germ
      ((𝟙 (pullback f (torusMap k M))) ⁻¹ᵁ W) (torusUnitSection f zX.1) (hmem (q := 𝟙 _) rfl)
      ((𝟙 (pullback f (torusMap k M)) :).app W g) =
        (pullback f (torusMap k M)).presheaf.germ W (torusUnitSection f zX.1) hyW g := rfl
  have H := germ_mul_germ_eq_one_of_section f Φ hΦf φ hμ hα hπ hrmax ham W g η hηW hgη V a₀
    zX hV ha₀ u₂ (torusProductMap_fst f _) (torusProductMap_comp_eq_id f (M := M) rfl) m.2
    (torusProductMap_appTop_character f (AddMonoidHom.snd M M) m) (torusUnitSection f zX.1)
    hyW hyV hg0
    (by change torusUnitSection f zX.1 ∈ (u₂ ≫ α) ⁻¹ᵁ W; rw [h2α]; exact hmem hqey)
    (by change torusUnitSection f zX.1 ∈ (u₂ ≫ π) ⁻¹ᵁ W; rw [h2π]; exact hyW)
    ((congrArg₂ (· * ·)
      (germ_app_eq_one_of_eq_comp_torusUnitSection f W g zX.1 hyW hc₁ (u₂ ≫ α) σ h2α _ hσy _)
      (germ_app_congr h2π W g (torusUnitSection f zX.1) _ (hmem (q := 𝟙 _) rfl))).trans
      ((one_mul _).trans hgy))
  exact germ_eq_one_and_torusCharacterSection_eq_one f V a₀ zX hV m.2 hyV H

/-- Restricting `F = pr₁^* a ⋅ χ^m` along the two unit sections shows `a = 1` and `χ^m = 1`,
since `φ` is `1` along the unit section of `X × T`. -/
private theorem apply_eq_one_and_torusCharacterSection_eq_one
    [IsIntegral X] [IsIntegral (pullback f (torusMap k M))]
    [IsIntegral (pullback f (torusMap k (M × M)))] [IsNormal (pullback f (torusMap k (M × M)))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦf : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
    (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hμ : IsMaximallyDominating (torusProductMap f Δ[M]))
    (hα : IsMaximallyDominating (torusShearMap f Φ hΦf))
    (hπ : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M)))
    (hrmax : IsMaximallyDominating (pullback.fst f (torusMap k (M × M))))
    {a : X.GenericFunctionsˣ} {m : M × M}
    (ham : (torusProductMap f Δ[M]).genericPullback hμ φ =
      (pullback.fst f (torusMap k (M × M))).genericPullback hrmax a * torusCharacter f m *
        ((torusShearMap f Φ hΦf).genericPullback hα φ *
          (torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ φ))
    (hΦe : torusUnitSection f ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X)
    (zX : genericPoints X) (η : genericPoints ↥(pullback f (torusMap k M)))
    (W : (pullback f (torusMap k M)).Opens) (g : Γ(pullback f (torusMap k M), W))
    (hηW : (η : ↥(pullback f (torusMap k M))) ∈ W)
    (hgη : (pullback f (torusMap k M)).presheaf.germ W η.1 hηW g =
      (φ : (pullback f (torusMap k M)).GenericFunctions) η)
    (hyW : torusUnitSection f zX.1 ∈ W)
    (hc₁ : (torusUnitSection f).stalkMap zX.1
      ((pullback f (torusMap k M)).presheaf.germ W (torusUnitSection f zX.1) hyW g) = 1)  :
    (a : X.GenericFunctions) zX = 1 ∧ torusCharacterSection f m = 1 := by
  obtain ⟨V, hV, a₀, ha₀⟩ := X.presheaf.exists_germ_eq (a.1 zX)
  have H₁ := germ_eq_one_and_torusCharacterSection_fst_eq_one f Φ hΦf φ hμ hα hπ hrmax ham hΦe zX η
    W g hηW hgη hyW hc₁ V a₀ hV ha₀
  have H₂ := germ_eq_one_and_torusCharacterSection_snd_eq_one f Φ hΦf φ hμ hα hπ hrmax ham hΦe zX η
    W g hηW hgη hyW hc₁ V a₀ hV ha₀
  exact ⟨ha₀.symm.trans H₁.1, torusCharacterSection_eq_one f m H₁.2 H₂.2⟩

/-- **The decomposition of the quotient**: `μ^* φ = pr₁^* a ⋅ χ^m ⋅ α^* φ ⋅ π^* φ` for a
rational function `a` on `X` and a character `m`. -/
private theorem exists_genericPullback_torusMulMap_eq
    [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] [IsIntegral X] [IsNormal X]
    [IsLocallyNoetherian X]
    [IsIntegral (pullback f (torusMap k M))] [IsNormal (pullback f (torusMap k M))]
    [IsLocallyNoetherian (pullback f (torusMap k M))]
    [IsIntegral (pullback f (torusMap k (M × M)))] [IsNormal (pullback f (torusMap k (M × M)))]
    [IsLocallyNoetherian (pullback f (torusMap k (M × M)))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦf : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
    (hΦe : torusUnitSection f ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X)
    (hass : torusProductMap f Δ[M] ≫ Φ.hom ≫ pullback.fst f (torusMap k M) =
      torusShearMap f Φ hΦf ≫ Φ.hom ≫ pullback.fst f (torusMap k M))
    {D : AlgebraicCycle X ℤ}
    (hloc : ∀ x : X, ∃ (V : X.Opens) (h : X.GenericFunctionsˣ), x ∈ V ∧
      ∀ y ∈ V, D y = X.orderAt (h : X.GenericFunctions) y)
    (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hφ₁ : ∀ y, (D.regularPullback (isRegular_fst_torusMap f)) (Φ.hom y) =
      (D.regularPullback (isRegular_fst_torusMap f)) y +
        (pullback f (torusMap k M)).orderAt
          (φ : (pullback f (torusMap k M)).GenericFunctions) y)
    (hμ : IsMaximallyDominating (torusProductMap f Δ[M]))
    (hα : IsMaximallyDominating (torusShearMap f Φ hΦf))
    (hπ : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M)))
    (hrmax : IsMaximallyDominating (pullback.fst f (torusMap k (M × M)))) :
    ∃ (a : X.GenericFunctionsˣ) (m : M × M),
      (torusProductMap f Δ[M]).genericPullback hμ φ =
        (pullback.fst f (torusMap k (M × M))).genericPullback hrmax a * torusCharacter f m *
          ((torusShearMap f Φ hΦf).genericPullback hα φ *
            (torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ φ) := by
  set p := pullback.fst f (torusMap k M) with hp
  set r := pullback.fst f (torusMap k (M × M)) with hr
  have hpmax : IsMaximallyDominating p :=
    isMaximallyDominating_of_comp_eq_id _ p (torusUnitSection_fst f)
  have hσmax : IsMaximallyDominating (Φ.hom ≫ p) :=
    isMaximallyDominating_of_comp_eq_id _ _ hΦe
  let ξ : genericPoints ↥(pullback f (torusMap k (M × M))) :=
    ⟨genericPoint _, Scheme.genericPoint_mem_genericPoints _⟩
  set F := torusCocycleQuotient f Φ hΦf φ hμ hα hπ with hF
  have hF0 (w : ↥(pullback f (torusMap k (M × M)))) :
      (pullback f (torusMap k (M × M))).orderAt
        (F : (pullback f (torusMap k (M × M))).GenericFunctions) w = 0 := by
    have hξw : (ξ : ↥(pullback f (torusMap k (M × M)))) ⤳ w := genericPoint_specializes w
    obtain ⟨b, hb, hb'⟩ := exists_isUnit_stalk_torusCocycleQuotient f Φ hΦf φ hμ hα hπ hΦe hass
      hpmax hσmax hloc hφ₁ w ξ hξw
    exact Scheme.orderAt_eq_zero_of_isUnit_of_specializes hξw hb hb'
  obtain ⟨a, m, ham⟩ := exists_eq_genericPullback_mul_torusCharacter (M := M × M) f hrmax F
    fun w _ ↦ hF0 w
  refine ⟨a, m, ?_⟩
  have key : F * (Units.map ((torusShearMap f Φ hΦf).genericPullback hα).toMonoidHom φ *
        Units.map ((torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ).toMonoidHom
          φ) =
      Units.map ((torusProductMap f Δ[M]).genericPullback hμ).toMonoidHom φ := by
    rw [hF, torusCocycleQuotient, inv_mul_cancel_right]
  rw [← ham]
  exact (congrArg Units.val key).symm

/-- **The cocycle identity** `φ (x, s t) = φ (t x, s) φ (x, t)` for the normalized rational
function `φ` of a locally principal divisor. -/
theorem linearization_cocycle {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] [LocallyOfFiniteType f] [IsIntegral X] [IsNormal X]
    [IsLocallyNoetherian X]
    [IsIntegral (pullback f (torusMap k M))] [IsNormal (pullback f (torusMap k M))]
    [IsLocallyNoetherian (pullback f (torusMap k M))]
    [IsIntegral (pullback f (torusMap k (M × M)))] [IsNormal (pullback f (torusMap k (M × M)))]
    [IsLocallyNoetherian (pullback f (torusMap k (M × M)))]
    (Φ : pullback f (torusMap k M) ≅ pullback f (torusMap k M))
    (hΦf : Φ.hom ≫ pullback.fst f (torusMap k M) ≫ f = pullback.fst f (torusMap k M) ≫ f)
    (hΦe : torusUnitSection f ≫ Φ.hom ≫ pullback.fst f (torusMap k M) = 𝟙 X)
    (hass : torusProductMap f (AddMonoidHom.prod (AddMonoidHom.id M) (AddMonoidHom.id M)) ≫
        Φ.hom ≫ pullback.fst f (torusMap k M) =
      torusShearMap f Φ hΦf ≫ Φ.hom ≫ pullback.fst f (torusMap k M))
    {D : AlgebraicCycle X ℤ}
    (hloc : ∀ x : X, ∃ (V : X.Opens) (h : X.GenericFunctionsˣ), x ∈ V ∧
      ∀ y ∈ V, D y = X.orderAt (h : X.GenericFunctions) y)
    (φ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hφ₁ : ∀ y, (D.regularPullback (isRegular_fst_torusMap f)) (Φ.hom y) =
      (D.regularPullback (isRegular_fst_torusMap f)) y +
        (pullback f (torusMap k M)).orderAt
          (φ : (pullback f (torusMap k M)).GenericFunctions) y)
    (hφ₂ : ∀ (z : genericPoints X) (η : genericPoints ↥(pullback f (torusMap k M)))
      (h : (η : ↥(pullback f (torusMap k M))) ⤳ torusUnitSection f z.1),
      ∃ a : (pullback f (torusMap k M)).presheaf.stalk (torusUnitSection f z.1),
        (pullback f (torusMap k M)).presheaf.stalkSpecializes h a =
            (φ : (pullback f (torusMap k M)).GenericFunctions) η ∧
          (torusUnitSection f).stalkMap z.1 a = 1)
    (hμ : IsMaximallyDominating
      (torusProductMap f (AddMonoidHom.prod (AddMonoidHom.id M) (AddMonoidHom.id M))))
    (hα : IsMaximallyDominating (torusShearMap f Φ hΦf))
    (hπ : IsMaximallyDominating (torusProductMap f (AddMonoidHom.inr M M))) :
    (torusProductMap f (AddMonoidHom.prod (AddMonoidHom.id M)
          (AddMonoidHom.id M))).genericPullback hμ φ =
      (torusShearMap f Φ hΦf).genericPullback hα φ *
        (torusProductMap f (AddMonoidHom.inr M M)).genericPullback hπ φ := by
  have hrmax : IsMaximallyDominating (pullback.fst f (torusMap k (M × M))) :=
    isMaximallyDominating_of_comp_eq_id _ _ (torusUnitSection_fst f)
  obtain ⟨a, m, ham⟩ := exists_genericPullback_torusMulMap_eq f Φ hΦf hΦe hass hloc φ hφ₁ hμ hα
    hπ hrmax
  -- restrict along the two unit sections, at the generic point of the unit section
  let η : genericPoints ↥(pullback f (torusMap k M)) :=
    ⟨genericPoint _, Scheme.genericPoint_mem_genericPoints _⟩
  let zX : genericPoints X := ⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩
  have hη : (η : ↥(pullback f (torusMap k M))) ⤳ torusUnitSection f zX.1 :=
    genericPoint_specializes _
  obtain ⟨c₀, hc₀, hc₁⟩ := hφ₂ zX η hη
  obtain ⟨W, hyW, g, hg⟩ := (pullback f (torusMap k M)).presheaf.exists_germ_eq c₀
  have hηW : (η : ↥(pullback f (torusMap k M))) ∈ W := hη.mem_open W.isOpen hyW
  have hgη : (pullback f (torusMap k M)).presheaf.germ W η.1 hηW g =
      (φ : (pullback f (torusMap k M)).GenericFunctions) η := by
    rw [← hc₀, ← hg]
    exact (TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _).symm
  rw [← hg] at hc₁
  obtain ⟨ha, hχ⟩ := apply_eq_one_and_torusCharacterSection_eq_one f Φ hΦf φ hμ hα hπ hrmax ham
    hΦe zX η W g hηW hgη hyW hc₁
  have ha1 : (a : X.GenericFunctions) = 1 := by
    funext ζ
    obtain rfl : ζ = zX := Subtype.ext (by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using ζ.2)
    exact ha
  have hchar : torusCharacter f (k := k) m = 1 := by
    funext ζ
    change (pullback f (torusMap k (M × M))).presheaf.germ ⊤ ζ.1 trivial
      (torusCharacterSection f m) = 1
    rw [hχ, map_one]
  refine ham.trans ?_
  rw [ha1, map_one, hchar, one_mul, one_mul]

end AlgebraicGeometry
