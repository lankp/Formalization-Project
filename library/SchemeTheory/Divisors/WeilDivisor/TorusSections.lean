/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.WeilDivisor.TorusCocycle
import SchemeTheory.Divisors.GenericFunctions.Sections

/-!
# Functions on the product of a scheme with a split torus

Over an affine open `V` of `X` the functions on `V × T_M` are the group ring `Γ(V)[M]`; hence the
characters are linearly independent over the rational functions of `X`.

## Main results

* `AlgebraicGeometry.exists_ringEquiv_torusChart`.
* `AlgebraicGeometry.eq_zero_of_sum_genericPullback_mul_torusCharacter`: the characters are
  linearly independent over the rational functions of `X`.
* `AlgebraicGeometry.exists_sum_genericPullback_mul_torusCharacter_eq`: the weight decomposition.

## Tags

torus, character, weight
-/

public section

open CategoryTheory CategoryTheory.Limits Order

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k))

variable (k M) in
/-- The character `χ^m` as a function on `X × T`. -/
noncomputable abbrev torusMonomial (f : X ⟶ Spec (.of k)) (m : M) :
    Γ(pullback f (torusMap k M), ⊤) :=
  (pullback.snd f (torusMap k M)).appTop
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.single m 1))

/-- An irreducible scheme has only one generic point. -/
private theorem genericPoints_subsingleton_of_irreducible {Y : Scheme.{u}} [IrreducibleSpace Y]
    (η η' : genericPoints Y) : η = η' :=
  Subtype.ext (by
    have h1 := η.2
    have h2 := η'.2
    simp only [genericPoints_eq_singleton, Set.mem_singleton_iff] at h1 h2
    exact h1.trans h2.symm)

/-- The functions of an affine open pulled back along a morphism that factors through it. -/
private theorem ΓSpecIso_hom_appLE_of_eq_fromSpec {V : X.Opens} (hV : IsAffineOpen V)
    {B : CommRingCat} (φ : Γ(X, V) ⟶ B) {q : Spec B ⟶ X} (hq : q = Spec.map φ ≫ hV.fromSpec)
    (e : ⊤ ≤ q ⁻¹ᵁ V) (a : Γ(X, V)) : (Scheme.ΓSpecIso B).hom (q.appLE V ⊤ e a) = φ a := by
  subst hq
  have h : (Spec.map φ ≫ hV.fromSpec).appLE V ⊤ e =
      (Scheme.ΓSpecIso Γ(X, V)).inv ≫ (Spec.map φ).appTop := by
    have h1 : (Spec Γ(X, V)).presheaf.map (eqToHom hV.fromSpec_preimage_self).op ≫
        (Spec.map φ).appLE (hV.fromSpec ⁻¹ᵁ V) ⊤ e = (Spec.map φ).appLE ⊤ ⊤ le_top :=
      Scheme.Hom.map_appLE _ _ _
    have h2 : (Spec.map φ).appLE ⊤ ⊤ le_top = (Spec.map φ).appTop :=
      (Scheme.Hom.app_eq_appLE _).symm
    rw [Scheme.Hom.comp_appLE, hV.fromSpec_app_self, Category.assoc, h1, h2]
  rw [h]
  exact (congr($(Scheme.ΓSpecIso_naturality φ) ((Scheme.ΓSpecIso Γ(X, V)).inv a))).trans
    (by simp)

/-- The open immersion of the torus over `Γ(V)` onto the preimage of an affine open `V`. -/
private theorem exists_openImmersion_torusChart {V : X.Opens} (hV : IsAffineOpen V) :
    ∃ (j : Spec (.of (AddMonoidAlgebra Γ(X, V) M)) ⟶ pullback f (torusMap k M))
      (_ : IsOpenImmersion j),
      j ≫ pullback.fst f (torusMap k M) =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) (AddMonoidAlgebra Γ(X, V) M))) ≫
          hV.fromSpec ∧
      j ≫ pullback.snd f (torusMap k M) =
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom M
          (Spec.preimage (hV.fromSpec ≫ f)).hom)) ∧
      j.opensRange = pullback.fst f (torusMap k M) ⁻¹ᵁ V := by
  set p := pullback.fst f (torusMap k M) with hp
  obtain ⟨i, h1, h2⟩ := exists_iso_spec_pullback_torus (M := M) f (K := Γ(X, V)) hV.fromSpec
  set j : Spec (.of (AddMonoidAlgebra Γ(X, V) M)) ⟶ pullback f (torusMap k M) :=
    i.inv ≫ pullback.snd hV.fromSpec p with hj
  have : IsOpenImmersion j := inferInstance
  refine ⟨j, this, ?_, ?_, ?_⟩
  · rw [hj, Category.assoc, ← pullback.condition, ← h1, Category.assoc, Iso.inv_hom_id_assoc]
  · rw [hj, Category.assoc, ← h2, Iso.inv_hom_id_assoc]
  · refine (Scheme.Hom.opensRange_comp_of_isIso i.inv (pullback.snd hV.fromSpec p)).trans ?_
    refine TopologicalSpace.Opens.ext ?_
    refine (IsOpenImmersion.range_pullbackSnd hV.fromSpec p).trans ?_
    exact congrArg (fun U : X.Opens ↦ ((p ⁻¹ᵁ U : (pullback f (torusMap k M)).Opens) :
      Set ↥(pullback f (torusMap k M)))) hV.opensRange_fromSpec

/-- In the chart of `V × T` a function pulled back from `V` is a constant of `Γ(V)[M]`. -/
private theorem ΓSpecIso_hom_appLE_torusChart_app {V : X.Opens} (hV : IsAffineOpen V)
    (j : Spec (.of (AddMonoidAlgebra Γ(X, V) M)) ⟶ pullback f (torusMap k M))
    (hjp : j ≫ pullback.fst f (torusMap k M) =
      Spec.map (CommRingCat.ofHom (algebraMap Γ(X, V) (AddMonoidAlgebra Γ(X, V) M))) ≫
        hV.fromSpec)
    (hpre : ⊤ ≤ j ⁻¹ᵁ (pullback.fst f (torusMap k M) ⁻¹ᵁ V)) (a : Γ(X, V)) :
    (Scheme.ΓSpecIso _).hom (j.appLE (pullback.fst f (torusMap k M) ⁻¹ᵁ V) ⊤ hpre
        ((pullback.fst f (torusMap k M)).app V a)) = AddMonoidAlgebra.single 0 a := by
  set p := pullback.fst f (torusMap k M) with hp
  have h : p.app V ≫ j.appLE (p ⁻¹ᵁ V) ⊤ hpre = (j ≫ p).appLE V ⊤ hpre := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact (congrArg (Scheme.ΓSpecIso _).hom congr($(h) a)).trans
    (ΓSpecIso_hom_appLE_of_eq_fromSpec hV _ hjp _ a)

/-- In the chart of `V × T` the character `χ^m` is the monomial `m` of `Γ(V)[M]`. -/
private theorem ΓSpecIso_hom_appLE_torusChart_monomial {V : X.Opens} (hV : IsAffineOpen V)
    (j : Spec (.of (AddMonoidAlgebra Γ(X, V) M)) ⟶ pullback f (torusMap k M))
    (hjs : j ≫ pullback.snd f (torusMap k M) =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapRingHom M
        (Spec.preimage (hV.fromSpec ≫ f)).hom)))
    (hpre : ⊤ ≤ j ⁻¹ᵁ (pullback.fst f (torusMap k M) ⁻¹ᵁ V)) (m : M) :
    (Scheme.ΓSpecIso _).hom (j.appLE (pullback.fst f (torusMap k M) ⁻¹ᵁ V) ⊤ hpre
        ((pullback f (torusMap k M)).presheaf.map (homOfLE le_top).op (torusMonomial k M f m))) =
      AddMonoidAlgebra.single m 1 := by
  set p := pullback.fst f (torusMap k M) with hp
  have h5 : (pullback f (torusMap k M)).presheaf.map (homOfLE le_top).op ≫
      j.appLE (p ⁻¹ᵁ V) ⊤ hpre = j.appLE ⊤ ⊤ le_top := Scheme.Hom.map_appLE _ _ _
  have h6 : j.appLE (p ⁻¹ᵁ V) ⊤ hpre
      ((pullback f (torusMap k M)).presheaf.map (homOfLE le_top).op (torusMonomial k M f m)) =
        (j ≫ pullback.snd f (torusMap k M)).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.single m 1)) := by
    refine (congr($h5 (torusMonomial k M f m))).trans ?_
    rw [show (j.appLE ⊤ ⊤ le_top) = j.appTop from (Scheme.Hom.app_eq_appLE _).symm,
      Scheme.Hom.comp_appTop]
    rfl
  rw [h6, hjs]
  refine (congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom
    (AddMonoidAlgebra.mapRingHom M (Spec.preimage (hV.fromSpec ≫ f)).hom)))
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
        (AddMonoidAlgebra.single m 1)))).trans ?_
  rw [CommRingCat.comp_apply]
  rw [Iso.inv_hom_id_apply]
  exact (AddMonoidAlgebra.mapRingHom_single _ _ _).trans (by rw [map_one])

/-- **The chart of `V × T`**: the functions on the preimage of an affine open `V` are the group
ring `Γ(V)[M]`. -/
theorem exists_ringEquiv_torusChart {V : X.Opens} (hV : IsAffineOpen V) :
    ∃ e : AddMonoidAlgebra Γ(X, V) M ≃+*
        Γ(pullback f (torusMap k M), pullback.fst f (torusMap k M) ⁻¹ᵁ V),
      ∀ (a : Γ(X, V)) (m : M), e (AddMonoidAlgebra.single m a) =
        (pullback.fst f (torusMap k M)).app V a *
          (pullback f (torusMap k M)).presheaf.map (homOfLE le_top).op
            (torusMonomial k M f m) := by
  set p := pullback.fst f (torusMap k M) with hp
  obtain ⟨j, hj, hjp, hjs, hrange⟩ := exists_openImmersion_torusChart (M := M) f hV
  have htop : j ''ᵁ ⊤ = p ⁻¹ᵁ V := j.image_top_eq_opensRange.trans hrange
  have hpre : ⊤ ≤ j ⁻¹ᵁ (p ⁻¹ᵁ V) := fun y _ ↦ hrange ▸ ⟨y, rfl⟩
  let φ : Γ(pullback f (torusMap k M), p ⁻¹ᵁ V) ≅ .of (AddMonoidAlgebra Γ(X, V) M) :=
    (pullback f (torusMap k M)).presheaf.mapIso (eqToIso htop).op ≪≫ j.appIso ⊤ ≪≫
      Scheme.ΓSpecIso _
  have hφ : φ.hom = j.appLE (p ⁻¹ᵁ V) ⊤ hpre ≫ (Scheme.ΓSpecIso _).hom := by
    simp only [φ, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
      Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE_assoc]
  refine ⟨φ.commRingCatIsoToRingEquiv.symm, fun a m ↦ ?_⟩
  rw [RingEquiv.symm_apply_eq]
  change _ = φ.hom _
  have h3 := ΓSpecIso_hom_appLE_torusChart_app f hV j hjp hpre a
  have h4 := ΓSpecIso_hom_appLE_torusChart_monomial f hV j hjs hpre m
  rw [hφ, CommRingCat.comp_apply, map_mul, map_mul, h3, h4, AddMonoidAlgebra.single_mul_single,
    zero_add, mul_one]

section Characters

variable [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] [IsIntegral X]
  [IsNormal X] [IsLocallyNoetherian X] [IsIntegral (pullback f (torusMap k M))]

omit [IsIntegral (pullback f (torusMap k M))] [Module.Free ℤ M] [Module.Finite ℤ M]
  [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X] in
/-- A combination `∑ p^* b_m χ^m` of characters with coefficients regular on `V`, at the generic
point of `X × T`, is the germ of the function `∑ b_m χ^m` of `Γ(V)[M]`. -/
private theorem germ_chart_eq_sum {V : X.Opens}
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (e : AddMonoidAlgebra Γ(X, V) M ≃+*
      Γ(pullback f (torusMap k M), pullback.fst f (torusMap k M) ⁻¹ᵁ V))
    (he : ∀ (a : Γ(X, V)) (m : M), e (AddMonoidAlgebra.single m a) =
      (pullback.fst f (torusMap k M)).app V a *
        (pullback f (torusMap k M)).presheaf.map (homOfLE le_top).op (torusMonomial k M f m))
    (c : M →₀ X.GenericFunctions) (b : AddMonoidAlgebra Γ(X, V) M) (η : genericPoints X)
    (hηV : η.1 ∈ V) (hb : ∀ m, X.presheaf.germ V η.1 hηV (b.coeff m) = c m η)
    (ζ : genericPoints ↥(pullback f (torusMap k M)))
    (hζ : (ζ : ↥(pullback f (torusMap k M))) ∈ pullback.fst f (torusMap k M) ⁻¹ᵁ V) :
    (pullback f (torusMap k M)).presheaf.germ _ ζ.1 hζ (e b) =
      (c.sum fun m a ↦ (pullback.fst f (torusMap k M)).genericPullback hp a *
        torusCharacter f m) ζ := by
  classical
  have hterm (m : M) (a : Γ(X, V)) (v : X.GenericFunctions)
      (hv : X.presheaf.germ V η.1 hηV a = v η) :
      (pullback f (torusMap k M)).presheaf.germ _ ζ.1 hζ (e (AddMonoidAlgebra.single m a)) =
        (pullback.fst f (torusMap k M)).genericPullback hp v ζ * torusCharacter f m ζ := by
    rw [he, map_mul]
    congr 1
    · have h := germ_app_eq_genericPullback (pullback.fst f (torusMap k M)) hp v V a η hηV hv ζ
        ζ.1 hζ (specializes_refl _)
      rwa [TopCat.Presheaf.stalkSpecializes_refl] at h
    · exact (pullback f (torusMap k M)).presheaf.germ_res_apply _ _ _ _
  have hsupp : c.support ⊆ b.coeff.support := fun m hm ↦ by
    refine Finsupp.mem_support_iff.2 fun h0 ↦ Finsupp.mem_support_iff.1 hm ?_
    funext η'
    obtain rfl := genericPoints_subsingleton_of_irreducible η' η
    rw [← hb, h0, map_zero, Pi.zero_apply]
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single b]
  rw [Finsupp.sum, map_sum, map_sum, Finsupp.sum_of_support_subset c hsupp _ fun m _ ↦ by simp]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun m _ ↦ hterm m _ _ (hb m)

omit [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] [IsIntegral X] [IsNormal X]
  [IsLocallyNoetherian X] [IsIntegral (pullback f (torusMap k M))] in
/-- Finitely many rational functions are regular on a common affine open neighbourhood of the
generic point, contained in a given nonempty open. -/
private theorem exists_isAffineOpen_germ_eq (c : M →₀ X.GenericFunctions) (η : genericPoints X)
    (U : X.Opens) (hU : η.1 ∈ U) :
    ∃ V : X.Opens, IsAffineOpen V ∧ V ≤ U ∧ ∃ (hηV : η.1 ∈ V) (b : AddMonoidAlgebra Γ(X, V) M),
      ∀ m, X.presheaf.germ V η.1 hηV (b.coeff m) = c m η := by
  classical
  choose W hW a ha using fun m : M ↦ X.presheaf.exists_germ_eq (x := η.1) (c m η)
  set O : X.Opens := U ⊓ c.support.inf W with hO
  have hηO : η.1 ∈ O := by
    refine ⟨hU, ?_⟩
    refine Finset.inf_induction (p := fun O : X.Opens ↦ η.1 ∈ O) trivial
      (fun _ h₁ _ h₂ ↦ ⟨h₁, h₂⟩) fun m _ ↦ hW m
  obtain ⟨_, ⟨V, hV, rfl⟩, hηV, hVO⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hηO
    O.isOpen
  have hle (m : M) (hm : m ∈ c.support) : V ≤ W m :=
    hVO.trans (inf_le_right.trans (Finset.inf_le (f := W) hm))
  let b : M →₀ Γ(X, V) := Finsupp.onFinset c.support
    (fun m ↦ if h : m ∈ c.support then X.presheaf.map (homOfLE (hle m h)).op (a m) else 0)
    fun m hm ↦ by_contra fun h ↦ hm (dite_eq_right h)
  refine ⟨V, hV, hVO.trans inf_le_left, hηV, .ofCoeff b, fun m ↦ ?_⟩
  change X.presheaf.germ V η.1 hηV (if h : m ∈ c.support then
    X.presheaf.map (homOfLE (hle m h)).op (a m) else 0) = c m η
  split_ifs with h
  · rw [X.presheaf.germ_res_apply]
    exact ha m
  · rw [map_zero, Finsupp.notMem_support_iff.1 h, Pi.zero_apply]

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] [IsNormal X]
  [IsLocallyNoetherian X] in
/-- **The characters are linearly independent** over the rational functions of `X`. -/
theorem eq_zero_of_sum_genericPullback_mul_torusCharacter
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (c : M →₀ X.GenericFunctions)
    (h : (c.sum fun m a ↦ (pullback.fst f (torusMap k M)).genericPullback hp a *
      torusCharacter f m) = 0) : c = 0 := by
  let η : genericPoints X := ⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩
  obtain ⟨V, hV, -, hηV, b, hb⟩ := exists_isAffineOpen_germ_eq c η ⊤ trivial
  obtain ⟨e, he⟩ := exists_ringEquiv_torusChart (M := M) f hV
  let ζ : genericPoints ↥(pullback f (torusMap k M)) :=
    ⟨genericPoint _, Scheme.genericPoint_mem_genericPoints _⟩
  have hζ : (ζ : ↥(pullback f (torusMap k M))) ∈ pullback.fst f (torusMap k M) ⁻¹ᵁ V := by
    have h1 := hp.mapsTo ζ.2
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at h1
    change pullback.fst f (torusMap k M) ζ.1 ∈ V
    rw [h1]
    exact hηV
  have : Nonempty (pullback.fst f (torusMap k M) ⁻¹ᵁ V : (pullback f (torusMap k M)).Opens) :=
    ⟨⟨_, hζ⟩⟩
  have hb0 : e b = 0 := by
    refine germ_injective_of_isIntegral _ ζ.1 hζ ?_
    rw [germ_chart_eq_sum f hp e he c b η hηV hb ζ hζ, h, map_zero, Pi.zero_apply]
  have hb1 : b = 0 := e.injective (hb0.trans (map_zero e).symm)
  refine Finsupp.ext fun m ↦ ?_
  funext η'
  obtain rfl := genericPoints_subsingleton_of_irreducible η' η
  rw [← hb, hb1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero, Finsupp.zero_apply,
    Pi.zero_apply]

variable [IsNormal (pullback f (torusMap k M))]
  [IsLocallyNoetherian (pullback f (torusMap k M))]

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] [IsIntegral X]
  [IsIntegral (pullback f (torusMap k M))] in
/-- The order of the pullback of a local equation `h` of `E` is the coefficient of `pr^* E`. -/
private theorem orderAt_genericPullback_fst_eq {E : AlgebraicCycle X ℤ}
    (hreg : (pullback.fst f (torusMap k M)).IsRegular)
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M))) (h : X.GenericFunctionsˣ)
    (V : X.Opens) (hh : ∀ y ∈ V, E y = X.orderAt (h : X.GenericFunctions) y)
    (w : ↥(pullback f (torusMap k M))) (hw : pullback.fst f (torusMap k M) w ∈ V)
    (hw1 : coheight w = 1) :
    (pullback f (torusMap k M)).orderAt
        ((pullback.fst f (torusMap k M)).genericPullback hp h) w =
      (E.regularPullback hreg) w := by
  have := hreg.flat
  rw [AlgebraicCycle.regularPullback_apply]
  split_ifs with hc
  · rw [hreg.orderAt_genericPullback hp h hc.1 hc.2]
    exact (hh _ hw).symm
  · have h0 : coheight (pullback.fst f (torusMap k M) w) = 0 := Order.lt_one_iff.1
      (lt_of_le_of_ne (hw1 ▸ coheight_apply_le_of_flat (p := pullback.fst f (torusMap k M)) w)
        fun e' ↦ hc ⟨hw1, e'⟩)
    exact Scheme.orderAt_genericPullback_eq_zero_of_coheight_eq_zero hp
      (fun ζ ↦ Scheme.isUnit_iff_forall_ne_zero.1 h.isUnit ζ) h0

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] [IsIntegral X]
  [IsIntegral (pullback f (torusMap k M))] in
/-- A section of `pr^* E` times the pullback of a local equation of `E` on `V` is regular on
`V × T`. -/
private theorem exists_section_mul_genericPullback {E : AlgebraicCycle X ℤ}
    (hreg : (pullback.fst f (torusMap k M)).IsRegular)
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (ψ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hψ : IsDivisorSection (E.regularPullback hreg) ⊤
      (ψ : (pullback f (torusMap k M)).GenericFunctions))
    (h : X.GenericFunctionsˣ) (V : X.Opens)
    (hh : ∀ y ∈ V, E y = X.orderAt (h : X.GenericFunctions) y) :
    ∃ r : Γ(pullback f (torusMap k M), pullback.fst f (torusMap k M) ⁻¹ᵁ V),
      ∀ (ζ : genericPoints ↥(pullback f (torusMap k M)))
        (hζ : (ζ : ↥(pullback f (torusMap k M))) ∈ pullback.fst f (torusMap k M) ⁻¹ᵁ V),
        (pullback f (torusMap k M)).presheaf.germ _ ζ.1 hζ r =
          ((ψ : (pullback f (torusMap k M)).GenericFunctions) *
            (pullback.fst f (torusMap k M)).genericPullback hp h) ζ := by
  refine (Scheme.exists_section_iff_forall_orderAt_nonneg _ _).2 fun w hw hw1 ↦ ?_
  have h1 := orderAt_genericPullback_fst_eq f hreg hp h V hh w hw hw1
  have h2 := Scheme.orderAt_units_mul ψ
    (Units.map ((pullback.fst f (torusMap k M)).genericPullback hp).toMonoidHom h) w
  have h3 := hψ w trivial hw1 (Scheme.isUnit_iff_forall_ne_zero.1 ψ.isUnit _)
  change (pullback f (torusMap k M)).orderAt
    ((ψ : (pullback f (torusMap k M)).GenericFunctions) *
      (pullback.fst f (torusMap k M)).genericPullback hp h) w = _ at h2
  change (pullback f (torusMap k M)).orderAt
    (Units.map ((pullback.fst f (torusMap k M)).genericPullback hp).toMonoidHom h :
      (pullback f (torusMap k M)).GenericFunctionsˣ) w = _ at h1
  rw [h2, h1]
  exact h3

omit [IsIntegral (pullback f (torusMap k M))] [Module.Free ℤ M] [Module.Finite ℤ M]
  [LocallyOfFiniteType f] [IsNormal X] [IsLocallyNoetherian X]
  [IsNormal (pullback f (torusMap k M))] [IsLocallyNoetherian (pullback f (torusMap k M))] in
/-- A function regular on `V × T` is, at the generic point, a combination of characters with
coefficients regular on `V`. -/
private theorem exists_sum_genericPullback_eq_of_section
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    {V : X.Opens} (hV : IsAffineOpen V) (η : genericPoints X) (hηV : η.1 ∈ V)
    (θ : (pullback f (torusMap k M)).GenericFunctions)
    (r : Γ(pullback f (torusMap k M), pullback.fst f (torusMap k M) ⁻¹ᵁ V))
    (hr : ∀ (ζ : genericPoints ↥(pullback f (torusMap k M)))
      (hζ : (ζ : ↥(pullback f (torusMap k M))) ∈ pullback.fst f (torusMap k M) ⁻¹ᵁ V),
      (pullback f (torusMap k M)).presheaf.germ _ ζ.1 hζ r = θ ζ) :
    ∃ q : M →₀ X.GenericFunctions,
      (∀ m, ∃ a : Γ(X, V), ∀ (ζ : genericPoints X) (hζ : ζ.1 ∈ V),
        X.presheaf.germ V ζ.1 hζ a = q m ζ) ∧
      θ = q.sum fun m a ↦ (pullback.fst f (torusMap k M)).genericPullback hp a *
        torusCharacter f m := by
  classical
  obtain ⟨e, he⟩ := exists_ringEquiv_torusChart (M := M) f hV
  set b := e.symm r with hb
  have : Nonempty V := ⟨⟨_, hηV⟩⟩
  have hgen (ζ : genericPoints X) : ζ.1 ∈ V :=
    genericPoints_subsingleton_of_irreducible ζ η ▸ hηV
  let q : M →₀ X.GenericFunctions := Finsupp.onFinset b.coeff.support
    (fun m ζ ↦ X.presheaf.germ V ζ.1 (hgen ζ) (b.coeff m)) fun m hm ↦
      Finsupp.mem_support_iff.2 fun h0 ↦ hm (by
        funext ζ
        rw [h0, map_zero]
        rfl)
  refine ⟨q, fun m ↦ ⟨b.coeff m, fun ζ _ ↦ rfl⟩, ?_⟩
  funext ζ
  have hζ : (ζ : ↥(pullback f (torusMap k M))) ∈ pullback.fst f (torusMap k M) ⁻¹ᵁ V :=
    hgen ⟨_, hp.mapsTo ζ.2⟩
  rw [← hr ζ hζ, ← germ_chart_eq_sum f hp e he q b η hηV (fun m ↦ rfl) ζ hζ, hb,
    e.apply_symm_apply]

/-- If `a` is regular on `V` and `h` is a local equation of `E` on `V`, then `a h⁻¹` has poles
bounded by `E` on `V`. -/
private theorem zero_le_orderAt_mul_inv_add {E : AlgebraicCycle X ℤ} (h : X.GenericFunctionsˣ)
    (V : X.Opens) (hh : ∀ y ∈ V, E y = X.orderAt (h : X.GenericFunctions) y)
    (q : X.GenericFunctions)
    (hq : ∃ a : Γ(X, V), ∀ (ζ : genericPoints X) (hζ : ζ.1 ∈ V),
      X.presheaf.germ V ζ.1 hζ a = q ζ)
    (y : X) (hy : y ∈ V) (hy1 : coheight y = 1)
    (hne : (q * (↑h⁻¹ : X.GenericFunctions)) (X.componentGenericPoint y) ≠ 0) :
    0 ≤ X.orderAt (q * (↑h⁻¹ : X.GenericFunctions)) y + E y := by
  have hq' : 0 ≤ X.orderAt q y :=
    (Scheme.exists_section_iff_forall_orderAt_nonneg V q).1 hq y hy hy1
  have hq0 : ∀ ζ, q ζ ≠ 0 := fun ζ h0 ↦ hne (by
    rw [genericPoints_subsingleton_of_irreducible (X.componentGenericPoint y) ζ, Pi.mul_apply,
      h0, zero_mul])
  obtain ⟨u, hu⟩ := Scheme.isUnit_iff_forall_ne_zero.2 hq0
  have hinv := Scheme.orderAt_units_zpow h (-1) y
  rw [zpow_neg_one, neg_one_mul] at hinv
  rw [← hu, ← Units.val_mul, Scheme.orderAt_units_mul, hinv, hu, hh y hy]
  lia

omit [IsIntegral (pullback f (torusMap k M))] [Module.Free ℤ M] [Module.Finite ℤ M]
  [LocallyOfFiniteType f] in
/-- The weight decomposition of a section of `pr^* E` against one chart of `E`. -/
private theorem exists_sum_eq_of_chart {E : AlgebraicCycle X ℤ}
    (hreg : (pullback.fst f (torusMap k M)).IsRegular)
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (ψ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hψ : IsDivisorSection (E.regularPullback hreg) ⊤
      (ψ : (pullback f (torusMap k M)).GenericFunctions))
    (h : X.GenericFunctionsˣ) (V : X.Opens) (hV : IsAffineOpen V) (η : genericPoints X)
    (hηV : η.1 ∈ V) (hh : ∀ y ∈ V, E y = X.orderAt (h : X.GenericFunctions) y) :
    ∃ c : M →₀ X.GenericFunctions,
      ((ψ : (pullback f (torusMap k M)).GenericFunctions) =
          c.sum fun m a ↦ (pullback.fst f (torusMap k M)).genericPullback hp a *
        torusCharacter f m) ∧
      ∀ m, ∀ y ∈ V, coheight y = 1 → c m (X.componentGenericPoint y) ≠ 0 →
        0 ≤ X.orderAt (c m) y + E y := by
  obtain ⟨r, hr⟩ := exists_section_mul_genericPullback f hreg hp ψ hψ h V hh
  obtain ⟨q, hqsec, hsum⟩ := exists_sum_genericPullback_eq_of_section f hp hV η hηV _ r hr
  let c : M →₀ X.GenericFunctions := q.mapRange (· * (↑h⁻¹ : X.GenericFunctions)) (zero_mul _)
  have hcm (m : M) : c m = q m * (↑h⁻¹ : X.GenericFunctions) := Finsupp.mapRange_apply ..
  refine ⟨c, ?_, fun m y hy hy1 hne ↦ ?_⟩
  · have hinv : (pullback.fst f (torusMap k M)).genericPullback hp h *
        (pullback.fst f (torusMap k M)).genericPullback hp (↑h⁻¹ : X.GenericFunctions) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have : (ψ : (pullback f (torusMap k M)).GenericFunctions) =
        ((ψ : (pullback f (torusMap k M)).GenericFunctions) *
          (pullback.fst f (torusMap k M)).genericPullback hp h) *
        (pullback.fst f (torusMap k M)).genericPullback hp
          (↑h⁻¹ : X.GenericFunctions) := by
      rw [mul_assoc, hinv, mul_one]
    rw [this, hsum, Finsupp.sum_mapRange_index fun m ↦ by rw [map_zero, zero_mul], Finsupp.sum,
      Finsupp.sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [map_mul]; ring
  · rw [hcm] at hne ⊢
    exact zero_le_orderAt_mul_inv_add h V hh (q m) (hqsec m) y hy hy1 hne

omit [Module.Free ℤ M] [Module.Finite ℤ M] [LocallyOfFiniteType f] in
/-- **The weight decomposition**: a nonzero section of `pr^* E` over `X × T` is a finite sum
`∑ pr^* c_m χ^m` with sections `c_m` of `E`. -/
theorem exists_sum_genericPullback_mul_torusCharacter_eq {E : AlgebraicCycle X ℤ}
    (hE : ∀ x : X, ∃ (V : X.Opens) (h : X.GenericFunctionsˣ), x ∈ V ∧
      ∀ y ∈ V, E y = X.orderAt (h : X.GenericFunctions) y)
    (hreg : (pullback.fst f (torusMap k M)).IsRegular)
    (hp : IsMaximallyDominating (pullback.fst f (torusMap k M)))
    (ψ : (pullback f (torusMap k M)).GenericFunctionsˣ)
    (hψ : IsDivisorSection (E.regularPullback hreg) ⊤
      (ψ : (pullback f (torusMap k M)).GenericFunctions)) :
    ∃ c : M →₀ X.GenericFunctions,
      ((ψ : (pullback f (torusMap k M)).GenericFunctions) =
          c.sum fun m a ↦ (pullback.fst f (torusMap k M)).genericPullback hp a *
            torusCharacter f m) ∧
      ∀ m, IsDivisorSection E ⊤ (c m) := by
  let η : genericPoints X := ⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩
  -- an affine chart of `E` around any point
  have hchart (x : X) : ∃ (V : X.Opens) (h : X.GenericFunctionsˣ), IsAffineOpen V ∧ x ∈ V ∧
      η.1 ∈ V ∧ ∀ y ∈ V, E y = X.orderAt (h : X.GenericFunctions) y := by
    obtain ⟨V₀, h, hx, hh⟩ := hE x
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx V₀.isOpen
    exact ⟨V, h, hV, hxV, (genericPoint_specializes x).mem_open V.isOpen hxV,
      fun y hy ↦ hh y (hVV hy)⟩
  obtain ⟨V, h, hV, -, hηV, hh⟩ := hchart η.1
  obtain ⟨c, hc, -⟩ := exists_sum_eq_of_chart f hreg hp ψ hψ h V hV η hηV hh
  refine ⟨c, hc, fun m y _ hy1 hne ↦ ?_⟩
  obtain ⟨V', h', hV', hyV', hηV', hh'⟩ := hchart y
  obtain ⟨c', hc', hc'sec⟩ := exists_sum_eq_of_chart f hreg hp ψ hψ h' V' hV' η hηV' hh'
  have hcc : c - c' = 0 := by
    refine eq_zero_of_sum_genericPullback_mul_torusCharacter f hp _ ?_
    rw [Finsupp.sum_sub_index fun m a b ↦ by rw [map_sub, sub_mul], ← hc, ← hc', sub_self]
  obtain rfl : c = c' := sub_eq_zero.1 hcc
  exact hc'sec m y hyV' hy1 hne

end Characters

end AlgebraicGeometry
