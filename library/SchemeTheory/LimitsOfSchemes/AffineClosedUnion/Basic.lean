/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineClosedUnion/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Logic.Equiv.PartialEquiv
public import SchemeTheory.MoreOnMorphisms.Pushout.ClosedImmersionIntegral
public import SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout

/-!
# Gluing a reduced scheme out of two affine closed subschemes

Let `X` be a reduced scheme which is set theoretically the union of two closed subschemes `Z₁` and
`Z₂`.

## Main results

* `DCAG.AffineClosedUnion.isPullback_quotientMk`: for `I ⊓ J = ⊥` the square of quotient maps
  `A → A ⧸ J`, `A → A ⧸ I` over `A ⧸ (I + J)` is cartesian in `CommRingCat`.
* `DCAG.AffineClosedUnion.isPushout_specMap_quotientMk`: `Spec A` is the pushout of
  `Spec (A ⧸ I) ← Spec (A ⧸ (I + J)) → Spec (A ⧸ J)` in the category of all schemes.
* `DCAG.AffineClosedUnion.ker_inf_ker_eq_bot`: the ideal sheaves of `Z₁` and `Z₂`
  intersect in zero.
* `DCAG.AffineClosedUnion.isPushout_affineModel`: the affine model
  `DCAG.Pushout.affineModel` is the pushout of a span of affine schemes.

## References

* [Stacks Project, Tag 09NW](https://stacks.math.columbia.edu/tag/09NW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.AffineClosedUnion

section Ring

variable {A : Type u} [CommRing A] (I J : Ideal A)

/-- The comparison map from `A` to the fibre product `A ⧸ J ×_{A ⧸ (I + J)} A ⧸ I` of the two
quotients over their common further quotient. -/
def quotientFibreProductHom :
    A →+* ↥((Ideal.Quotient.factor (le_sup_right : J ≤ I ⊔ J)).pullback
      (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ J))) where
  toFun a := ⟨(Ideal.Quotient.mk J a, Ideal.Quotient.mk I a), by
    simp [Ideal.Quotient.factor_mk]⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

/-- The comparison map to the fibre product of the two quotients is injective if the two ideals meet
in zero. -/
theorem injective_quotientFibreProductHom (h : I ⊓ J = ⊥) :
    Function.Injective (quotientFibreProductHom I J) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : Ideal.Quotient.mk J a = 0 := congrArg (fun p ↦ p.1.1) ha
  have h2 : Ideal.Quotient.mk I a = 0 := congrArg (fun p ↦ p.1.2) ha
  have : a ∈ I ⊓ J :=
    ⟨Ideal.Quotient.eq_zero_iff_mem.mp h2, Ideal.Quotient.eq_zero_iff_mem.mp h1⟩
  simpa [h] using this

/-- The comparison map to the fibre product of the two quotients is surjective. -/
theorem surjective_quotientFibreProductHom :
    Function.Surjective (quotientFibreProductHom I J) := by
  rintro ⟨⟨x, y⟩, hxy⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) y
  rw [DCAG.Pushout.mem_pullback_iff] at hxy
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hxy
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp hxy
  refine ⟨b - j, Subtype.ext (Prod.ext ?_ ?_)⟩
  · change Ideal.Quotient.mk J (b - j) = Ideal.Quotient.mk J b
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    simpa using (Ideal.neg_mem_iff _).mpr hj
  · change Ideal.Quotient.mk I (b - j) = Ideal.Quotient.mk I a
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have hba : b - j - a = i := by linear_combination -hij
    rw [hba]; exact hi

/-- For ideals meeting in zero, `A` is isomorphic to the fibre product
`A ⧸ J ×_{A ⧸ (I + J)} A ⧸ I`. -/
noncomputable def quotientFibreProductIso (h : I ⊓ J = ⊥) :
    CommRingCat.of A ≅ CommRingCat.of
      ↥((Ideal.Quotient.factor (le_sup_right : J ≤ I ⊔ J)).pullback
        (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ J))) :=
  (RingEquiv.ofBijective (quotientFibreProductHom I J)
    ⟨injective_quotientFibreProductHom I J h,
      surjective_quotientFibreProductHom I J⟩).toCommRingCatIso

/-- For ideals meeting in zero, the square of quotient maps `A → A ⧸ J` and `A → A ⧸ I` over
`A ⧸ (I + J)` is cartesian in `CommRingCat`. -/
theorem isPullback_quotientMk (h : I ⊓ J = ⊥) :
    IsPullback (CommRingCat.ofHom (Ideal.Quotient.mk J))
      (CommRingCat.ofHom (Ideal.Quotient.mk I))
      (CommRingCat.ofHom (Ideal.Quotient.factor (le_sup_right : J ≤ I ⊔ J)))
      (CommRingCat.ofHom (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ J))) := by
  refine (DCAG.Pushout.isPullback_ofHom_pullback _ _).of_iso'
    (quotientFibreProductIso I J h) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · ext a; rfl
  · ext a; rfl
  · simp
  · simp

/-- For ideals meeting in zero, `Spec A` is the pushout of
`Spec (A ⧸ I) ← Spec (A ⧸ (I + J)) → Spec (A ⧸ J)` in the category of schemes. -/
theorem isPushout_specMap_quotientMk (h : I ⊓ J = ⊥) :
    IsPushout (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.factor (le_sup_left : I ≤ I ⊔ J))))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor (le_sup_right : J ≤ I ⊔ J))))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
  DCAG.Pushout.isPushout_spec_map_of_isPullback_of_surjective _ _ _ _
    (isPullback_quotientMk I J h) (Ideal.Quotient.factor_surjective (le_sup_left : I ≤ I ⊔ J))

end Ring

section SchemeLevel

variable {X Z₁ Z₂ : Scheme.{u}}

/-- The support of the kernel of a closed immersion is its range. -/
theorem support_ker_eq_range (i : Z₁ ⟶ X) [IsClosedImmersion i] :
    (i.ker.support : Set X) = Set.range i.base := by
  rw [Scheme.Hom.support_ker]
  exact i.isClosedEmbedding.isClosed_range.closure_eq

/-- On a reduced scheme, two closed immersions whose ranges cover have kernels meeting in zero
(compare [Stacks, Tag 09NW]). -/
theorem ker_inf_ker_eq_bot [IsReduced X] (i₁ : Z₁ ⟶ X) (i₂ : Z₂ ⟶ X)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (hcov : Set.range i₁.base ∪ Set.range i₂.base = Set.univ) :
    i₁.ker ⊓ i₂.ker = ⊥ := by
  rw [← Scheme.IdealSheafData.support_eq_top_iff]
  refine le_antisymm le_top ?_
  rw [← SetLike.coe_subset_coe]
  intro x _
  rcases (hcov ▸ Set.mem_univ x) with h | h
  · exact (Scheme.IdealSheafData.support_antitone inf_le_left) ((support_ker_eq_range i₁).ge h)
  · exact (Scheme.IdealSheafData.support_antitone inf_le_right) ((support_ker_eq_range i₂).ge h)

/-- For a span of affine schemes whose first leg is a closed immersion, the affine model
`DCAG.Pushout.affineModel` is the pushout in the category of schemes (compare
[Stacks, Tag 0ET0]). -/
theorem isPushout_affineModel {W : Scheme.{u}} (i : W ⟶ Z₁) (j : W ⟶ Z₂)
    [IsAffine Z₁] [IsAffine Z₂] [IsAffine W] [IsClosedImmersion i] :
    IsPushout i j (DCAG.Pushout.affineModelInl i j) (DCAG.Pushout.affineModelInr i j) := by
  have H := DCAG.Pushout.isPushout_spec_map_of_isPullback_of_surjective
    i.appTop j.appTop (CommRingCat.ofHom (j.appTop.hom.pullbackFst i.appTop.hom))
    (CommRingCat.ofHom (j.appTop.hom.pullbackSnd i.appTop.hom))
    (DCAG.Pushout.isPullback_ofHom_pullback j.appTop.hom i.appTop.hom)
    (DCAG.Pushout.surjective_appTop_of_isClosedImmersion i)
  refine H.of_iso' W.isoSpec Z₁.isoSpec Z₂.isoSpec (Iso.refl _)
    (Scheme.isoSpec_hom_naturality i) (Scheme.isoSpec_hom_naturality j) ?_ ?_
  · simp [DCAG.Pushout.affineModelInl]
  · simp [DCAG.Pushout.affineModelInr]

end SchemeLevel

end DCAG.AffineClosedUnion
