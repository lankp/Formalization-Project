/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Divisors.GenericFunctions.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Basic
import SchemeTheory.Divisors.GenericFunctions.Sections

/-!
# Points of a birational modification and their local rings in the function field

Let `h : Y ⟶ W` be a birational morphism of normal schemes.  The local ring of `Y` at a point `y` is
a subring of the function field of the component of `W` that contains the image of `y`.  If `h` is
separated, then `y` is determined by its image in `W` and by this subring.  If `W` is separated, the
subring determines the image too.

## Main definitions

* `AlgebraicGeometry.localRingInFunctionField`: the local ring at `y` in the function field.

## Main results

* `AlgebraicGeometry.localRingInFunctionField_comp`: it is the same after a birational morphism
  which is an isomorphism on local rings.
* `AlgebraicGeometry.eq_of_localRing_eq`: a point is determined by its image and its local ring.
* `AlgebraicGeometry.apply_eq_of_localRing_eq`: over a separated scheme the local ring determines
  the image.
* `AlgebraicGeometry.strictTransform_eq_of_localRing_eq`: strict transforms of two prime divisors
  with the same image and the same local ring agree.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 01KZ.

## Tags

birational morphism, function field, strict transform, separated
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {W Y Y₁ Y₂ Z : Scheme.{u}}

/-- The local ring of `Y` at `y` inside the function field of the component of `W` that contains the
image of `y`: the elements of the local ring of `W` at the generic point `η` whose pullbacks to the
generic point of the component of `y` come from the local ring at `y`. -/
noncomputable def localRingInFunctionField (h : Y ⟶ W) (y : Y) {η : W}
    (hη : h (Y.componentGenericPoint y) = η) : Subring (W.presheaf.stalk η) :=
  (Y.presheaf.stalkSpecializes (Y.componentGenericPoint_specializes y)).hom.range.comap
    ((h.stalkMap (Y.componentGenericPoint y)).hom.comp
      (W.presheaf.stalkSpecializes (specializes_of_eq hη)).hom)

theorem mem_localRingInFunctionField_iff {h : Y ⟶ W} {y : Y} {η : W}
    {hη : h (Y.componentGenericPoint y) = η} {f : W.presheaf.stalk η} :
    f ∈ localRingInFunctionField h y hη ↔
      ∃ a, Y.presheaf.stalkSpecializes (Y.componentGenericPoint_specializes y) a =
        h.stalkMap _ (W.presheaf.stalkSpecializes (specializes_of_eq hη) f) :=
  Iff.rfl

/-- The local ring at `y` in the function field is computed at any generic point `ζ` which
specializes to `y`. -/
theorem mem_localRingInFunctionField_iff_of_specializes [IsLocallyNoetherian Y] [IsNormal Y]
    {h : Y ⟶ W} {y ζ : Y} {η : W} (hη : h (Y.componentGenericPoint y) = η)
    (hζ : ζ ∈ genericPoints Y) (hs : ζ ⤳ y) (hη' : h ζ = η) {f : W.presheaf.stalk η} :
    f ∈ localRingInFunctionField h y hη ↔ ∃ a, Y.presheaf.stalkSpecializes hs a =
      h.stalkMap ζ (W.presheaf.stalkSpecializes (specializes_of_eq hη') f) := by
  obtain rfl : ζ = Y.componentGenericPoint y :=
    congrArg Subtype.val (Scheme.eq_componentGenericPoint (η := ⟨ζ, hζ⟩) hs)
  exact mem_localRingInFunctionField_iff

/-- A birational morphism maps the generic point of the component of `z` to the generic point of the
component of the image of `z`. -/
theorem apply_componentGenericPoint [IsLocallyNoetherian Y] [IsNormal Y] {g : Z ⟶ Y}
    (hg : IsBirational g) (z : Z) :
    g (Z.componentGenericPoint z) = Y.componentGenericPoint (g z) :=
  congrArg Subtype.val (Scheme.eq_componentGenericPoint
    (η := ⟨_, hg.bijOn.mapsTo (Z.componentGenericPoint z).2⟩)
    ((Z.componentGenericPoint_specializes z).map g.continuous))

/-- If `s` is an injective ring homomorphism, `t` a bijective one with the same target, and the
subring `R` is the preimage under `t` of the range of `s`, then `R` is isomorphic to the source of
`s`. -/
private theorem exists_ringEquiv_of_mem_iff {A K L : Type*} [CommRing A] [CommRing K] [CommRing L]
    {s : A →+* L} (hs : Function.Injective s) {t : K →+* L} (ht : Function.Bijective t)
    {R : Subring K} (hR : ∀ x, x ∈ R ↔ ∃ a, s a = t x) : ∃ φ : A ≃+* R, ∀ a, t (φ a) = s a := by
  let e := RingEquiv.ofBijective t ht
  have he (a : A) : t (e.symm (s a)) = s a := e.apply_symm_apply (s a)
  refine ⟨.ofBijective ((e.symm.toRingHom.comp s).codRestrict R
    fun a ↦ (hR _).2 ⟨a, (he a).symm⟩) ⟨fun a b hab ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩, he⟩
  · exact hs (e.symm.injective (congrArg Subtype.val hab))
  · obtain ⟨a, ha⟩ := (hR x).1 hx
    exact ⟨a, Subtype.ext (e.symm_apply_eq.2 ha)⟩

/-- The spectrum of an injective ring homomorphism is dominant. -/
private theorem isDominant_specMap {R K : CommRingCat.{u}} {i : R ⟶ K}
    (hi : Function.Injective i) : IsDominant (Spec.map i) :=
  ⟨PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical i.hom |>.2 (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 hi]; exact bot_le)⟩

/-- The morphism from the spectrum of the local ring at a generic point `ζ` to the spectrum of the
local ring at its image `η`. -/
private noncomputable abbrev specGeneric (h : Y ⟶ W) (ζ : Y) {η : W} (hη : h ζ = η) :
    Spec (Y.presheaf.stalk ζ) ⟶ Spec (W.presheaf.stalk η) :=
  Spec.map (W.presheaf.stalkSpecializes (specializes_of_eq hη) ≫ h.stalkMap ζ)

private theorem isIso_stalkSpecializes_stalkMap {h : Y ⟶ W} (hh : IsBirational h) {ζ : Y}
    (hζ : ζ ∈ genericPoints Y) {η : W} (hη : h ζ = η) :
    IsIso (W.presheaf.stalkSpecializes (specializes_of_eq hη) ≫ h.stalkMap ζ) := by
  subst hη
  rw [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  exact hh.2 _ hζ

private theorem specGeneric_fromSpecStalk (h : Y ⟶ W) (ζ : Y) {η : W} (hη : h ζ = η) :
    specGeneric h ζ hη ≫ W.fromSpecStalk η = Y.fromSpecStalk ζ ≫ h := by
  subst hη
  rw [specGeneric, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- The closed point of the spectrum of a local ring, as a point of the scheme. -/
private def specClosedPoint (R : CommRingCat.{u}) [IsLocalRing R] : Spec R :=
  IsLocalRing.closedPoint R

/-- A local homomorphism from the local ring at `y` to `R` maps the closed point to `y`. -/
private theorem specMap_fromSpecStalk_closedPoint {R : CommRingCat.{u}} [IsLocalRing R] {y : Y}
    (i : Y.presheaf.stalk y ⟶ R) [IsLocalHom i.hom] :
    (Spec.map i ≫ Y.fromSpecStalk y) (specClosedPoint R) = y := by
  have hi : Spec.map i (specClosedPoint R) = specClosedPoint (Y.presheaf.stalk y) :=
    Spec_closedPoint
  rw [Scheme.Hom.comp_apply, hi]
  exact Scheme.fromSpecStalk_closedPoint

/-- If the subring `R` of a function field is the local ring at `y`, then its spectrum maps to `Y`:
the closed point goes to `y`, and the spectrum of the function field to the generic point. -/
private theorem exists_spec_hom [IsNormal Y] {h : Y ⟶ W} (hh : IsBirational h) {y : Y} {η : W}
    (hη : h (Y.componentGenericPoint y) = η) {R : Subring (W.presheaf.stalk η)}
    (hR : localRingInFunctionField h y hη = R) :
    ∃ (_ : IsLocalRing (CommRingCat.of R)) (c : Spec (.of R) ⟶ Y),
      c (specClosedPoint (.of R)) = y ∧
      specGeneric h (Y.componentGenericPoint y) hη ≫ Spec.map (CommRingCat.ofHom R.subtype) ≫ c =
        Y.fromSpecStalk (Y.componentGenericPoint y) := by
  have := isIso_stalkSpecializes_stalkMap hh (Y.componentGenericPoint y).2 hη
  obtain ⟨φ, hφ⟩ := exists_ringEquiv_of_mem_iff
    (Scheme.injective_stalkSpecializes_of_mem_genericPoints (Y.componentGenericPoint y).2
      (Y.componentGenericPoint_specializes y)) (ConcreteCategory.bijective_of_isIso
        (W.presheaf.stalkSpecializes (specializes_of_eq hη) ≫ h.stalkMap _)) (R := R)
    (fun x ↦ by rw [← hR]; exact mem_localRingInFunctionField_iff)
  have hl : IsLocalRing (CommRingCat.of R) := φ.isLocalRing
  let i : Y.presheaf.stalk y ⟶ .of R := φ.toCommRingCatIso.hom
  have : IsLocalHom i.hom := isLocalHom_of_isIso i
  refine ⟨hl, Spec.map i ≫ Y.fromSpecStalk y, ?_, ?_⟩
  · exact specMap_fromSpecStalk_closedPoint i
  · rw [← Y.SpecMap_stalkSpecializes_fromSpecStalk (Y.componentGenericPoint_specializes y)]
    have hs : i ≫ CommRingCat.ofHom R.subtype ≫
        W.presheaf.stalkSpecializes (specializes_of_eq hη) ≫ h.stalkMap _ =
          Y.presheaf.stalkSpecializes (Y.componentGenericPoint_specializes y) :=
      CommRingCat.hom_ext (RingHom.ext fun a ↦ hφ a)
    simp only [← hs, specGeneric, Spec.map_comp, Category.assoc]
    rfl

/-- The image under `h` of a morphism as in `exists_spec_hom` is the morphism of the generic point
of `W`. -/
private theorem specMap_comp_eq {h : Y ⟶ W} (hh : IsBirational h) {ζ : Y}
    (hζ : ζ ∈ genericPoints Y) {η : W} (hη : h ζ = η) {d : Spec (W.presheaf.stalk η) ⟶ Y}
    (hd : specGeneric h ζ hη ≫ d = Y.fromSpecStalk ζ) : d ≫ h = W.fromSpecStalk η := by
  have := isIso_stalkSpecializes_stalkMap hh hζ hη
  rw [← cancel_epi (specGeneric h ζ hη), reassoc_of% hd, specGeneric_fromSpecStalk]

/-- Two morphisms as in `exists_spec_hom` agree on the spectrum of the function field. -/
private theorem eq_of_specGeneric_comp_eq {h : Y ⟶ W} (hh : IsBirational h) {ζ₁ ζ₂ : Y}
    (hζ₁ : ζ₁ ∈ genericPoints Y) (hζ₂ : ζ₂ ∈ genericPoints Y) {η : W} (hη₁ : h ζ₁ = η)
    (hη₂ : h ζ₂ = η) {d₁ d₂ : Spec (W.presheaf.stalk η) ⟶ Y}
    (hd₁ : specGeneric h ζ₁ hη₁ ≫ d₁ = Y.fromSpecStalk ζ₁)
    (hd₂ : specGeneric h ζ₂ hη₂ ≫ d₂ = Y.fromSpecStalk ζ₂) : d₁ = d₂ := by
  obtain rfl := hh.bijOn.injOn hζ₁ hζ₂ (hη₁.trans hη₂.symm)
  have := isIso_stalkSpecializes_stalkMap hh hζ₁ hη₁
  rw [← cancel_epi (specGeneric h ζ₁ hη₁), hd₁, hd₂]

/-- Two morphisms from the spectrum of a local domain `R` which agree at the closed point and on the
spectrum of a ring that contains `R` are equal. -/
private theorem ext_of_specMap_comp_eq_of_apply_closedPoint_eq {R K : CommRingCat.{u}} [IsDomain R]
    [IsLocalRing R] {i : R ⟶ K} (hi : Function.Injective i) {f g : Spec R ⟶ W}
    (hfg : f (specClosedPoint R) = g (specClosedPoint R))
    (h : Spec.map i ≫ f = Spec.map i ≫ g) : f = g := by
  have := isDominant_specMap hi
  obtain ⟨w, hw⟩ : ∃ w, w = g (specClosedPoint R) := ⟨_, rfl⟩
  obtain ⟨f', rfl⟩ : ∃ f', f = f' ≫ W.fromSpecStalk w := by
    subst hw
    rw [← hfg]
    exact ⟨_, (Scheme.Spec_stalkClosedPointTo_fromSpecStalk f).symm⟩
  obtain ⟨g', rfl⟩ : ∃ g', g = g' ≫ W.fromSpecStalk w := by
    subst hw
    exact ⟨_, (Scheme.Spec_stalkClosedPointTo_fromSpecStalk g).symm⟩
  rw [ext_of_isDominant (f := f') (g := g') (Spec.map i)
    ((cancel_mono (W.fromSpecStalk w)).1 (by simpa only [Category.assoc] using h))]

variable [IsNormal Y] [IsNormal Y₁] [IsNormal Y₂]

/-- **Lemma 9.13 (1)** (`lem:vanishing-discrepancies`), the last claim: if `W` is separated, two
points with the same local ring inside the function field have the same image.

Source statement: "If $W$ is separated, then the condition on the image is automatic."

The condition that both points lie over the same component of `W` is the common generic point `η`;
the subring of the stalk at `η` is the local ring inside the function field. -/
@[paper Lan26m "lem:vanishing-discrepancies" "(1, separated base)"]
theorem apply_eq_of_localRing_eq [IsNormal W] [W.IsSeparated] (h₁ : Y₁ ⟶ W) (h₂ : Y₂ ⟶ W)
    (hh₁ : IsBirational h₁) (hh₂ : IsBirational h₂) {y₁ : Y₁} {y₂ : Y₂} {η : W}
    (hη₁ : h₁ (Y₁.componentGenericPoint y₁) = η) (hη₂ : h₂ (Y₂.componentGenericPoint y₂) = η)
    (hR : localRingInFunctionField h₁ y₁ hη₁ = localRingInFunctionField h₂ y₂ hη₂) :
    h₁ y₁ = h₂ y₂ := by
  obtain ⟨R, hR₂⟩ : ∃ R, localRingInFunctionField h₂ y₂ hη₂ = R := ⟨_, rfl⟩
  obtain ⟨_, c₁, hc₁, hs₁⟩ := exists_spec_hom hh₁ hη₁ (hR.trans hR₂)
  obtain ⟨_, c₂, hc₂, hs₂⟩ := exists_spec_hom hh₂ hη₂ hR₂
  have : IsDomain (CommRingCat.of R) := inferInstanceAs (IsDomain R)
  have := isDominant_specMap (i := CommRingCat.ofHom R.subtype) Subtype.val_injective
  have h := (specMap_comp_eq hh₁ (Subtype.prop _) hη₁ hs₁).trans
    (specMap_comp_eq hh₂ (Subtype.prop _) hη₂ hs₂).symm
  simp only [Category.assoc] at h
  rw [← hc₁, ← hc₂, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
    ext_of_isDominant (Spec.map (CommRingCat.ofHom R.subtype)) h]

/-- **Lemma 9.13 (1)** (`lem:vanishing-discrepancies`), a step of the proof: if `h` is separated, a
point `y` is determined by its image in `W` and by its local ring inside the function field.

Source statement: "Since $Y_3$ is separated over $W$ and $\mathcal{O}_{Y_3,\xi_1}$ is a discrete
valuation ring, the two morphisms are equal […].  Hence, $\xi_1 = \xi_2$."

Here the local rings are normal domains, not only discrete valuation rings. -/
theorem eq_of_localRing_eq [IsNormal W] (h : Y ⟶ W) [IsSeparated h] (hh : IsBirational h)
    {y₁ y₂ : Y} (hy : h y₁ = h y₂) {η : W} (hη₁ : h (Y.componentGenericPoint y₁) = η)
    (hη₂ : h (Y.componentGenericPoint y₂) = η)
    (hR : localRingInFunctionField h y₁ hη₁ = localRingInFunctionField h y₂ hη₂) : y₁ = y₂ := by
  obtain ⟨R, hR₂⟩ : ∃ R, localRingInFunctionField h y₂ hη₂ = R := ⟨_, rfl⟩
  obtain ⟨_, c₁, hc₁, hs₁⟩ := exists_spec_hom hh hη₁ (hR.trans hR₂)
  obtain ⟨_, c₂, hc₂, hs₂⟩ := exists_spec_hom hh hη₂ hR₂
  have : IsDomain (CommRingCat.of R) := inferInstanceAs (IsDomain R)
  have hi : Function.Injective (CommRingCat.ofHom R.subtype) := Subtype.val_injective
  have := isDominant_specMap hi
  have e := (specMap_comp_eq hh (Subtype.prop _) hη₁ hs₁).trans
    (specMap_comp_eq hh (Subtype.prop _) hη₂ hs₂).symm
  simp only [Category.assoc] at e
  have hc : c₁ = c₂ := by
    refine ext_of_isDominant_of_isSeparated h
      (ext_of_specMap_comp_eq_of_apply_closedPoint_eq hi ?_ e)
      (Spec.map (CommRingCat.ofHom R.subtype)) ?_
    · rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hc₁, hc₂, hy]
    · exact eq_of_specGeneric_comp_eq hh (Subtype.prop _) (Subtype.prop _) hη₁ hη₂ hs₁ hs₂
  rw [← hc₁, ← hc₂, hc]

/-- **Lemma 9.13 (1)** (`lem:vanishing-discrepancies`), a step of the proof: let `g : Z ⟶ Y` be
birational, and let `z` be a point at which `g` induces an isomorphism of local rings.  Then `z` and
its image in `Y` have the same local ring inside the function field. -/
theorem localRingInFunctionField_comp [IsLocallyNoetherian Y] {g : Z ⟶ Y} {h : Y ⟶ W}
    {k : Z ⟶ W} (hk : g ≫ h = k) (hg : IsBirational g) (z : Z) [IsIso (g.stalkMap z)] {η : W}
    (hη : h (Y.componentGenericPoint (g z)) = η) (hη' : k (Z.componentGenericPoint z) = η) :
    localRingInFunctionField k z hη' = localRingInFunctionField h (g z) hη := by
  subst hk
  have hz := Z.componentGenericPoint_specializes z
  have := hg.2 _ (Z.componentGenericPoint z).2
  have hj := (ConcreteCategory.bijective_of_isIso (g.stalkMap (Z.componentGenericPoint z))).1
  ext x
  rw [mem_localRingInFunctionField_iff, mem_localRingInFunctionField_iff_of_specializes hη
    (hg.bijOn.mapsTo (Z.componentGenericPoint z).2) (hz.map g.continuous) hη',
    (ConcreteCategory.bijective_of_isIso (g.stalkMap z)).2.exists]
  refine exists_congr fun b ↦ ?_
  rw [← Scheme.Hom.stalkSpecializes_stalkMap_apply, Scheme.Hom.stalkMap_comp]
  exact hj.eq_iff

/-- **Lemma 9.13 (1)** (`lem:vanishing-discrepancies`), a step of the proof: let `Y₁` and `Y₂` be
proper and birational over `W`, and let `Z` dominate both.  If two prime divisors of `Y₁` and `Y₂`,
given by their generic points `y₁` and `y₂`, have the same image in `W` and the same local ring
inside the function field, then their strict transforms on `Z` agree. -/
theorem strictTransform_eq_of_localRing_eq [IsNoetherian Y₁] [IsNoetherian Y₂] [IsNormal W]
    [IsNormal Z] {g₁ : Z ⟶ Y₁} {g₂ : Z ⟶ Y₂} [IsProper g₁] [IsProper g₂] (hg₁ : IsBirational g₁)
    (hg₂ : IsBirational g₂) {h₁ : Y₁ ⟶ W} {h₂ : Y₂ ⟶ W} [IsSeparated h₁] (hh₁ : IsBirational h₁)
    (hgh : g₁ ≫ h₁ = g₂ ≫ h₂) {y₁ : Y₁} {y₂ : Y₂} (hy₁ : coheight y₁ = 1) (hy₂ : coheight y₂ = 1)
    (hy : h₁ y₁ = h₂ y₂) {η : W} (hη₁ : h₁ (Y₁.componentGenericPoint y₁) = η)
    (hη₂ : h₂ (Y₂.componentGenericPoint y₂) = η)
    (hR : localRingInFunctionField h₁ y₁ hη₁ = localRingInFunctionField h₂ y₂ hη₂) :
    strictTransform g₁ hg₁ hy₁ = strictTransform g₂ hg₂ hy₂ := by
  obtain ⟨z₁, hz₁⟩ : ∃ z, z = strictTransform g₁ hg₁ hy₁ := ⟨_, rfl⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z, z = strictTransform g₂ hg₂ hy₂ := ⟨_, rfl⟩
  have : IsIso (g₁.stalkMap z₁) := hz₁ ▸ isIso_stalkMap_strictTransform g₁ hg₁ hy₁
  have : IsIso (g₂.stalkMap z₂) := hz₂ ▸ isIso_stalkMap_strictTransform g₂ hg₂ hy₂
  rw [← hz₁, ← hz₂]
  obtain rfl : g₁ z₁ = y₁ := hz₁ ▸ apply_strictTransform g₁ hg₁ hy₁
  obtain rfl : g₂ z₂ = y₂ := hz₂ ▸ apply_strictTransform g₂ hg₂ hy₂
  have e₁ : (g₁ ≫ h₁) (Z.componentGenericPoint z₁) = η := by
    rw [Scheme.Hom.comp_apply, apply_componentGenericPoint hg₁, hη₁]
  have e₂ : (g₁ ≫ h₁) (Z.componentGenericPoint z₂) = η := by
    rw [hgh, Scheme.Hom.comp_apply, apply_componentGenericPoint hg₂, hη₂]
  refine eq_of_localRing_eq (g₁ ≫ h₁) (hg₁.comp hh₁) ?_ e₁ e₂ ?_
  · nth_rw 2 [hgh]
    simpa only [Scheme.Hom.comp_apply] using hy
  · rw [localRingInFunctionField_comp rfl hg₁ z₁ hη₁, hR,
      localRingInFunctionField_comp hgh.symm hg₂ z₂ hη₂]

end AlgebraicGeometry
