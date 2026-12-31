/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/RefinedValuativeCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements, proofs and
docstrings revised.
-/
module

public import Mathlib.Algebra.MvPolynomial.Cardinal
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ChartValuativeExtension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RefinedValuativeCriterion.SiteObjectSpecMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas

/-!
# Flat charts at the generic point of a valuative square

A morphism from the spectrum of a field `K` to an algebraic space lifts, after an extension `K₀` of
`K`, to a flat morphism from the spectrum of a ring which maps onto `K₀`: a polynomial ring over a
local ring of an étale chart.

## Main results

* `AlgebraicGeometry.Space.exists_lift_etale_chart_of_field`: the lift to an étale chart.
* `AlgebraicGeometry.Space.exists_flat_factorization_of_field`: a morphism from the spectrum of a
  field to a scheme factors through a flat morphism from the spectrum of a ring which maps onto
  the field.
* `AlgebraicGeometry.Space.exists_dominatingExtension_flat_chart`: the bottom edge of a valuative
  square factors through a flat morphism from the spectrum of a ring, after a dominating extension.
* `AlgebraicGeometry.Space.exists_flat_chart_of_valuativeSquare`: a flat chart of the source of a
  morphism `f` at the generic point of a valuative square for `f`, over a flat chart of the target.

## References

* [Stacks Project, Tag 089G](https://stacks.math.columbia.edu/tag/089G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits IsLocalRing Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A morphism from the spectrum of a field `K` to an algebraic space `F` lifts to an étale chart
after an extension of `K`. -/
theorem exists_lift_etale_chart_of_field {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {K : Type u} [Field K] {hK : B.Contains (Spec (.of K))}
    {b : Spec (.of K) ⟶ S} (x : yoneda.obj (siteObject B S hS hK b) ⟶ F) :
    ∃ (W : BigFppfOver B S hS) (a : yoneda.obj W ⟶ F) (K₀ : Type u) (_ : Field K₀)
      (hK₀ : B.Contains (Spec (.of K₀))) (b₀ : Spec (.of K₀) ⟶ S) (k : K →+* K₀)
      (hk : b₀ = Spec.map (CommRingCat.ofHom k) ≫ b) (t : siteObject B S hS hK₀ b₀ ⟶ W),
      IsEtale B S hS a ∧
      yoneda.map (siteObjectSpecMap (hA' := hK₀) k hk) ≫ x = yoneda.map t ≫ a := by
  obtain ⟨W, a, ha, haEtale⟩ := hF.exists_atlas
  let p : FieldValuedPoint B S hS F :=
    { carrier := K, contained := hK, toBase := b, value := yonedaEquiv x }
  obtain ⟨z, hz⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS F hF W a).1 ha
    (p.class B S hS F)
  obtain ⟨p₀, rfl⟩ := Quot.exists_rep z
  obtain ⟨r, ⟨t, ht⟩, ⟨m, hm⟩⟩ := (FieldValuedPoint.class_eq_class_iff B S hS F _ p).1 hz
  obtain ⟨k, hk, rfl⟩ := exists_eq_siteObjectSpecMap m
  refine ⟨W, a, r.carrier, _, r.contained, r.toBase, k, hk, t ≫ p₀.value,
    (isEtale_iff_presheaf_of_yoneda B S hS a).2 haEtale, yonedaEquiv.injective ?_⟩
  refine (yonedaEquiv_naturality x _).symm.trans (hm.trans (ht.symm.trans ?_))
  exact (NatTrans.naturality_apply a t.op p₀.value).symm.trans
    ((yonedaEquiv_comp _ a).trans (congrArg (a.app _) (yonedaEquiv_yoneda_map _))).symm

/-- The spectrum of the polynomial ring over a ring `A` in the elements of a ring `K` lies in the
site, if those of `A` and `K` do. -/
theorem contains_spec_mvPolynomial {A K : Type u} [CommRing A] [CommRing K]
    (hA : B.Contains (Spec (.of A))) (hK : B.Contains (Spec (.of K))) :
    B.Contains (Spec (.of (MvPolynomial K A))) := by
  have hA' : max Cardinal.aleph0 (Cardinal.mk A) < B.cutoff := (Scheme.size_Spec _).symm.trans_lt hA
  have hK' : max Cardinal.aleph0 (Cardinal.mk K) < B.cutoff := (Scheme.size_Spec _).symm.trans_lt hK
  refine (Scheme.size_Spec _).trans_lt (max_lt B.aleph0_lt_cutoff ?_)
  refine (MvPolynomial.cardinalMk_le_max (σ := K) (R := A)).trans_lt ?_
  exact max_lt (max_lt ((le_max_right _ _).trans_lt hA') ((le_max_right _ _).trans_lt hK'))
    B.aleph0_lt_cutoff

/-- A morphism from the spectrum of a local ring `R` to a scheme `W` of the site factors through the
spectrum of a local ring of `W`, which is flat over `W`. -/
theorem exists_flat_factorization_of_isLocalRing {W : BigFppfOver B S hS} {R : Type u} [CommRing R]
    [IsLocalRing R] {hR : B.Contains (Spec (.of R))} {b : Spec (.of R) ⟶ S}
    (t : siteObject B S hS hR b ⟶ W) :
    ∃ (A : Type u) (_ : CommRing A) (hA : B.Contains (Spec (.of A))) (bA : Spec (.of A) ⟶ S)
      (r : A →+* R) (hr : b = Spec.map (CommRingCat.ofHom r) ≫ bA)
      (j : siteObject B S hS hA bA ⟶ W),
      IsFlat B S hS (yoneda.map j) ∧ siteObjectSpecMap r hr ≫ j = t := by
  let G := BigFppfOver.toScheme B S hS
  let t' : Spec (.of R) ⟶ G.obj W := G.map t
  let y := t' (closedPoint R)
  have hA : B.Contains (Spec (.of ((G.obj W).presheaf.stalk y))) :=
    Scheme.size_Spec_lt_of_mk_le B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit _ W.left.2
      ((Scheme.mk_stalk_le_size _ y).trans (Cardinal.self_le_power _ Cardinal.one_le_aleph0))
  have ht : Spec.map (Scheme.stalkClosedPointTo t') ≫ (G.obj W).fromSpecStalk y = t' :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk t'
  refine ⟨_, _, hA, (G.obj W).fromSpecStalk y ≫ B.inclusion.map W.hom,
    (Scheme.stalkClosedPointTo t').hom, ?_,
    Over.homMk (ObjectProperty.homMk ((G.obj W).fromSpecStalk y)) (B.inclusion.map_injective rfl),
    isFlat_yoneda_map B S hS _ (flat_fromSpecStalk (G.obj W) y),
    Over.OverMorphism.ext (B.inclusion.map_injective ht)⟩
  exact (congrArg B.inclusion.map (Over.w t)).symm.trans
    ((congrArg (· ≫ B.inclusion.map W.hom) ht).symm.trans (Category.assoc _ _ _))

/-- A morphism from the spectrum of a field `K` to a scheme `W` of the site factors through a flat
morphism from the spectrum of a ring which maps onto `K`. -/
theorem exists_flat_factorization_of_field {W : BigFppfOver B S hS} {K : Type u} [Field K]
    {hK : B.Contains (Spec (.of K))} {b : Spec (.of K) ⟶ S} (t : siteObject B S hS hK b ⟶ W) :
    ∃ (P : Type u) (_ : CommRing P) (hP : B.Contains (Spec (.of P))) (bP : Spec (.of P) ⟶ S)
      (ev : P →+* K) (hev : b = Spec.map (CommRingCat.ofHom ev) ≫ bP)
      (j : siteObject B S hS hP bP ⟶ W), Function.Surjective ev ∧ IsFlat B S hS (yoneda.map j) ∧
      siteObjectSpecMap ev hev ≫ j = t := by
  obtain ⟨A, _, hA, bA, r, hr, j, hj, rfl⟩ := exists_flat_factorization_of_isLocalRing t
  let P := MvPolynomial K A
  let ev : P →+* K := MvPolynomial.eval₂Hom r id
  have hev : ev.comp (algebraMap A P) = r := RingHom.ext fun a ↦ MvPolynomial.eval₂Hom_C _ _ a
  have hflat : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom (algebraMap A P))) :=
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 Module.Flat.of_free)
  have hP := contains_spec_mvPolynomial hA hK
  let i := siteObjectSpecMap (hS := hS) (b := bA) (hA := hA) (hA' := hP) (algebraMap A P) rfl
  refine ⟨P, _, hP, _, ev, hr.trans (eq_specMap_comp hev rfl rfl).symm,
    i ≫ j, fun x ↦ ⟨MvPolynomial.X x, MvPolynomial.eval₂Hom_X' _ _ _⟩, ?_, ?_⟩
  · rw [yoneda.map_comp]
    exact isFlat_comp B S hS (isAlgebraicSpace_yoneda B S hS _) (isAlgebraicSpace_yoneda B S hS _)
      (isAlgebraicSpace_yoneda B S hS W) _ _ (isFlat_yoneda_map B S hS i hflat) hj
  · rw [← Category.assoc, siteObjectSpecMap_comp]
    exact congrArg (· ≫ j) ((siteObjectSpecMap_inj _ _).2 hev)

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}

/-- **A flat chart at the generic point of a valuative square.**  Let `q` be a valuative square
for a morphism `f : X ⟶ Y` of algebraic spaces whose bottom edge factors through a flat morphism
`a : Spec A₀ ⟶ Y`.  There are a flat morphism `c : Spec P₀ ⟶ X` over `a` and an extension `K₀` of
the field of `q` such that the generic point of `q` factors through `c` on `Spec K₀`, by a
surjective homomorphism from `P₀` to `K₀` over `A₀`. -/
theorem exists_flat_chart_of_valuativeSquare (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {A₀ : Type u} [CommRing A₀] {hA₀ : B.Contains (Spec (.of A₀))}
    {b₀ : Spec (.of A₀) ⟶ S} {a : yoneda.obj (siteObject B S hS hA₀ b₀) ⟶ Y} (ha : IsFlat B S hS a)
    (q : ValuativeSquare f) {r₀ : A₀ →+* q.R} {hr₀ : q.base = Spec.map (CommRingCat.ofHom r₀) ≫ b₀}
    (hq : yoneda.map (siteObjectSpecMap r₀ hr₀) ≫ a = q.special) :
    ∃ (P₀ K₀ : Type u) (_ : CommRing P₀) (_ : Field K₀) (hP₀ : B.Contains (Spec (.of P₀)))
      (hK₀ : B.Contains (Spec (.of K₀))) (bP : Spec (.of P₀) ⟶ S) (bK : Spec (.of K₀) ⟶ S)
      (p : A₀ →+* P₀) (hp : bP = Spec.map (CommRingCat.ofHom p) ≫ b₀)
      (c : yoneda.obj (siteObject B S hS hP₀ bP) ⟶ X) (ev : P₀ →+* K₀)
      (hev : bK = Spec.map (CommRingCat.ofHom ev) ≫ bP) (k₀ : q.K →+* K₀)
      (hk₀ : bK = Spec.map (CommRingCat.ofHom k₀) ≫
        Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base),
      IsFlat B S hS c ∧ Function.Surjective ev ∧
      c ≫ f = yoneda.map (siteObjectSpecMap p hp) ≫ a ∧
      yoneda.map (siteObjectSpecMap (hA' := hK₀) ev hev) ≫ c =
        yoneda.map (siteObjectSpecMap k₀ hk₀) ≫ q.generic ∧
      ev.comp p = (k₀.comp (algebraMap q.R q.K)).comp r₀ := by
  have hT := isAlgebraicSpace_yoneda B S hS (siteObject B S hS hA₀ b₀)
  have hX₀ := isAlgebraicSpace_pullback B S hS f a hX hT hY
  obtain ⟨W, w, K₀, _, hK₀, bK, k₀, hk₀, t, hw, ht⟩ := exists_lift_etale_chart_of_field hX₀
    (pullback.lift q.generic (yoneda.map q.fracHom ≫ yoneda.map (siteObjectSpecMap r₀ hr₀)) (by
      rw [Category.assoc, hq, q.comm']))
  obtain ⟨P₀, _, hP₀, bP, ev, hev, j, hsurj, hj, rfl⟩ := exists_flat_factorization_of_field t
  obtain ⟨m, hm⟩ := yoneda.map_surjective (yoneda.map j ≫ w ≫ pullback.snd f a)
  obtain ⟨p, hp, rfl⟩ := exists_eq_siteObjectSpecMap m
  refine ⟨P₀, K₀, _, _, hP₀, hK₀, bP, bK, p, hp, yoneda.map j ≫ w ≫ pullback.fst f a, ev, hev, k₀,
    hk₀, ?_, hsurj, ?_, ?_, ?_⟩
  · have hW := isAlgebraicSpace_yoneda B S hS W
    refine isFlat_comp B S hS (isAlgebraicSpace_yoneda B S hS _) hW hX _ _ hj ?_
    exact isFlat_comp B S hS hW hX₀ hX _ _ (isFlat_of_isEtale B S hS hw)
      (isFlat_of_isPullback_of_isAlgebraicSpace B S hS (IsPullback.of_hasPullback f a) hT hY ha)
  · rw [hm, Category.assoc, Category.assoc, Category.assoc, Category.assoc, pullback.condition]
  · have h₁ := congrArg (· ≫ pullback.fst f a) ht
    simpa only [Category.assoc, pullback.lift_fst, yoneda.map_comp] using h₁.symm
  · have h₁ := congrArg (· ≫ pullback.snd f a) ht
    simp only [Category.assoc, pullback.lift_snd, yoneda.map_comp, ← hm] at h₁
    simp only [← yoneda.map_comp, q.fracHom_eq_siteObjectSpecMap, siteObjectSpecMap_comp] at h₁
    exact ((siteObjectSpecMap_inj _ _).1 (yoneda.map_injective h₁)).symm

/-- After a dominating extension, the bottom edge of a valuative square for a morphism to an
algebraic space `Y` factors through a flat morphism from the spectrum of a ring to `Y`. -/
theorem exists_dominatingExtension_flat_chart (hY : IsAlgebraicSpace B S hS Y)
    (q : ValuativeSquare f) :
    ∃ (e : q.DominatingExtension) (A₀ : Type u) (_ : CommRing A₀) (hA₀ : B.Contains (Spec (.of A₀)))
      (b₀ : Spec (.of A₀) ⟶ S) (a : yoneda.obj (siteObject B S hS hA₀ b₀) ⟶ Y)
      (r₀ : A₀ →+* e.square.R) (hr₀ : e.square.base = Spec.map (CommRingCat.ofHom r₀) ≫ b₀),
      IsFlat B S hS a ∧ yoneda.map (siteObjectSpecMap r₀ hr₀) ≫ a = e.square.special := by
  obtain ⟨W, w, hw, hwEtale⟩ := hY.exists_atlas
  have hflat := isFlat_of_isEtale B S hS ((isEtale_iff_presheaf_of_yoneda B S hS w).2 hwEtale)
  obtain ⟨e, l, hl⟩ := exists_dominatingExtension_lift_of_isFlat_of_isSurjective B S hS hY q W w
    hflat ((presheafSurjective_iff_isSurjective_yoneda B S hS Y hY W w).1 hw)
  obtain ⟨t, rfl⟩ := yoneda.map_surjective l
  obtain ⟨A₀, _, hA₀, b₀, r₀, hr₀, j, hj, rfl⟩ := exists_flat_factorization_of_isLocalRing t
  refine ⟨e, A₀, _, hA₀, b₀, yoneda.map j ≫ w, r₀, hr₀, ?_, ?_⟩
  · exact isFlat_comp B S hS (isAlgebraicSpace_yoneda B S hS _)
      (isAlgebraicSpace_yoneda B S hS W) hY _ _ hj hflat
  · rw [← hl, yoneda.map_comp, Category.assoc]

end AlgebraicGeometry.Space

end
