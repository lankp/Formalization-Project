/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.Sumihiro.Embedding

/-!
# Affine opens of the closure in projective space

For the immersion of `X` into projective space, a linear form `F` some power of which lies in the
ideal of the boundary has an affine preimage of `D₊(F)`.

## Main results

* `AlgebraicGeometry.IsChartForm.preimage_basicOpen_eq_bot`: a homogeneous polynomial vanishing on
  `X` does not meet `X`.
* `AlgebraicGeometry.IsChartForm.isAffineOpen_preimage_basicOpen`: the preimage of `D₊` of a linear
  form on the boundary is affine.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2.

## Tags

projective space, closure, boundary, affine open
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial HomogeneousLocalization

universe u

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {N : Type u}
  {f : X ⟶ Spec (.of k)} {h : N → X.GenericFunctions}

theorem ratOfBase_injective : Function.Injective (ratOfBase f) := by
  have : Nontrivial X.GenericFunctions := by
    have : Nonempty (genericPoints X) :=
      ⟨⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩⟩
    exact Pi.nontrivial_at (⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩ :
      genericPoints X)
  exact (ratOfBase f).injective

private theorem eq_zero_of_evalRat_eq_zero {q : MvPolynomial N k}
    (hq : q ∈ homogeneousSubmodule N k 0) (h0 : evalRat f h q = 0) : q = 0 := by
  rw [homogeneousSubmodule_zero, Submodule.one_eq_span] at hq
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hq
  rw [Algebra.smul_def, _root_.mul_one, MvPolynomial.algebraMap_eq, eval₂Hom_C] at h0
  rw [(map_eq_zero_iff _ ratOfBase_injective).1 h0, zero_smul]

/-- A homogeneous polynomial that vanishes on `X` does not meet `X` in projective space. -/
theorem IsChartForm.preimage_basicOpen_eq_bot {ι : Type*} {V : ι → X.Opens}
    {F : ι → MvPolynomial N k} (hF : ∀ i, IsChartForm f h (V i) (F i)) (hV : ⨆ i, V i = ⊤)
    (φ : X ⟶ Proj (homogeneousSubmodule N k : ℕ → Submodule k (MvPolynomial N k)))
    (hφ : ∀ i, (V i).ι ≫ φ = (hF i).toProj) {d : ℕ} {q : MvPolynomial N k}
    (hq : q ∈ homogeneousSubmodule N k d) (h0 : evalRat f h q = 0) :
    φ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule N k) q = ⊥ := by
  set 𝒜 : ℕ → Submodule k (MvPolynomial N k) := homogeneousSubmodule N k with h𝒜
  rcases Nat.eq_zero_or_pos d with hd | hd
  · have hq0 : q = 0 := eq_zero_of_evalRat_eq_zero (hd ▸ hq) h0
    rw [hq0, Proj.basicOpen_zero, Scheme.Hom.preimage_bot]
  refine eq_bot_iff.2 fun x hx ↦ ?_
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (show x ∈ ⨆ j, V j from hV ▸ trivial)
  have hchart : φ x = (hF j).toProj ⟨x, hj⟩ :=
    congrArg (fun g : (V j).toScheme ⟶ Proj 𝒜 ↦ g ⟨x, hj⟩) (hφ j)
  have hmem : (⟨x, hj⟩ : V j) ∈ (V j).toSpecΓ ⁻¹ᵁ (Spec.map (CommRingCat.ofHom
      (hF j).chartHom) ⁻¹ᵁ (Proj.awayι 𝒜 (F j) (hF j).mem one_pos ⁻¹ᵁ
        Proj.basicOpen 𝒜 q)) := by
    have e : (hF j).toProj ⟨x, hj⟩ ∈ Proj.basicOpen 𝒜 q := hchart ▸ hx
    rw [(hF j).toProj_eq] at e
    exact e
  rw [Proj.awayι_preimage_basicOpen 𝒜 (hF j).mem one_pos hq hd] at hmem
  have h2 : (⟨x, hj⟩ : V j) ∈ (V j).toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen
      ((hF j).chartHom (Away.isLocalizationElem (hF j).mem hq)) := hmem
  have h3 : (hF j).chartHom (Away.isLocalizationElem (hF j).mem hq) = 0 := by
    have hr := (hF j).ratOfSection_chartHom d (q ^ 1) (by rwa [pow_one, smul_eq_mul, Nat.mul_one])
    have h4 : ratOfSection (V j) (hF j).genericPoint_mem
        ((hF j).chartHom (Away.isLocalizationElem (hF j).mem hq)) * evalRat f h (F j) ^ d = 0 :=
      hr.trans (by rw [pow_one, h0])
    refine ratOfSection_injective (V j) (hF j).genericPoint_mem ?_
    rw [map_zero]
    exact ((hF j).isUnit.pow d).mul_left_eq_zero.1 h4
  rw [h3, PrimeSpectrum.basicOpen_zero] at h2
  exact h2.elim

/-- The opens `D₊(F i)` and `D₊(q)`, for `q` homogeneous and vanishing on `X`, cover `D₊(G)` when
a power of `G` lies in the ideal of the boundary. -/
private theorem iSup_preimage_boundaryCover {ι : Type*} (F : ι → MvPolynomial N k)
    (G : MvPolynomial N k) {m : ℕ}
    (hm : G ^ m ∈ Ideal.span (Set.range F) ⊔ RingHom.ker (evalGraded f h)) :
    ⨆ α : ι ⊕ { p : ℕ × MvPolynomial N k //
          p.2 ∈ homogeneousSubmodule N k p.1 ∧ evalRat f h p.2 = 0 },
      (Proj.basicOpen (homogeneousSubmodule N k) G).ι ⁻¹ᵁ
        Sum.elim (fun i ↦ Proj.basicOpen (homogeneousSubmodule N k) (F i))
          (fun p ↦ Proj.basicOpen (homogeneousSubmodule N k) p.1.2) α = ⊤ := by
  set 𝒜 : ℕ → Submodule k (MvPolynomial N k) := homogeneousSubmodule N k with h𝒜
  refine eq_top_iff.2 fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 (by_contra fun hx ↦ ?_)
  push Not at hx
  have hxG : G ∉ x.1.asHomogeneousIdeal := (Proj.mem_basicOpen 𝒜 G x.1).1 x.2
  have hFx (i) : F i ∈ x.1.asHomogeneousIdeal :=
    not_not.1 fun h0 ↦ hx (.inl i) ((Proj.mem_basicOpen 𝒜 (F i) x.1).2 h0)
  have hker : RingHom.ker (evalGraded f h) ≤ x.1.asHomogeneousIdeal.toIdeal := by
    intro p hp
    rw [← sum_homogeneousComponent p]
    refine sum_mem fun d _ ↦ ?_
    exact not_not.1 fun h0 ↦ hx (.inr ⟨(d, homogeneousComponent d p),
      homogeneousComponent_mem _ _, evalRat_homogeneousComponent_eq_zero f h hp d⟩)
      ((Proj.mem_basicOpen 𝒜 _ x.1).2 h0)
  have hle : Ideal.span (Set.range F) ⊔ RingHom.ker (evalGraded f h) ≤
      x.1.asHomogeneousIdeal.toIdeal :=
    sup_le (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hFx i)) hker
  exact hxG (x.1.isPrime.mem_of_pow_mem m (hle hm))

omit [IsIntegral X] in
private theorem isClosedImmersion_morphismRestrict_inf {Y : Scheme.{u}} (φ : X ⟶ Y)
    (U V : Y.Opens) (hcl : IsClosedImmersion (φ ∣_ U)) :
    IsClosedImmersion (φ ∣_ (U ⊓ V)) := by
  have himg : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = U ⊓ V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  refine (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (morphismRestrictEq φ himg)).1 ?_
  refine (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (morphismRestrictRestrict φ U _)).1 ?_
  exact IsZariskiLocalAtTarget.restrict hcl _

/-- **The boundary**: if a power of the linear form `G` lies in the ideal generated by the forms of
the charts and the polynomials vanishing on `X`, the preimage of `D₊(G)` is affine. -/
theorem IsChartForm.isAffineOpen_preimage_basicOpen {ι : Type*} {V : ι → X.Opens}
    {F : ι → MvPolynomial N k} (hF : ∀ i, IsChartForm f h (V i) (F i)) (hV : ⨆ i, V i = ⊤)
    (haff : ∀ i, IsAffineOpen (V i)) (hsurj : ∀ i, Function.Surjective (hF i).chartHom)
    (φ : X ⟶ Proj (homogeneousSubmodule N k : ℕ → Submodule k (MvPolynomial N k)))
    (hφ : ∀ i, (V i).ι ≫ φ = (hF i).toProj)
    (hpre : ∀ i, φ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule N k) (F i) = V i)
    {G : MvPolynomial N k} (hG : G ∈ homogeneousSubmodule N k 1) {m : ℕ}
    (hm : G ^ m ∈ Ideal.span (Set.range F) ⊔ RingHom.ker (evalGraded f h)) :
    IsAffineOpen (φ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule N k) G) := by
  set 𝒜 : ℕ → Submodule k (MvPolynomial N k) := homogeneousSubmodule N k with h𝒜
  have : IsAffine (Proj.basicOpen 𝒜 G) := Proj.isAffineOpen_basicOpen 𝒜 G hG one_pos
  suffices IsClosedImmersion (φ ∣_ Proj.basicOpen 𝒜 G) from
    isAffine_of_isAffineHom (φ ∣_ Proj.basicOpen 𝒜 G)
  let J := { p : ℕ × MvPolynomial N k // p.2 ∈ 𝒜 p.1 ∧ evalRat f h p.2 = 0 }
  let W : ι ⊕ J → (Proj 𝒜).Opens :=
    Sum.elim (fun i ↦ Proj.basicOpen 𝒜 (F i)) fun p ↦ Proj.basicOpen 𝒜 p.1.2
  have hcov : ⨆ α, (Proj.basicOpen 𝒜 G).ι ⁻¹ᵁ W α = ⊤ := iSup_preimage_boundaryCover F G hm
  refine IsZariskiLocalAtTarget.of_iSup_eq_top _ hcov fun α ↦ ?_
  refine (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (morphismRestrictRestrict φ (Proj.basicOpen 𝒜 G) _)).2 ?_
  have himg : (Proj.basicOpen 𝒜 G).ι ''ᵁ ((Proj.basicOpen 𝒜 G).ι ⁻¹ᵁ W α) =
      W α ⊓ Proj.basicOpen 𝒜 G := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm]
  refine (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (morphismRestrictEq φ himg)).2 ?_
  rcases α with i | p
  · have hcl : IsClosedImmersion (φ ∣_ Proj.basicOpen 𝒜 (F i)) :=
      (hF i).isClosedImmersion_morphismRestrict φ (hφ i) (hpre i) (haff i) (hsurj i)
    exact isClosedImmersion_morphismRestrict_inf φ _ _ hcl
  · have hbot : φ ⁻¹ᵁ (W (.inr p) ⊓ Proj.basicOpen 𝒜 G) = ⊥ := by
      rw [Scheme.Hom.preimage_inf, show φ ⁻¹ᵁ W (.inr p) = ⊥ from
        IsChartForm.preimage_basicOpen_eq_bot hF hV φ hφ p.2.1 p.2.2, bot_inf_eq]
    have : IsEmpty (φ ⁻¹ᵁ (W (.inr p) ⊓ Proj.basicOpen 𝒜 G) : X.Opens) := by
      rw [hbot]
      exact ⟨fun x ↦ x.2⟩
    infer_instance

end AlgebraicGeometry
