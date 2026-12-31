/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.Sumihiro.Boundary
public import SchemeTheory.ToricSchemes.Translation

/-!
# The boundary ideal under the torus

When the homogeneous coordinates are semi-invariant, the boundary ideal of the closure of `X` in
projective space contains the weight components of the linear forms of the charts, and the preimages
of the corresponding opens are stable under the torus.

## Main definitions

* `AlgebraicGeometry.TorusData`: a torus acting on `X` with semi-invariant coordinates.
* `AlgebraicGeometry.scale`: the action of a point of the torus on the homogeneous coordinates.

## Main results

* `AlgebraicGeometry.TorusData.exists_pow_mem`: **Lemma 2**, the weight components of the linear
  forms of the charts have a power in the boundary ideal.
* `AlgebraicGeometry.TorusData.translate_preimage_le`: the preimage of `D₊` of a semi-invariant
  linear form is stable.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2, Lemma 2.

## Tags

torus action, semi-invariant, projective space, Sumihiro
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial HomogeneousLocalization

universe u

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

/-- A vector space valued function on the points of a torus: if the combination of the characters
with coefficients `v m` lies in a subspace for all points, then so do the `v m`. -/
theorem mem_of_forall_sum_character_smul_mem {M R : Type*} [AddCommMonoid M] [AddCommGroup R]
    [Module k R] (J : Submodule k R)
    (hsep : ∀ m m' : M, (∀ t : Multiplicative M →* k, t (.ofAdd m) = t (.ofAdd m')) → m = m')
    (s : Finset M) (v : M → R)
    (h : ∀ t : Multiplicative M →* k, ∑ m ∈ s, t (.ofAdd m) • v m ∈ J) {m : M} (hm : m ∈ s) :
    v m ∈ J := by
  by_contra h0
  obtain ⟨ℓ, hℓ, hℓJ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h0 inferInstance
  have hli : LinearIndependent k fun m : M ↦ fun t : Multiplicative M →* k ↦ t (.ofAdd m) := by
    let e : M → ((Multiplicative M →* k) →* k) := fun m ↦ MonoidHom.eval (.ofAdd m)
    have he : Function.Injective e := fun a b hab ↦ hsep a b fun t ↦ DFunLike.congr_fun hab t
    exact (linearIndependent_monoidHom (Multiplicative M →* k) k).comp e he
  have hsum : ∑ m ∈ s, ℓ (v m) • (fun t : Multiplicative M →* k ↦ t (.ofAdd m)) = 0 := by
    funext t
    have h1 : ℓ (∑ m ∈ s, t (.ofAdd m) • v m) = 0 := by
      have h2 := Submodule.mem_map_of_mem (f := ℓ) (h t)
      rwa [hℓJ, Submodule.mem_bot] at h2
    simpa [Finset.sum_apply, mul_comm] using h1
  exact hℓ (linearIndependent_iff'.1 hli s (fun m ↦ ℓ (v m)) hsum m hm)

variable {X : Scheme.{u}} [IsIntegral X] {N M : Type u} {ι : Type*} [AddCommGroup M]
  {f : X ⟶ Spec (.of k)} {h : N → X.GenericFunctions}

/-- The torus acting on `X` and on the coordinates `h j`, which are semi-invariant of weight
`w j` up to a common factor. -/
structure TorusData (f : X ⟶ Spec (.of k)) (h : N → X.GenericFunctions) (w : N → M) where
  /-- The translation by a point of the torus. -/
  τ : (Multiplicative M →* k) → (X ≅ X)
  /-- The pullback of rational functions along the translation. -/
  act : (Multiplicative M →* k) → (X.GenericFunctions →+* X.GenericFunctions)
  /-- The action on rational functions is the pullback of sections. -/
  act_ratOfSection : ∀ t (W : X.Opens) (hW : genericPoint X ∈ W)
    (hW' : genericPoint X ∈ (τ t).hom ⁻¹ᵁ W) (r : Γ(X, W)),
    ratOfSection ((τ t).hom ⁻¹ᵁ W) hW' ((τ t).hom.app W r) = act t (ratOfSection W hW r)
  /-- The generic point is fixed. -/
  genericPoint_mem : ∀ t (W : X.Opens), genericPoint X ∈ W → genericPoint X ∈ (τ t).hom ⁻¹ᵁ W
  /-- The action fixes the constants. -/
  act_ratOfBase : ∀ t c, act t (ratOfBase f c) = ratOfBase f c
  /-- The inverse point gives the inverse translation. -/
  τ_inv : ∀ t (x : X), (τ (t.comp (invMonoidHom (α := Multiplicative M)))).hom ((τ t).hom x) = x
  /-- The factor of the linearization. -/
  g : (Multiplicative M →* k) → X.GenericFunctionsˣ
  /-- The coordinates are semi-invariant. -/
  semi : ∀ t j, (g t : X.GenericFunctions) * act t (h j) = ratOfBase f (t (.ofAdd (w j))) * h j

variable {w : N → M}

/-- The action of a point of the torus on the homogeneous coordinates. -/
noncomputable def scale (w : N → M) (t : Multiplicative M →* k) :
    MvPolynomial N k →ₐ[k] MvPolynomial N k :=
  aeval fun j ↦ C (t (.ofAdd (w j))) * MvPolynomial.X j

theorem scale_X (t : Multiplicative M →* k) (j : N) :
    scale w t (MvPolynomial.X j) = C (t (.ofAdd (w j))) * MvPolynomial.X j :=
  aeval_X _ _

theorem scale_mem (t : Multiplicative M →* k) {d : ℕ} {p : MvPolynomial N k}
    (hp : p ∈ homogeneousSubmodule N k d) : scale w t p ∈ homogeneousSubmodule N k d := by
  have h1 := IsHomogeneous.eval₂ (n := 1) hp (algebraMap k (MvPolynomial N k))
    (fun j ↦ C (t (.ofAdd (w j))) * MvPolynomial.X j) (fun r ↦ isHomogeneous_C _ _)
    fun j ↦ isHomogeneous_C_mul_X _ _
  rw [_root_.one_mul] at h1
  rw [scale, aeval_def]
  exact h1

theorem scale_inv_scale (t : Multiplicative M →* k) (p : MvPolynomial N k) :
    scale w t (scale w (t.comp (invMonoidHom (α := Multiplicative M))) p) = p := by
  have : (scale w t).comp (scale w (t.comp (invMonoidHom (α := Multiplicative M)))) =
      AlgHom.id k _ := by
    refine algHom_ext fun j ↦ ?_
    have h1 : t (.ofAdd (w j))⁻¹ * t (.ofAdd (w j)) = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    rw [AlgHom.comp_apply, scale_X, map_mul, scale_X, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes, MvPolynomial.algebraMap_eq, ← _root_.mul_assoc, ← map_mul]
    change C (t (.ofAdd (w j))⁻¹ * t (.ofAdd (w j))) * MvPolynomial.X j = MvPolynomial.X j
    rw [h1, map_one, _root_.one_mul]
  exact DFunLike.congr_fun this p

theorem eval₂Hom_mul_of_mem {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (g : S)
    (v : N → S) {d : ℕ} {p : MvPolynomial N R} (hp : p ∈ homogeneousSubmodule N R d) :
    eval₂Hom φ (fun j ↦ g * v j) p = g ^ d * eval₂Hom φ v p := by
  rw [mem_homogeneousSubmodule] at hp
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hd : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.1 hm)
  simp only [eval₂Hom_monomial]
  rw [← hd, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  ring

namespace TorusData

variable (T : TorusData f h w)

/-- The action on the coordinates is the pullback along the translation, up to a power of the
factor of the linearization. -/
theorem evalRat_scale (t : Multiplicative M →* k) {d : ℕ} {p : MvPolynomial N k}
    (hp : p ∈ homogeneousSubmodule N k d) :
    evalRat f h (scale w t p) =
      (T.g t : X.GenericFunctions) ^ d * T.act t (evalRat f h p) := by
  have h1 : (evalRat f h).comp (scale w t).toRingHom =
      eval₂Hom (ratOfBase f) fun j ↦ (T.g t : X.GenericFunctions) * T.act t (h j) := by
    refine ringHom_ext (fun c ↦ ?_) fun j ↦ ?_
    · rw [RingHom.comp_apply, eval₂Hom_C]
      change evalRat f h (scale w t (C c)) = ratOfBase f c
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, eval₂Hom_C]
    · rw [RingHom.comp_apply, eval₂Hom_X', T.semi]
      change evalRat f h (scale w t (MvPolynomial.X j)) = _
      rw [scale_X, map_mul, eval₂Hom_C, eval₂Hom_X']
  have h2 : (T.act t).comp (evalRat f h) = eval₂Hom (ratOfBase f) fun j ↦ T.act t (h j) := by
    refine ringHom_ext (fun c ↦ ?_) fun j ↦ ?_
    · rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C, T.act_ratOfBase]
    · rw [RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X']
  have h3 := DFunLike.congr_fun h1 p
  have h4 := DFunLike.congr_fun h2 p
  rw [RingHom.comp_apply] at h3 h4
  rw [h4, ← eval₂Hom_mul_of_mem _ _ _ hp]
  exact h3

include T in
/-- The polynomials vanishing on `X` are stable under the torus. -/
theorem scale_mem_ker (t : Multiplicative M →* k) {p : MvPolynomial N k}
    (hp : p ∈ RingHom.ker (evalGraded f h)) : scale w t p ∈ RingHom.ker (evalGraded f h) := by
  rw [← sum_homogeneousComponent p, map_sum]
  refine sum_mem fun d _ ↦ ?_
  have hd := homogeneousComponent_mem (R := k) d p
  rw [RingHom.mem_ker, evalGraded_of_mem f h (scale_mem t hd), T.evalRat_scale t hd,
    evalRat_homogeneousComponent_eq_zero f h hp, map_zero, mul_zero, map_zero, zero_mul]

private theorem regular_translate (t : Multiplicative M →* k) {V : X.Opens}
    {F : MvPolynomial N k} (hF : IsChartForm f h V F) (j : N) :
    ∃ r : Γ(X, (T.τ t).hom ⁻¹ᵁ V),
      ratOfSection ((T.τ t).hom ⁻¹ᵁ V) (T.genericPoint_mem t V hF.genericPoint_mem) r *
        evalRat f h (scale w t F) = h j := by
  obtain ⟨r, hr⟩ := hF.regular j
  have hu : t (.ofAdd (w j)) ≠ 0 := by
    have h1 : t (.ofAdd (w j)) * t (.ofAdd (w j))⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    exact left_ne_zero_of_mul_eq_one h1
  set c : Γ(X, (T.τ t).hom ⁻¹ᵁ V) := X.presheaf.map (homOfLE le_top).op
    (f.appTop ((Scheme.ΓSpecIso (.of k)).inv (t (.ofAdd (w j)))⁻¹)) with hc
  have hcv : ratOfSection ((T.τ t).hom ⁻¹ᵁ V) (T.genericPoint_mem t V hF.genericPoint_mem) c =
      ratOfBase f (t (.ofAdd (w j)))⁻¹ :=
    ratOfSection_appTop _ _ _ _
  refine ⟨c * (T.τ t).hom.app V r, ?_⟩
  have e : ratOfBase f (t (.ofAdd (w j)))⁻¹ * ratOfBase f (t (.ofAdd (w j))) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hu, map_one]
  rw [map_mul, hcv, T.act_ratOfSection t V hF.genericPoint_mem, T.evalRat_scale t hF.mem, pow_one]
  calc ratOfBase f (t (.ofAdd (w j)))⁻¹ * T.act t (ratOfSection V hF.genericPoint_mem r) *
        ((T.g t : X.GenericFunctions) * T.act t (evalRat f h F))
      = ratOfBase f (t (.ofAdd (w j)))⁻¹ * ((T.g t : X.GenericFunctions) *
        T.act t (ratOfSection V hF.genericPoint_mem r * evalRat f h F)) := by
        rw [map_mul]; ring
    _ = h j := by rw [hr, T.semi, ← _root_.mul_assoc, e, _root_.one_mul]

/-- The translate of a chart is a chart. -/
theorem isChartForm_translate (t : Multiplicative M →* k) {V : X.Opens} {F : MvPolynomial N k}
    (hF : IsChartForm f h V F) : IsChartForm f h ((T.τ t).hom ⁻¹ᵁ V) (scale w t F) where
  genericPoint_mem := T.genericPoint_mem t V hF.genericPoint_mem
  mem := scale_mem t hF.mem
  ne_zero h0 := by
    have : IsIso (T.τ t).hom := inferInstance
    rw [T.evalRat_scale t hF.mem, pow_one] at h0
    have h1 := (T.g t).isUnit.mul_right_eq_zero.1 h0
    have : Nontrivial X.GenericFunctions :=
      Pi.nontrivial_at (⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩ :
        genericPoints X)
    exact (hF.isUnit.map (T.act t)).ne_zero h1
  regular := T.regular_translate t hF

end TorusData

/-- Where two forms both generate, their quotient is invertible. -/
theorem IsChartForm.mem_basicOpen_chartHom {W W' : X.Opens} {A B : MvPolynomial N k}
    (hA : IsChartForm f h W A) (hB : IsChartForm f h W' B) {y : X} (hy : y ∈ W) (hy' : y ∈ W') :
    y ∈ X.basicOpen (hA.chartHom (Away.mk _ hA.mem 1 (B ^ 1)
      (by rw [pow_one, one_smul]; exact hB.mem))) := by
  set r := hA.chartHom (Away.mk _ hA.mem 1 (B ^ 1)
    (by rw [pow_one, one_smul]; exact hB.mem)) with hr
  have h1 : ratOfSection W hA.genericPoint_mem r * evalRat f h A = evalRat f h B := by
    have := hA.ratOfSection_chartHom 1 (B ^ 1) (by rw [pow_one, one_smul]; exact hB.mem)
    rwa [pow_one (evalRat f h A), map_pow, pow_one (evalRat f h B)] at this
  obtain ⟨s, hs⟩ := exists_of_mem_regularQuotients f h
    (mem_regularQuotients_pow f h hB.regular (d := 1) (a := A) hA.mem)
  rw [pow_one] at hs
  have hmem : genericPoint X ∈ W ⊓ W' := ⟨hA.genericPoint_mem, hB.genericPoint_mem⟩
  have h3 : X.presheaf.map (homOfLE (inf_le_left : W ⊓ W' ≤ W)).op r *
      X.presheaf.map (homOfLE (inf_le_right : W ⊓ W' ≤ W')).op s = 1 := by
    refine ratOfSection_injective _ hmem (hB.isUnit.mul_right_cancel ?_)
    rw [map_mul, map_one, ratOfSection_res hA.genericPoint_mem hmem inf_le_left,
      ratOfSection_res hB.genericPoint_mem hmem inf_le_right, _root_.one_mul, _root_.mul_assoc,
      hs, h1]
  have h4 : X.basicOpen (X.presheaf.map (homOfLE (inf_le_left : W ⊓ W' ≤ W)).op r) =
      W ⊓ W' :=
    X.basicOpen_of_isUnit (IsUnit.of_mul_eq_one _ h3)
  rw [X.basicOpen_res] at h4
  exact (h4.ge (show y ∈ W ⊓ W' from ⟨hy, hy'⟩)).2

/-- A point of a chart lies over `D₊(G)` exactly when `G` generates there. -/
theorem IsChartForm.mem_preimage_basicOpen_iff {W : X.Opens} {A G : MvPolynomial N k}
    (hA : IsChartForm f h W A)
    (φ : X ⟶ Proj (homogeneousSubmodule N k : ℕ → Submodule k (MvPolynomial N k)))
    (hφ : W.ι ≫ φ = hA.toProj) (hG : G ∈ homogeneousSubmodule N k 1) {y : X} (hy : y ∈ W) :
    y ∈ φ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule N k) G ↔
      y ∈ X.basicOpen (hA.chartHom (Away.mk _ hA.mem 1 (G ^ 1)
        (by rw [pow_one, one_smul]; exact hG))) := by
  set 𝒜 : ℕ → Submodule k (MvPolynomial N k) := homogeneousSubmodule N k with h𝒜
  have hchart : φ y = hA.toProj ⟨y, hy⟩ :=
    congrArg (fun g : W.toScheme ⟶ Proj 𝒜 ↦ g ⟨y, hy⟩) hφ
  have e : (⟨y, hy⟩ : W) ∈ W.toSpecΓ ⁻¹ᵁ (Spec.map (CommRingCat.ofHom hA.chartHom) ⁻¹ᵁ
      (Proj.awayι 𝒜 A hA.mem one_pos ⁻¹ᵁ Proj.basicOpen 𝒜 G)) ↔
      y ∈ X.basicOpen (hA.chartHom (Away.isLocalizationElem hA.mem hG)) := by
    rw [Proj.awayι_preimage_basicOpen 𝒜 hA.mem one_pos hG one_pos]
    change (⟨y, hy⟩ : W) ∈ W.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen
      (hA.chartHom (Away.isLocalizationElem hA.mem hG)) ↔ _
    exact iff_of_eq (congrArg ((⟨y, hy⟩ : W) ∈ ·) (Scheme.Opens.toSpecΓ_preimage_basicOpen ..))
  refine Iff.trans ?_ e
  change φ y ∈ Proj.basicOpen 𝒜 G ↔ _
  exact iff_of_eq (congrArg (· ∈ Proj.basicOpen 𝒜 G) (hchart.trans
    (congrArg (fun g : W.toScheme ⟶ Proj 𝒜 ↦ g ⟨y, hy⟩) hA.toProj_eq)))

namespace TorusData

variable (T : TorusData f h w)

/-- The weight component of a set of coordinates. -/
noncomputable abbrev weightForm [DecidableEq M] (w : N → M) (S : Finset N) (m : M) :
    MvPolynomial N k :=
  ∑ l ∈ S with w l = m, MvPolynomial.X l

omit [AddCommGroup M] in
theorem weightForm_mem [DecidableEq M] (S : Finset N) (m : M) :
    weightForm (k := k) w S m ∈ homogeneousSubmodule N k 1 :=
  sum_mem fun _ _ ↦ isHomogeneous_X _ _

theorem scale_weightForm [DecidableEq M] (t : Multiplicative M →* k) (S : Finset N) (m : M) :
    scale w t (weightForm w S m) = C (t (.ofAdd m)) * weightForm w S m := by
  rw [weightForm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [scale_X, (Finset.mem_filter.1 hl).2]

include T in
private theorem span_chartHom_scale_eq_top {V : ι → X.Opens} {F : ι → MvPolynomial N k}
    (hF : ∀ i, IsChartForm f h (V i) (F i)) (hV : ⨆ i, V i = ⊤) (haff : ∀ i, IsAffineOpen (V i))
    (t : Multiplicative M →* k) (j : ι)
    (hmem : ∀ i, scale w t (F i) ^ 1 ∈ homogeneousSubmodule N k (1 • 1)) :
    Ideal.span (Set.range fun i ↦
      (hF j).chartHom (Away.mk _ (hF j).mem 1 (scale w t (F i) ^ 1) (hmem i))) = ⊤ := by
  refine (haff j).self_le_iSup_basicOpen_iff.1 fun y hy ↦ ?_
  have : y ∈ (T.τ t).hom ⁻¹ᵁ (⨆ i, V i) := by
    rw [hV]
    trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    (show (T.τ t).hom y ∈ ⨆ i, V i from this)
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨_, Set.mem_range_self i⟩,
    (hF j).mem_basicOpen_chartHom (T.isChartForm_translate t (hF i)) hy hi⟩

end TorusData

private theorem sum_mul_pow_mul_sub_mem [Fintype ι] {A : MvPolynomial N k}
    (hA : A ∈ homogeneousSubmodule N k 1) {a H : ι → MvPolynomial N k} {d : ι → ℕ} {D : ℕ}
    (hd : ∀ i, d i ≤ D) (ha : ∀ i, a i ∈ homogeneousSubmodule N k (d i • 1))
    (hH : ∀ i, H i ∈ homogeneousSubmodule N k 1) :
    ∑ i, a i * A ^ (D - d i) * H i - A ^ (D + 1) ∈ homogeneousSubmodule N k (D + 1) := by
  refine sub_mem (sum_mem fun i _ ↦ ?_) ?_
  · have h1 : a i ∈ homogeneousSubmodule N k (d i) := by
      have := ha i
      rwa [smul_eq_mul, Nat.mul_one] at this
    have h2 := SetLike.pow_mem_graded (D - d i) hA
    rw [smul_eq_mul, Nat.mul_one] at h2
    have h3 := SetLike.mul_mem_graded (SetLike.mul_mem_graded h1 h2) (hH i)
    rwa [Nat.add_sub_cancel' (hd i)] at h3
  · have h2 := SetLike.pow_mem_graded (D + 1) hA
    rwa [smul_eq_mul, Nat.mul_one] at h2

private theorem IsChartForm.evalRat_mul_pow_mul {W : X.Opens} {A a H : MvPolynomial N k}
    (hA : IsChartForm f h W A) {d D : ℕ} (hd : d ≤ D)
    (ha : a ∈ homogeneousSubmodule N k (d • 1))
    (hH : H ^ 1 ∈ homogeneousSubmodule N k (1 • 1)) (c : Γ(X, W))
    (hc : hA.chartHom (Away.mk _ hA.mem d a ha) = c) :
    evalRat f h (a * A ^ (D - d) * H) =
      ratOfSection W hA.genericPoint_mem (c * hA.chartHom (Away.mk _ hA.mem 1 (H ^ 1) hH)) *
        evalRat f h A ^ (D + 1) := by
  have h1 := hA.ratOfSection_chartHom d a ha
  rw [hc] at h1
  have h2 := hA.ratOfSection_chartHom 1 (H ^ 1) hH
  rw [pow_one (evalRat f h A), map_pow, pow_one (evalRat f h H)] at h2
  rw [map_mul, map_mul, map_mul, map_pow, ← h1, ← h2]
  have h3 : evalRat f h A ^ (D + 1) =
      evalRat f h A ^ d * evalRat f h A ^ (D - d) * evalRat f h A := by
    rw [← pow_add, Nat.add_sub_cancel' hd, pow_succ]
  rw [h3]
  ring

/-- If the quotients of the linear forms `H i` by the form of a chart generate the unit ideal, then
the form of the chart has a power in the ideal of the `H i` and the polynomials vanishing on
`X`. -/
private theorem IsChartForm.mem_radical_of_span_eq_top [Finite ι] {W : X.Opens}
    {A : MvPolynomial N k} (hA : IsChartForm f h W A) (hsurj : Function.Surjective hA.chartHom)
    {H : ι → MvPolynomial N k} (hH : ∀ i, H i ∈ homogeneousSubmodule N k 1)
    (hmem : ∀ i, H i ^ 1 ∈ homogeneousSubmodule N k (1 • 1))
    (htop : Ideal.span (Set.range fun i ↦
      hA.chartHom (Away.mk _ hA.mem 1 (H i ^ 1) (hmem i))) = ⊤) :
    A ∈ (RingHom.ker (evalGraded f h) ⊔ Ideal.span (Set.range H)).radical := by
  have := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 ((Ideal.eq_top_iff_one _).1 htop)
  choose y hy using fun i ↦ hsurj (c i)
  choose d a ha hay using fun i ↦
    Away.mk_surjective (homogeneousSubmodule N k) hA.mem (y i)
  let D := Finset.univ.sup d
  have hd (i) : d i ≤ D := Finset.le_sup (Finset.mem_univ i)
  set p := ∑ i, a i * A ^ (D - d i) * H i - A ^ (D + 1) with hp
  have hpmem : p ∈ homogeneousSubmodule N k (D + 1) :=
    sum_mul_pow_mul_sub_mem hA.mem hd ha hH
  have h0 : evalRat f h p = 0 := by
    have hterm (i) := hA.evalRat_mul_pow_mul (hd i) (ha i) (hmem i) (c i)
      (by rw [hay i, hy i])
    rw [hp, map_sub, map_sum, map_pow, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul,
      ← map_sum, hc, map_one, _root_.one_mul, sub_self]
  have hker : p ∈ RingHom.ker (evalGraded f h) := by
    rw [RingHom.mem_ker, evalGraded_of_mem f h hpmem, h0, map_zero, zero_mul]
  refine ⟨D + 1, ?_⟩
  have e : A ^ (D + 1) = ∑ i, a i * A ^ (D - d i) * H i - p := by
    rw [hp]
    ring
  rw [e]
  refine sub_mem (Ideal.mem_sup_right (sum_mem fun i _ ↦ ?_)) (Ideal.mem_sup_left hker)
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

namespace TorusData

variable (T : TorusData f h w)

include T in
/-- Each linear form of a chart, moved by the torus, has a power in the ideal generated by the
translates of all the forms and the polynomials vanishing on `X`. -/
theorem mem_radical [Finite ι] {V : ι → X.Opens} {F : ι → MvPolynomial N k}
    (hF : ∀ i, IsChartForm f h (V i) (F i)) (hV : ⨆ i, V i = ⊤) (haff : ∀ i, IsAffineOpen (V i))
    (hsurj : ∀ i, Function.Surjective (hF i).chartHom) (t : Multiplicative M →* k) (j : ι) :
    F j ∈
      (RingHom.ker (evalGraded f h) ⊔ Ideal.span (Set.range fun i ↦ scale w t (F i))).radical := by
  have hH (i) : scale w t (F i) ∈ homogeneousSubmodule N k 1 := scale_mem t (hF i).mem
  have hmem (i) : scale w t (F i) ^ 1 ∈ homogeneousSubmodule N k (1 • 1) := by
    rw [pow_one, one_smul]
    exact hH i
  exact (hF j).mem_radical_of_span_eq_top (hsurj j) hH hmem
    (T.span_chartHom_scale_eq_top hF hV haff t j hmem)

include T in
private theorem scale_sum_X_mem_radical [Finite ι] {V : ι → X.Opens} {S : ι → Finset N}
    (hF : ∀ i, IsChartForm f h (V i) (∑ l ∈ S i, MvPolynomial.X l)) (hV : ⨆ i, V i = ⊤)
    (haff : ∀ i, IsAffineOpen (V i)) (hsurj : ∀ i, Function.Surjective (hF i).chartHom)
    (t : Multiplicative M →* k) (j : ι) :
    scale w t (∑ l ∈ S j, MvPolynomial.X l) ∈
      (Ideal.span (Set.range fun i ↦ ∑ l ∈ S i, (MvPolynomial.X l : MvPolynomial N k)) ⊔
        RingHom.ker (evalGraded f h)).radical := by
  obtain ⟨n, hn⟩ := T.mem_radical hF hV haff hsurj
    (t.comp (invMonoidHom (α := Multiplicative M))) j
  refine ⟨n, ?_⟩
  have h1 := Ideal.mem_map_of_mem (scale w t).toRingHom hn
  rw [map_pow, Ideal.map_sup, Ideal.map_span] at h1
  have hle : Ideal.map (scale w t).toRingHom (RingHom.ker (evalGraded f h)) ⊔
      Ideal.span ((scale w t).toRingHom '' (Set.range fun i ↦ scale w
        (t.comp (invMonoidHom (α := Multiplicative M)))
        (∑ l ∈ S i, (MvPolynomial.X l : MvPolynomial N k)))) ≤
      Ideal.span (Set.range fun i ↦ ∑ l ∈ S i, (MvPolynomial.X l : MvPolynomial N k)) ⊔
        RingHom.ker (evalGraded f h) := by
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun p hp ↦ ?_) (Ideal.span_le.2 ?_)
    · exact Ideal.mem_sup_right (T.scale_mem_ker t hp)
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      change scale w t (scale w (t.comp (invMonoidHom (α := Multiplicative M)))
        (∑ l ∈ S i, MvPolynomial.X l)) ∈ _
      rw [scale_inv_scale]
      exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_range_self i))
  exact hle h1

include T in
/-- **Lemma 2**: the weight components of the linear forms of the charts have a power in the
boundary ideal. -/
theorem exists_pow_mem [Finite ι] [DecidableEq M]
    (hsep : ∀ m m' : M, (∀ t : Multiplicative M →* k, t (.ofAdd m) = t (.ofAdd m')) → m = m')
    {V : ι → X.Opens} {S : ι → Finset N}
    (hF : ∀ i, IsChartForm f h (V i) (∑ l ∈ S i, MvPolynomial.X l)) (hV : ⨆ i, V i = ⊤)
    (haff : ∀ i, IsAffineOpen (V i)) (hsurj : ∀ i, Function.Surjective (hF i).chartHom)
    (j : ι) (m : M) :
    ∃ n, weightForm (k := k) w (S j) m ^ n ∈
      Ideal.span (Set.range fun i ↦ ∑ l ∈ S i, MvPolynomial.X l) ⊔
        RingHom.ker (evalGraded f h) := by
  set J := (Ideal.span (Set.range fun i ↦ ∑ l ∈ S i, (MvPolynomial.X l : MvPolynomial N k)) ⊔
    RingHom.ker (evalGraded f h)).radical with hJ
  have key (t : Multiplicative M →* k) : scale w t (∑ l ∈ S j, MvPolynomial.X l) ∈ J :=
    T.scale_sum_X_mem_radical hF hV haff hsurj t j
  by_cases hm : m ∈ (S j).image w
  swap
  · refine ⟨1, ?_⟩
    have : (S j).filter (fun l ↦ w l = m) = ∅ := Finset.filter_eq_empty_iff.2 fun l hl h0 ↦
      hm (Finset.mem_image.2 ⟨l, hl, h0⟩)
    rw [pow_one, weightForm, this, Finset.sum_empty]
    exact zero_mem _
  refine mem_of_forall_sum_character_smul_mem (J.restrictScalars k) hsep ((S j).image w)
    (weightForm (k := k) w (S j)) (fun t ↦ ?_) hm
  have e : ∑ m ∈ (S j).image w, t (.ofAdd m) • weightForm (k := k) w (S j) m =
      scale w t (∑ l ∈ S j, MvPolynomial.X l) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := w) (t := (S j).image w)
      (fun l hl ↦ Finset.mem_image_of_mem w hl), map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact (Algebra.smul_def _ _).trans (scale_weightForm (w := w) t (S j) m).symm
  rw [Submodule.restrictScalars_mem, e]
  exact key t

end TorusData

/-- A linear form `G` that does not vanish on `X` is the form of a chart on the open set where it
generates relative to the form of a chart. -/
private theorem IsChartForm.basicOpen {V : X.Opens} {F G : MvPolynomial N k}
    (hF : IsChartForm f h V F) (hG : G ∈ homogeneousSubmodule N k 1) (hG0 : evalRat f h G ≠ 0)
    (s : Γ(X, V)) (hsF : ratOfSection V hF.genericPoint_mem s * evalRat f h F = evalRat f h G)
    (hmem : genericPoint X ∈ X.basicOpen s) : IsChartForm f h (X.basicOpen s) G := by
  refine ⟨hmem, hG, hG0, fun l ↦ ?_⟩
  obtain ⟨r, hr⟩ := hF.regular l
  have hle : X.basicOpen s ≤ V := X.basicOpen_le s
  have hu : IsUnit (X.presheaf.map (homOfLE hle).op s) := X.toRingedSpace.isUnit_res_basicOpen s
  obtain ⟨u, hu⟩ := hu
  refine ⟨X.presheaf.map (homOfLE hle).op r * ↑u⁻¹, ?_⟩
  have h1 : ratOfSection _ hmem (↑u⁻¹ : Γ(X, X.basicOpen s)) *
      ratOfSection V hF.genericPoint_mem s = 1 := by
    rw [← ratOfSection_res hF.genericPoint_mem hmem hle s, ← hu, ← map_mul, u.inv_mul, map_one]
  rw [map_mul, ratOfSection_res hF.genericPoint_mem hmem hle, ← hsF, ← hr]
  linear_combination (ratOfSection V hF.genericPoint_mem r * evalRat f h F) * h1

private theorem IsChartForm.chartHom_scale {W : X.Opens} {A G : MvPolynomial N k}
    (hA : IsChartForm f h W A)
    (hG : G ∈ homogeneousSubmodule N k 1) {t : Multiplicative M →* k} {c : k}
    (hc : scale w t G = C c * G) (hH : scale w t G ^ 1 ∈ homogeneousSubmodule N k (1 • 1)) :
    hA.chartHom (Away.mk _ hA.mem 1 (scale w t G ^ 1) hH) =
      X.presheaf.map (homOfLE le_top).op (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) *
        hA.chartHom (Away.mk _ hA.mem 1 (G ^ 1) (by rw [pow_one, one_smul]; exact hG)) := by
  refine ratOfSection_injective _ hA.genericPoint_mem ((hA.isUnit.pow 1).mul_right_cancel ?_)
  have hcv : ratOfSection W hA.genericPoint_mem
      (X.presheaf.map (homOfLE le_top).op (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) =
        ratOfBase f c :=
    ratOfSection_appTop _ _ _ _
  rw [map_mul (ratOfSection W _), hcv, hA.ratOfSection_chartHom, _root_.mul_assoc,
    hA.ratOfSection_chartHom, pow_one, pow_one, hc, map_mul, eval₂Hom_C]

namespace TorusData

variable (T : TorusData f h w)

include T in
/-- The preimage of `D₊` of a semi-invariant linear form is stable under the torus. -/
theorem translate_preimage_le {V : ι → X.Opens} {F : ι → MvPolynomial N k}
    (hF : ∀ i, IsChartForm f h (V i) (F i)) (hV : ⨆ i, V i = ⊤)
    (φ : X ⟶ Proj (homogeneousSubmodule N k : ℕ → Submodule k (MvPolynomial N k)))
    (hφ : ∀ i, (V i).ι ≫ φ = (hF i).toProj) {G : MvPolynomial N k}
    (hG : G ∈ homogeneousSubmodule N k 1) (hG0 : evalRat f h G ≠ 0)
    (t : Multiplicative M →* k) {c : k} (hc : scale w t G = C c * G) :
    (T.τ t).hom ⁻¹ᵁ (φ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule N k) G) ≤
      φ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule N k) G := by
  intro y hy
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1
    (show (T.τ t).hom y ∈ ⨆ i, V i from hV ▸ trivial)
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (show y ∈ ⨆ i, V i from hV ▸ trivial)
  have hs := ((hF i).mem_preimage_basicOpen_iff φ (hφ i) hG hi).1 hy
  set s := (hF i).chartHom (Away.mk _ (hF i).mem 1 (G ^ 1)
    (by rw [pow_one, one_smul]; exact hG)) with hsdef
  have hsF : ratOfSection (V i) (hF i).genericPoint_mem s * evalRat f h (F i) =
      evalRat f h G := by
    have := (hF i).ratOfSection_chartHom 1 (G ^ 1) (by rw [pow_one, one_smul]; exact hG)
    rwa [pow_one (evalRat f h (F i)), map_pow, pow_one (evalRat f h G)] at this
  have hN := (hF i).basicOpen hG hG0 s hsF
    ((genericPoint_specializes _).mem_open (X.basicOpen s).isOpen hs)
  have hH := T.isChartForm_translate t hN
  have h2 := (hF j).mem_basicOpen_chartHom hH hj hs
  refine ((hF j).mem_preimage_basicOpen_iff φ (hφ j) hG hj).2 ?_
  have h3 := (hF j).chartHom_scale hG hc (by rw [pow_one, one_smul]; exact hH.mem)
  rw [h3, X.basicOpen_mul] at h2
  exact h2.2

include T in
/-- The preimage of an open set that no translation leaves is invariant. -/
theorem preimage_eq_of_forall_le {D : X.Opens}
    (h : ∀ t : Multiplicative M →* k, (T.τ t).hom ⁻¹ᵁ D ≤ D) (t : Multiplicative M →* k) :
    (T.τ t).hom ⁻¹ᵁ D = D := by
  refine le_antisymm (h t) fun y hy ↦ h (t.comp (invMonoidHom (α := Multiplicative M))) ?_
  change (T.τ (t.comp (invMonoidHom (α := Multiplicative M)))).hom ((T.τ t).hom y) ∈ D
  rw [T.τ_inv t y]
  exact hy

end TorusData

end AlgebraicGeometry
