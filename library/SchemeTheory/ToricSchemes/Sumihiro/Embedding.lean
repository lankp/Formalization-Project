/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.WeilDivisor.TorusSections
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# The immersion into projective space given by rational functions

Rational functions `h j` and affine opens `V i` covering `X`, with linear forms `F i` such that
the quotients `h j / F i (h)` are regular on `V i` and generate its coordinate ring, give an
immersion of `X` into projective space.

## Main definitions

* `AlgebraicGeometry.IsChartForm`: the quotients of the `h j` by a linear form are regular on an
  open set.
* `AlgebraicGeometry.IsChartForm.toProj`: the morphism of such a chart to projective space.

## Main results

* `AlgebraicGeometry.IsChartForm.exists_isImmersion`: the morphisms of the charts glue to an
  immersion into projective space.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2.
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)

## Tags

ample sheaf, immersion, projective space
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial HomogeneousLocalization

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]

/-- The rational function given by a function on a nonempty open. -/
noncomputable def ratOfSection (W : X.Opens) (hW : genericPoint X ∈ W) :
    Γ(X, W) →+* X.GenericFunctions :=
  RingHom.pi fun ζ ↦ (X.presheaf.germ W ζ.1 (by
    have h : ζ.1 = genericPoint X := by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using ζ.2
    exact Eq.mpr (congrArg (· ∈ W) h) hW)).hom

theorem ratOfSection_apply (W : X.Opens) (hW : genericPoint X ∈ W) (a : Γ(X, W))
    (ζ : genericPoints X) (h : ζ.1 ∈ W) : ratOfSection W hW a ζ = X.presheaf.germ W ζ.1 h a :=
  (rfl)

theorem ratOfSection_injective (W : X.Opens) (hW : genericPoint X ∈ W) :
    Function.Injective (ratOfSection W hW) := fun a b h ↦ by
  have : Nonempty W := ⟨⟨_, hW⟩⟩
  exact germ_injective_of_isIntegral X (genericPoint X) (U := W) hW
    (congrFun h ⟨genericPoint X, Scheme.genericPoint_mem_genericPoints _⟩)

theorem ratOfSection_res {W W' : X.Opens} (hW : genericPoint X ∈ W) (hW' : genericPoint X ∈ W')
    (h : W' ≤ W) (a : Γ(X, W)) :
    ratOfSection W' hW' (X.presheaf.map (homOfLE h).op a) = ratOfSection W hW a :=
  funext fun _ ↦ X.presheaf.germ_res_apply _ _ _ _

/-- The constants as rational functions. -/
noncomputable def ratOfBase (f : X ⟶ Spec (.of k)) : k →+* X.GenericFunctions :=
  (ratOfSection ⊤ trivial).comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

section Charts

attribute [local instance] MvPolynomial.gradedAlgebra

variable {N : Type u} (f : X ⟶ Spec (.of k)) (h : N → X.GenericFunctions)

/-- The evaluation of polynomials in the homogeneous coordinates at the functions `h j`. -/
noncomputable abbrev evalRat : MvPolynomial N k →+* X.GenericFunctions :=
  eval₂Hom (ratOfBase f) h

/-- The graded evaluation, whose kernel is the homogeneous ideal of the closure of the image. -/
noncomputable abbrev evalGraded : MvPolynomial N k →+* Polynomial X.GenericFunctions :=
  eval₂Hom (Polynomial.C.comp (ratOfBase f)) fun j ↦ Polynomial.C (h j) * Polynomial.X

theorem evalGraded_of_mem {d : ℕ} {a : MvPolynomial N k} (ha : a ∈ homogeneousSubmodule N k d) :
    evalGraded f h a = Polynomial.C (evalRat f h a) * Polynomial.X ^ d := by
  rw [mem_homogeneousSubmodule] at ha
  conv_lhs => rw [a.as_sum]
  conv_rhs => rw [a.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hd : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact ha (mem_support_iff.1 hm)
  simp only [eval₂Hom_monomial, RingHom.comp_apply, map_mul, mul_assoc]
  congr 1
  rw [← hd, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]

/-- The kernel of the graded evaluation is homogeneous. -/
theorem evalRat_homogeneousComponent_eq_zero {p : MvPolynomial N k}
    (hp : evalGraded f h p = 0) (d : ℕ) : evalRat f h (homogeneousComponent d p) = 0 := by
  have key : evalGraded f h p =
      ∑ i ∈ Finset.range (p.totalDegree + 1),
        Polynomial.C (evalRat f h (homogeneousComponent i p)) * Polynomial.X ^ i := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ evalGraded_of_mem f h (homogeneousComponent_mem _ _)
  by_cases hd : d ∈ Finset.range (p.totalDegree + 1)
  · have h1 := congrArg (fun q ↦ q.coeff d) (key.symm.trans hp)
    simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      ite_eq_left hd, Polynomial.coeff_zero] using h1
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using hd), map_zero]

/-- The polynomials `a` with `a (h) / v` regular on `W`. -/
noncomputable def regularQuotients (W : X.Opens) (hW : genericPoint X ∈ W)
    (v : X.GenericFunctions) : Submodule k (MvPolynomial N k) where
  carrier := {a | ∃ r : Γ(X, W), ratOfSection W hW r * v = evalRat f h a}
  zero_mem' := ⟨0, by rw [map_zero, zero_mul, map_zero]⟩
  add_mem' := fun ⟨r, hr⟩ ⟨s, hs⟩ ↦ ⟨r + s, by rw [map_add, add_mul, hr, hs, map_add]⟩
  smul_mem' c a := fun ⟨r, hr⟩ ↦ by
    refine ⟨X.presheaf.map (homOfLE le_top).op (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) * r, ?_⟩
    have h1 : ratOfSection W hW
        (X.presheaf.map (homOfLE le_top).op (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) =
          ratOfBase f c :=
      ratOfSection_res (W := ⊤) trivial hW le_top _
    rw [map_mul, h1, mul_assoc, hr, Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq,
        eval₂Hom_C]

theorem exists_of_mem_regularQuotients {W : X.Opens} {hW : genericPoint X ∈ W}
    {v : X.GenericFunctions} {a : MvPolynomial N k} (ha : a ∈ regularQuotients f h W hW v) :
    ∃ r : Γ(X, W), ratOfSection W hW r * v = evalRat f h a :=
  ha

/-- The constants of an open set as rational functions. -/
theorem ratOfSection_appTop (W : X.Opens) (hW : genericPoint X ∈ W) (c : k) :
    ratOfSection W hW (X.presheaf.map (homOfLE le_top).op
      (f.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) = ratOfBase f c :=
  ratOfSection_res (W := ⊤) trivial hW le_top _

theorem mul_mem_regularQuotients {W : X.Opens} {hW : genericPoint X ∈ W}
    {v w : X.GenericFunctions} {a b : MvPolynomial N k} (ha : a ∈ regularQuotients f h W hW v)
    (hb : b ∈ regularQuotients f h W hW w) : a * b ∈ regularQuotients f h W hW (v * w) := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  exact ⟨r * s, by rw [map_mul, map_mul, ← hr, ← hs]; ring⟩

/-- A homogeneous polynomial of degree `d`, divided by `G ^ d`, is regular where the `h j / G`
are. -/
theorem mem_regularQuotients_pow {W : X.Opens} {hW : genericPoint X ∈ W}
    {G : X.GenericFunctions} (hG : ∀ j, ∃ r : Γ(X, W), ratOfSection W hW r * G = h j) {d : ℕ}
    {a : MvPolynomial N k} (ha : a ∈ homogeneousSubmodule N k d) :
    a ∈ regularQuotients f h W hW (G ^ d) := by
  rw [← homogeneousSubmodule_one_pow] at ha
  induction d generalizing a with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span] at ha
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    refine Submodule.smul_mem _ c ⟨1, by rw [map_one, pow_zero, _root_.one_mul, map_one]⟩
  | succ d ih =>
    rw [pow_succ] at ha ⊢
    refine Submodule.mul_induction_on ha (fun x hx y hy ↦ ?_) fun x y hx hy ↦ add_mem hx hy
    refine mul_mem_regularQuotients f h (ih hx) ?_
    rw [homogeneousSubmodule_one_eq_span_X] at hy
    refine (Submodule.span_le.2 ?_ : _ ≤ regularQuotients f h W hW G) hy
    rintro _ ⟨j, rfl⟩
    obtain ⟨r, hr⟩ := hG j
    exact ⟨r, by rw [hr, eval₂Hom_X']⟩

/-- The ring map of a chart: `a / f₀ ^ d ↦ a (h) / f₀ (h) ^ d`. -/
theorem exists_chartHom {W : X.Opens} (hW : genericPoint X ∈ W) {e : ℕ} {f₀ : MvPolynomial N k}
    (hf : f₀ ∈ homogeneousSubmodule N k e) (hu : IsUnit (evalRat f h f₀))
    (hreg : ∀ d, ∀ a ∈ homogeneousSubmodule N k (d • e),
      a ∈ regularQuotients f h W hW (evalRat f h f₀ ^ d)) :
    ∃ ψ : Away (homogeneousSubmodule N k) f₀ →+* Γ(X, W),
      ∀ d (a : MvPolynomial N k) (ha : a ∈ homogeneousSubmodule N k (d • e)),
        ratOfSection W hW (ψ (Away.mk _ hf d a ha)) * evalRat f h f₀ ^ d = evalRat f h a := by
  set ev := IsLocalization.Away.lift (S := Localization.Away f₀) f₀ (g := evalRat f h) hu
    with hev
  set φ : Away (homogeneousSubmodule N k) f₀ →+* X.GenericFunctions :=
    ev.comp (algebraMap _ (Localization.Away f₀)) with hφ
  have hval (d a) (ha : a ∈ homogeneousSubmodule N k (d • e)) :
      φ (Away.mk _ hf d a ha) * evalRat f h f₀ ^ d = evalRat f h a := by
    have h1 : algebraMap _ (Localization.Away f₀) (Away.mk _ hf d a ha) =
        Localization.mk a ⟨f₀ ^ d, pow_mem (Submonoid.mem_powers f₀) d⟩ := Away.val_mk (n := d)
            (hf := hf) (x := a) (hx := ha)
    rw [hφ, RingHom.comp_apply, h1, Localization.mk_eq_mk', hev, ← map_pow,
      ← IsLocalization.Away.lift_eq (S := Localization.Away f₀) f₀ (g := evalRat f h) hu,
      ← map_mul, IsLocalization.mk'_spec, IsLocalization.Away.lift_eq]
  have hrange (y) : φ y ∈ (ratOfSection W hW).range := by
    obtain ⟨d, a, ha, rfl⟩ := Away.mk_surjective (homogeneousSubmodule N k) hf y
    obtain ⟨r, hr⟩ := hreg d a ha
    exact ⟨r, (hu.pow d).mul_right_cancel (hr.trans (hval d a ha).symm)⟩
  let E := RingEquiv.ofBijective (ratOfSection W hW).rangeRestrict
    ⟨fun a b hab ↦ ratOfSection_injective W hW (congrArg Subtype.val hab),
      (ratOfSection W hW).rangeRestrict_surjective⟩
  refine ⟨E.symm.toRingHom.comp (φ.codRestrict _ hrange), fun d a ha ↦ ?_⟩
  have h2 : ratOfSection W hW (E.symm (φ.codRestrict _ hrange (Away.mk _ hf d a ha))) =
      φ (Away.mk _ hf d a ha) :=
    congrArg Subtype.val (E.apply_symm_apply (φ.codRestrict _ hrange (Away.mk _ hf d a ha)))
  change ratOfSection W hW (E.symm (φ.codRestrict _ hrange (Away.mk _ hf d a ha))) * _ = _
  rw [h2]
  exact hval d a ha

/-- The quotients `h j / G` are regular on `W`, where `G` is the value of the linear form `F`. -/
structure IsChartForm (W : X.Opens) (F : MvPolynomial N k) : Prop where
  /-- The open set is nonempty. -/
  genericPoint_mem : genericPoint X ∈ W
  /-- The form is linear. -/
  mem : F ∈ homogeneousSubmodule N k 1
  /-- The form does not vanish on `X`. -/
  ne_zero : evalRat f h F ≠ 0
  /-- The quotients of the coordinates by the form are regular. -/
  regular : ∀ j, ∃ r : Γ(X, W), ratOfSection W genericPoint_mem r * evalRat f h F = h j

variable {f h}

theorem IsChartForm.isUnit {W : X.Opens} {F : MvPolynomial N k} (hF : IsChartForm f h W F) :
    IsUnit (evalRat f h F) := by
  have hne : ∀ ζ, evalRat f h F ζ ≠ 0 := fun ζ hz ↦ hF.ne_zero (by
    funext ζ'
    have h1 := ζ'.2
    have h2 := ζ.2
    simp only [genericPoints_eq_singleton, Set.mem_singleton_iff] at h1 h2
    obtain rfl : ζ' = ζ := Subtype.ext (h1.trans h2.symm)
    exact hz)
  refine Pi.isUnit_iff.2 fun ζ ↦ ?_
  have hfield : IsField (X.presheaf.stalk ζ.1) := by
    have h2 : ζ.1 = genericPoint X := by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using ζ.2
    exact Eq.mpr (congrArg (fun p ↦ IsField (X.presheaf.stalk p)) h2)
      (Field.toIsField X.functionField)
  obtain ⟨w, hw⟩ := hfield.mul_inv_cancel (hne ζ)
  exact IsUnit.of_mul_eq_one w hw

/-- The ring map `k[x]_(F) → Γ(X, W)` of a chart. -/
theorem IsChartForm.exists_chartHom {W : X.Opens} {F : MvPolynomial N k}
    (hF : IsChartForm f h W F) :
    ∃ ψ : Away (homogeneousSubmodule N k) F →+* Γ(X, W),
      ∀ d (a : MvPolynomial N k) (ha : a ∈ homogeneousSubmodule N k (d • 1)),
        ratOfSection W hF.genericPoint_mem (ψ (Away.mk _ hF.mem d a ha)) * evalRat f h F ^ d =
          evalRat f h a :=
  AlgebraicGeometry.exists_chartHom f h hF.genericPoint_mem hF.mem hF.isUnit fun d _ ha ↦
    mem_regularQuotients_pow f h hF.regular (by simpa using ha)

/-- The chosen ring map of a chart. -/
noncomputable def IsChartForm.chartHom {W : X.Opens} {F : MvPolynomial N k}
    (hF : IsChartForm f h W F) : Away (homogeneousSubmodule N k) F →+* Γ(X, W) :=
  hF.exists_chartHom.choose

theorem IsChartForm.ratOfSection_chartHom {W : X.Opens} {F : MvPolynomial N k}
    (hF : IsChartForm f h W F) (d : ℕ) (a : MvPolynomial N k)
    (ha : a ∈ homogeneousSubmodule N k (d • 1)) :
    ratOfSection W hF.genericPoint_mem (hF.chartHom (Away.mk _ hF.mem d a ha)) *
      evalRat f h F ^ d = evalRat f h a :=
  hF.exists_chartHom.choose_spec d a ha

/-- The morphism `W → Proj k[x]` of a chart. -/
noncomputable def IsChartForm.toProj {W : X.Opens} {F : MvPolynomial N k}
    (hF : IsChartForm f h W F) :
    W.toScheme ⟶ Proj (homogeneousSubmodule N k : ℕ → Submodule k (MvPolynomial N k)) :=
  W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom hF.chartHom) ≫
    Proj.awayι (homogeneousSubmodule N k) F hF.mem one_pos

theorem IsChartForm.toProj_eq {W : X.Opens} {F : MvPolynomial N k} (hF : IsChartForm f h W F) :
    hF.toProj = W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom hF.chartHom) ≫
      Proj.awayι (homogeneousSubmodule N k) F hF.mem one_pos :=
  (rfl)

/-- On a smaller open set, the morphism of a chart is that of the product of the two forms. -/
theorem IsChartForm.homOfLE_toProj {W W' : X.Opens} (le : W' ≤ W) {F G x : MvPolynomial N k}
    (hF : IsChartForm f h W F) (hW' : genericPoint X ∈ W') (hG : G ∈ homogeneousSubmodule N k 1)
    (hx : x = F * G) (hxm : x ∈ homogeneousSubmodule N k (1 + 1))
    {ψ : Away (homogeneousSubmodule N k) x →+* Γ(X, W')}
    (hu : IsUnit (evalRat f h G))
    (hψ : ∀ d (a : MvPolynomial N k) (ha : a ∈ homogeneousSubmodule N k (d • (1 + 1))),
      ratOfSection W' hW' (ψ (Away.mk _ hxm d a ha)) *
        evalRat f h x ^ d = evalRat f h a) :
    X.homOfLE le ≫ hF.toProj =
      W'.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ψ) ≫
        Proj.awayι (homogeneousSubmodule N k) x hxm (by lia) := by
  have hcomp : ψ.comp (awayMap (homogeneousSubmodule N k) hG (x := x) hx) =
      (X.presheaf.map (homOfLE le).op).hom.comp hF.chartHom := by
    ext z
    refine ratOfSection_injective W' hW' ?_
    obtain ⟨d, a, ha, rfl⟩ := Away.mk_surjective (homogeneousSubmodule N k) hF.mem z
    rw [RingHom.comp_apply, RingHom.comp_apply]
    change ratOfSection W' hW' (ψ (awayMap (homogeneousSubmodule N k) hG (x := x) hx
      (Away.mk _ hF.mem d a ha))) = ratOfSection W' hW'
        (X.presheaf.map (homOfLE le).op (hF.chartHom (Away.mk _ hF.mem d a ha)))
    rw [ratOfSection_res hF.genericPoint_mem hW' le, awayMap_mk]
    have hux : evalRat f h x = evalRat f h F * evalRat f h G := by rw [hx, map_mul]
    refine ((hux ▸ hF.isUnit.mul hu : IsUnit (evalRat f h x)).pow d).mul_right_cancel ?_
    have h1 := hψ d (a * G ^ d) (by
      rw [smul_add]
      exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded d hG))
    rw [h1, hux, mul_pow, ← mul_assoc, hF.ratOfSection_chartHom, map_mul, map_pow]
  unfold IsChartForm.toProj
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc W' W le,
    ← Proj.SpecMap_awayMap_awayι (homogeneousSubmodule N k) hF.mem one_pos hG (x := x) hx,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  congr 3
  exact CommRingCat.hom_ext hcomp.symm

private theorem IsChartForm.regular_of_le {W W' : X.Opens} {F : MvPolynomial N k}
    (hF : IsChartForm f h W F) (le : W' ≤ W) (hW' : genericPoint X ∈ W') (j : N) :
    ∃ r : Γ(X, W'), ratOfSection W' hW' r * evalRat f h F = h j := by
  obtain ⟨r, hr⟩ := hF.regular j
  exact ⟨X.presheaf.map (homOfLE le).op r, by
    rw [ratOfSection_res hF.genericPoint_mem hW' le, hr]⟩

/-- The morphisms of two charts agree on the intersection. -/
theorem IsChartForm.toProj_compatible {W W' : X.Opens} {F G : MvPolynomial N k}
    (hF : IsChartForm f h W F) (hG : IsChartForm f h W' G) :
    X.homOfLE (inf_le_left : W ⊓ W' ≤ W) ≫ hF.toProj =
      X.homOfLE (inf_le_right : W ⊓ W' ≤ W') ≫ hG.toProj := by
  have hmem : genericPoint X ∈ W ⊓ W' := ⟨hF.genericPoint_mem, hG.genericPoint_mem⟩
  have key : ∀ d, ∀ a ∈ homogeneousSubmodule N k (d • (1 + 1)),
      a ∈ regularQuotients f h (W ⊓ W') hmem (evalRat f h (F * G) ^ d) := by
    intro d a ha
    have hF' := hF.regular_of_le inf_le_left hmem
    have hG' := hG.regular_of_le inf_le_right hmem
    -- `a / F ^ 2d` is regular, and so is `(F / G) ^ d`
    have h1 := mem_regularQuotients_pow f h hF' (d := d + d) (a := a)
      (by rwa [smul_add, Nat.smul_one_eq_cast, Nat.cast_id] at ha)
    have h2 : F ^ d ∈ regularQuotients f h (W ⊓ W') hmem (evalRat f h G ^ d) :=
      mem_regularQuotients_pow f h hG' (by
        simpa using SetLike.pow_mem_graded d hF.mem)
    obtain ⟨r, hr⟩ := h1
    obtain ⟨s, hs⟩ := h2
    rw [map_pow] at hs
    refine ⟨r * s, ?_⟩
    rw [map_mul, map_mul, ← hr, pow_add (evalRat f h F)]
    calc ratOfSection (W ⊓ W') hmem r * ratOfSection (W ⊓ W') hmem s *
          (evalRat f h F * evalRat f h G) ^ d
        = ratOfSection (W ⊓ W') hmem r * evalRat f h F ^ d *
          (ratOfSection (W ⊓ W') hmem s * evalRat f h G ^ d) := by rw [mul_pow]; ring
      _ = _ := by rw [hs, mul_assoc]
  have hxm : F * G ∈ homogeneousSubmodule N k (1 + 1) := SetLike.mul_mem_graded hF.mem hG.mem
  obtain ⟨ψ, hψ⟩ := AlgebraicGeometry.exists_chartHom f h hmem hxm
    (by rw [map_mul]; exact hF.isUnit.mul hG.isUnit) key
  rw [hF.homOfLE_toProj inf_le_left hmem hG.mem rfl hxm hG.isUnit hψ,
    hG.homOfLE_toProj inf_le_right hmem hF.mem (mul_comm F G) hxm hF.isUnit hψ]

theorem IsChartForm.surjective_chartHom {W : X.Opens} {F : MvPolynomial N k}
    (hF : IsChartForm f h W F) (S : Set Γ(X, W))
    (hS : Subring.closure (Set.range (fun c ↦
      f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of k)).inv c)) ∪ S) = ⊤)
    (hmem : ∀ r ∈ S, ∃ d, ∃ a ∈ homogeneousSubmodule N k (d • 1),
      ratOfSection W hF.genericPoint_mem r * evalRat f h F ^ d = evalRat f h a) :
    Function.Surjective hF.chartHom := by
  have key (r : Γ(X, W)) (d : ℕ) (a : MvPolynomial N k)
      (ha : a ∈ homogeneousSubmodule N k (d • 1))
      (e : ratOfSection W hF.genericPoint_mem r * evalRat f h F ^ d = evalRat f h a) :
      r ∈ hF.chartHom.range :=
    ⟨Away.mk _ hF.mem d a ha, ratOfSection_injective W hF.genericPoint_mem
      ((hF.isUnit.pow d).mul_right_cancel ((hF.ratOfSection_chartHom d a ha).trans e.symm))⟩
  have hle : Subring.closure (Set.range (fun c ↦
      f.appLE ⊤ W le_top ((Scheme.ΓSpecIso (.of k)).inv c)) ∪ S) ≤ hF.chartHom.range := by
    refine Subring.closure_le.2 (Set.union_subset ?_ fun r hr ↦ ?_)
    · rintro _ ⟨c, rfl⟩
      refine key _ 0 (C c) (by rw [zero_nsmul]; exact isHomogeneous_C _ _) ?_
      rw [pow_zero, _root_.mul_one, eval₂Hom_C]
      exact ratOfSection_res (W := ⊤) trivial hF.genericPoint_mem le_top _
    · obtain ⟨d, a, ha, e⟩ := hmem r hr
      exact key r d a ha e
  exact fun r ↦ hle (hS ▸ Subring.mem_top r)

variable {ι : Type*} {V : ι → X.Opens} {F : ι → MvPolynomial N k}

/-- The morphisms of the charts glue. -/
theorem IsChartForm.exists_toProj (hF : ∀ i, IsChartForm f h (V i) (F i)) (hV : ⨆ i, V i = ⊤) :
    ∃ φ : X ⟶ Proj (homogeneousSubmodule N k : ℕ → Submodule k (MvPolynomial N k)),
      ∀ i, (V i).ι ≫ φ = (hF i).toProj := by
  let 𝒰 := X.openCoverOfIsOpenCover V hV
  have compat (i j : ι) : pullback.fst (V i).ι (V j).ι ≫ (hF i).toProj =
      pullback.snd (V i).ι (V j).ι ≫ (hF j).toProj := by
    have P := isPullback_opens_inf (V i) (V j)
    rw [← cancel_epi P.isoPullback.hom, P.isoPullback_hom_fst_assoc,
      P.isoPullback_hom_snd_assoc]
    exact (hF i).toProj_compatible (hF j)
  exact ⟨𝒰.glueMorphisms (fun i ↦ (hF i).toProj) compat,
    fun i ↦ 𝒰.ι_glueMorphisms (fun i ↦ (hF i).toProj) compat i⟩

/-- A morphism given on an affine chart `V` by the chart is a closed immersion over `D₊(F)` when
`V` is the preimage of `D₊(F)` and the quotients generate the functions on `V`. -/
theorem IsChartForm.isClosedImmersion_morphismRestrict {W : X.Opens} {F : MvPolynomial N k}
    (hF : IsChartForm f h W F)
    (φ : X ⟶ Proj (homogeneousSubmodule N k : ℕ → Submodule k (MvPolynomial N k)))
    (hφ : W.ι ≫ φ = hF.toProj)
    (hpre : φ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule N k) F = W)
    (haff : IsAffineOpen W) (hsurj : Function.Surjective hF.chartHom) :
    IsClosedImmersion (φ ∣_ Proj.basicOpen (homogeneousSubmodule N k) F) := by
  set 𝒜 : ℕ → Submodule k (MvPolynomial N k) := homogeneousSubmodule N k with h𝒜
  have : IsAffine W := haff
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom hF.chartHom)) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have hfac : φ ∣_ Proj.basicOpen 𝒜 F = (X.isoOfEq hpre).hom ≫ W.toSpecΓ ≫
      Spec.map (CommRingCat.ofHom hF.chartHom) ≫
        (Proj.basicOpenIsoSpec 𝒜 F hF.mem one_pos).inv := by
    rw [← cancel_mono (Proj.basicOpen 𝒜 F).ι, morphismRestrict_ι, Category.assoc,
      Category.assoc, Category.assoc, Proj.basicOpenIsoSpec_inv_ι,
      ← show hF.toProj = W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom hF.chartHom) ≫
        Proj.awayι 𝒜 F hF.mem one_pos from rfl, ← hφ, Scheme.isoOfEq_hom_ι_assoc]
  rw [hfac]
  have : IsIso W.toSpecΓ := haff.isoSpec_hom ▸ inferInstance
  infer_instance

private theorem IsChartForm.preimage_basicOpen_eq (hF : ∀ i, IsChartForm f h (V i) (F i))
    (hV : ⨆ i, V i = ⊤)
    (hloc : ∀ i j (r : Γ(X, V j)), ratOfSection (V j) (hF j).genericPoint_mem r *
      evalRat f h (F j) = evalRat f h (F i) → X.basicOpen r ≤ V i)
    (φ : X ⟶ Proj (homogeneousSubmodule N k : ℕ → Submodule k (MvPolynomial N k)))
    (hφ : ∀ i, (V i).ι ≫ φ = (hF i).toProj) (i : ι) :
    φ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule N k) (F i) = V i := by
  set 𝒜 : ℕ → Submodule k (MvPolynomial N k) := homogeneousSubmodule N k with h𝒜
  have hchart (i) (x : V i) : φ x.1 = (hF i).toProj x :=
    congrArg (fun g : (V i).toScheme ⟶ Proj 𝒜 ↦ g x) (hφ i)
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1
      (show x ∈ ⨆ j, V j from hV ▸ trivial)
    have hr := (hF j).ratOfSection_chartHom 1
      (F i ^ 1) (by simpa using (hF i).mem)
    have hmem : (⟨x, hj⟩ : V j) ∈ (V j).toSpecΓ ⁻¹ᵁ (Spec.map (CommRingCat.ofHom
        (hF j).chartHom) ⁻¹ᵁ (Proj.awayι 𝒜 (F j) (hF j).mem one_pos ⁻¹ᵁ
          Proj.basicOpen 𝒜 (F i))) := by
      change (hF j).toProj ⟨x, hj⟩ ∈ Proj.basicOpen 𝒜 (F i)
      rw [← hchart]
      exact hx
    rw [Proj.awayι_preimage_basicOpen 𝒜 (hF j).mem one_pos (hF i).mem one_pos] at hmem
    have h2 : (⟨x, hj⟩ : V j) ∈ (V j).toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen
        ((hF j).chartHom (Away.isLocalizationElem (hF j).mem (hF i).mem)) := hmem
    rw [Scheme.Opens.toSpecΓ_preimage_basicOpen] at h2
    refine hloc i j _ ?_ h2
    rw [pow_one (evalRat f h (F j)), map_pow, pow_one (evalRat f h (F i))] at hr
    exact hr
  · change φ x ∈ Proj.basicOpen 𝒜 (F i)
    rw [hchart i ⟨x, hx⟩, ← Proj.opensRange_awayι 𝒜 (F i) (hF i).mem one_pos]
    exact ⟨_, rfl⟩

private theorem IsChartForm.isImmersion_of_preimage_basicOpen
    (hF : ∀ i, IsChartForm f h (V i) (F i)) (hV : ⨆ i, V i = ⊤) (haff : ∀ i, IsAffineOpen (V i))
    (hsurj : ∀ i, Function.Surjective (hF i).chartHom)
    (φ : X ⟶ Proj (homogeneousSubmodule N k : ℕ → Submodule k (MvPolynomial N k)))
    (hφ : ∀ i, (V i).ι ≫ φ = (hF i).toProj)
    (hpre : ∀ i, φ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule N k) (F i) = V i) :
    IsImmersion φ := by
  set 𝒜 : ℕ → Submodule k (MvPolynomial N k) := homogeneousSubmodule N k with h𝒜
  set U : (Proj 𝒜).Opens := ⨆ i, Proj.basicOpen 𝒜 (F i) with hU
  have hUtop : φ ⁻¹ᵁ U = ⊤ := by
    rw [hU, Scheme.Hom.preimage_iSup]
    exact (iSup_congr hpre).trans hV
  have hcl : IsClosedImmersion (φ ∣_ U) := by
    have hcov : ⨆ i, U.ι ⁻¹ᵁ Proj.basicOpen 𝒜 (F i) = ⊤ := by
      rw [← Scheme.Hom.preimage_iSup, ← hU, Scheme.Opens.ι_preimage_self]
    refine IsZariskiLocalAtTarget.of_iSup_eq_top _ hcov fun i ↦ ?_
    have hle : Proj.basicOpen 𝒜 (F i) ≤ U := le_iSup (fun i ↦ Proj.basicOpen 𝒜 (F i)) i
    refine (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
      (morphismRestrictRestrict φ U _)).2 ?_
    refine (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
      (morphismRestrictEq φ (show U.ι ''ᵁ (U.ι ⁻¹ᵁ Proj.basicOpen 𝒜 (F i)) =
        Proj.basicOpen 𝒜 (F i) by
          rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
            inf_eq_right.2 hle]))).2 ?_
    exact IsChartForm.isClosedImmersion_morphismRestrict (hF i) φ (hφ i) (hpre i) (haff i)
      (hsurj i)
  have hιiso : IsIso (φ ⁻¹ᵁ U).ι := by
    rw [hUtop]
    exact (X.topIso).isIso_hom
  have hfac : φ = inv (φ ⁻¹ᵁ U).ι ≫ (φ ∣_ U) ≫ U.ι := by
    rw [morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  rw [hfac]
  infer_instance

/-- The morphism to projective space is an immersion when the charts are affine, their functions
are generated by the quotients, and `V i` is the set where the `i`-th form generates. -/
theorem IsChartForm.exists_isImmersion (hF : ∀ i, IsChartForm f h (V i) (F i))
    (hV : ⨆ i, V i = ⊤) (haff : ∀ i, IsAffineOpen (V i))
    (hloc : ∀ i j (r : Γ(X, V j)), ratOfSection (V j) (hF j).genericPoint_mem r *
      evalRat f h (F j) = evalRat f h (F i) → X.basicOpen r ≤ V i)
    (hsurj : ∀ i, Function.Surjective (hF i).chartHom) :
    ∃ φ : X ⟶ Proj (homogeneousSubmodule N k : ℕ → Submodule k (MvPolynomial N k)),
      IsImmersion φ ∧ (∀ i, (V i).ι ≫ φ = (hF i).toProj) ∧
        ∀ i, φ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule N k) (F i) = V i := by
  obtain ⟨φ, hφ⟩ := IsChartForm.exists_toProj hF hV
  set 𝒜 : ℕ → Submodule k (MvPolynomial N k) := homogeneousSubmodule N k with h𝒜
  have hpre (i) : φ ⁻¹ᵁ Proj.basicOpen 𝒜 (F i) = V i :=
    IsChartForm.preimage_basicOpen_eq hF hV hloc φ hφ i
  exact ⟨φ, IsChartForm.isImmersion_of_preimage_basicOpen hF hV haff hsurj φ hφ hpre, hφ, hpre⟩

end Charts

end AlgebraicGeometry
