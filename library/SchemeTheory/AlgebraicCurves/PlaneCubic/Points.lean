/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/WeierstrassCubicPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, texts, proofs, imports.
-/
module

public import SchemeTheory.AlgebraicCurves.PlaneCubic.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjGlobalSectionsAppTop.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.FromGlobalSections
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.HomogeneousRescale

/-!
# Points of a plane Weierstrass cubic with values in a ring

Let $E = \operatorname{Proj} R[x, y, z]/(F)$ be the plane cubic of a Weierstrass equation over a
commutative ring $R$, and write $t_0, t_1, t_2$ for $x, y, z$.

## Main definitions

* `WeierstrassCurve.PlaneCubic.point`: the morphism $\operatorname{Spec} S \to E$ of a ring
  homomorphism $R[x, y, z]/(F) \to S$ under which the coordinates generate the unit ideal.
* `WeierstrassCurve.PlaneCubic.awayι`, `WeierstrassCurve.PlaneCubic.basicOpen`: the standard charts
  $D_+(t_i)$ and the standard opens $D_+(f)$ of $E$.
* `WeierstrassCurve.PlaneCubic.awayLift`: the homomorphism $R[x, y, z]/(F)_{(t_i)} \to S$ with
  $p / t_i^k \mapsto \kappa(p)$, for $\kappa$ with $\kappa(t_i) = 1$.
* `WeierstrassCurve.PlaneCubic.awayCoord`: the coordinate $t_j / t_i$ of the chart $D_+(t_i)$.

## Main results

* `Proj.fromOfGlobalSections_eq_SpecMap_awayι`: a morphism to `Proj` for which a
  homogeneous element becomes $1$ factors through the chart of this element.
* `WeierstrassCurve.PlaneCubic.point_planeCubicToSpec`: the structure morphism of a point.
* `WeierstrassCurve.PlaneCubic.eval₂_awayCoord`: a homogeneous polynomial of degree $k$ in the
  coordinates $t_j / t_i$ is the fraction $P / t_i^k$.
* `WeierstrassCurve.PlaneCubic.awayLift_bijective`: a criterion for `awayLift` to be bijective.

## References

* [Stacks Project, Tag 072S](https://stacks.math.columbia.edu/tag/072S)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

universe u

/-! ### Morphisms to `Proj` through a standard chart -/

namespace AlgebraicGeometry.Proj

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- For `κ` with `κ t = 1`, the homomorphism `(A_t)₀ → S` sends `p / tᵏ` to `κ p`. -/
private theorem awayLift_comp_algebraMap_mk {S : Type*} [CommRing S] (κ : A →+* S) {t : A} {d : ℕ}
    (hd : t ∈ 𝒜 d) (h : κ t = 1) (k : ℕ) (p : A) (hp : p ∈ 𝒜 (k • d)) :
    ((Localization.awayLift κ t (h ▸ isUnit_one)).comp
      (algebraMap (Away 𝒜 t) (Localization.Away t))) (Away.mk 𝒜 hd k p hp) = κ p := by
  rw [RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  simpa using Localization.awayLift_mk κ t p 1 (by rw [h, one_mul]) k

/-- The inclusion of a basic open of an affine scheme, through the spectrum of its sections. -/
private theorem basicOpen_ι_eq {S : Type u} [CommRing S] (s : Γ(Spec (CommRingCat.of S), ⊤)) :
    (Scheme.basicOpen _ s).ι = (Scheme.basicOpen _ s).toSpecΓ ≫
      Spec.map ((Spec (CommRingCat.of S)).presheaf.map (homOfLE le_top).op) ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of S)).inv := by
  rw [← Category.assoc, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- On the basic open of `t`, the morphism to the chart of `t` given by `κ` with `κ t = 1` is the
one given by `p / tᵏ ↦ κ p`. -/
private theorem toBasicOpenOfGlobalSections_basicOpenIsoSpec_hom_eq {S : Type u} [CommRing S]
    (κ : A →+* S) {t : A} {d : ℕ} (hd : t ∈ 𝒜 d) (h0d : 0 < d) (h : κ t = 1) :
    toBasicOpenOfGlobalSections 𝒜 ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.comp κ) rfl h0d hd ≫
        (basicOpenIsoSpec 𝒜 t hd h0d).hom =
      (Scheme.basicOpen _ _).ι ≫
        Spec.map (CommRingCat.ofHom ((Localization.awayLift κ t (h ▸ isUnit_one)).comp
          (algebraMap (Away 𝒜 t) (Localization.Away t)))) := by
  rw [DCAG.ProjGlobalSectionsAppTop.toBasicOpenOfGlobalSections_basicOpenIsoSpec_hom,
    basicOpen_ι_eq, Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (DCAG.ProjGlobalSectionsAppTop.away_ringHom_ext _ hd fun k p hp ↦ ?_)
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [DCAG.ProjGlobalSectionsAppTop.projAwayHom_apply_mk_of_mul_eq_one _ _ hd k p hp (v := 1)
    (by simp [h])]
  have e := awayLift_comp_algebraMap_mk 𝒜 κ hd h k p hp
  rw [RingHom.comp_apply] at e
  rw [e, one_pow, mul_one]
  exact congrArg _ (RingHom.comp_apply _ _ _)

/-- **A morphism `Spec S ⟶ Proj 𝒜` for which a homogeneous element `t` of positive degree becomes
`1` factors through the chart of `t`.** Let `κ` be a ring homomorphism from the graded ring to `S`
with `κ t = 1`. The morphism of `κ` is that of `(A_t)₀ → S`, `p / tᵏ ↦ κ p`, followed by the open
immersion of the chart. -/
theorem fromOfGlobalSections_eq_SpecMap_awayι {S : Type u} [CommRing S] (κ : A →+* S) {t : A}
    {d : ℕ} (hd : t ∈ 𝒜 d) (h0d : 0 < d) (h : κ t = 1)
    (hκ : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.comp κ) = ⊤) :
    fromOfGlobalSections 𝒜 ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.comp κ) hκ =
      Spec.map (CommRingCat.ofHom ((Localization.awayLift κ t (h ▸ isUnit_one)).comp
        (algebraMap (Away 𝒜 t) (Localization.Away t)))) ≫ awayι 𝒜 t hd h0d := by
  let f := (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.comp κ
  have : IsIso (Scheme.basicOpen _ (f t)).ι := by
    rw [show f t = 1 by simp [f, h], Scheme.basicOpen_one, ← Scheme.topIso_hom]
    infer_instance
  refine (cancel_epi (Scheme.basicOpen _ (f t)).ι).mp ?_
  rw [DCAG.ProjGlobalSectionsAppTop.ι_comp_fromOfGlobalSections _ _ _ h0d hd,
    ← basicOpenIsoSpec_inv_ι,
    ← reassoc_of% toBasicOpenOfGlobalSections_basicOpenIsoSpec_hom_eq 𝒜 κ hd h0d h,
    Iso.hom_inv_id_assoc]

end AlgebraicGeometry.Proj

namespace WeierstrassCurve.PlaneCubic

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-! ### Homogeneous coordinates -/

/-- The class in `R[x, y, z]/(F)` of the `i`-th homogeneous coordinate. -/
abbrev coord (i : Fin 3) : CoordinateRing W := Ideal.Quotient.mk _ (X i)

/-- The homogeneous coordinates have degree one. -/
theorem coord_mem_grading (i : Fin 3) : coord W i ∈ grading W 1 :=
  DCAG.HomogeneousIdeal.mk_mem_quotientGrading _
    (by rw [mem_homogeneousSubmodule]; exact isHomogeneous_X _ _)

/-- A ring homomorphism out of `R[x, y, z]/(F)`, given by a ring homomorphism out of `R` and the
images of `x`, `y`, `z`, subject to the homogeneous Weierstrass equation. -/
def lift {S : Type*} [CommRing S] (κ : R →+* S) (v : Fin 3 → S)
    (hv : v 2 * v 1 ^ 2 + κ W.a₁ * v 0 * v 1 * v 2 + κ W.a₃ * v 1 * v 2 ^ 2 -
      (v 0 ^ 3 + κ W.a₂ * v 0 ^ 2 * v 2 + κ W.a₄ * v 0 * v 2 ^ 2 + κ W.a₆ * v 2 ^ 3) = 0) :
    CoordinateRing W →+* S :=
  Ideal.Quotient.lift _ (eval₂Hom κ v) <| by
    intro a ha
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp only [map_mul, coe_eval₂Hom, WeierstrassCurve.Projective.polynomial,
      eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    linear_combination (eval₂ κ v g) * hv

/-- `lift` on the class of a polynomial is evaluation of the polynomial. -/
theorem lift_mk {S : Type*} [CommRing S] (κ : R →+* S) (v : Fin 3 → S) (hv) (P) :
    lift W κ v hv (Ideal.Quotient.mk _ P) = eval₂ κ v P := rfl

/-! ### Points of the plane cubic with values in a ring -/

/-- If one homogeneous coordinate becomes a unit under `κ`, then the image of the irrelevant
ideal under `κ` generates the unit ideal. -/
theorem map_irrelevant_eq_top_of_isUnit {S : Type*} [CommRing S] (κ : CoordinateRing W →+* S)
    (i : Fin 3) (h : IsUnit (κ (coord W i))) :
    (HomogeneousIdeal.irrelevant (grading W)).toIdeal.map κ = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv'.mp h
  rw [← hw]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _
    (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos (coord_mem_grading W i)))

/-- The morphism `Spec S ⟶ E` given by homogeneous coordinates with values in `S`: a ring
homomorphism `κ` out of `R[x, y, z]/(F)` under which the coordinates generate the unit ideal. -/
def point {S : Type u} [CommRing S] (κ : CoordinateRing W →+* S)
    (hκ : (HomogeneousIdeal.irrelevant (grading W)).toIdeal.map κ = ⊤) :
    Spec (CommRingCat.of S) ⟶ planeCubic W :=
  Proj.fromOfGlobalSections (grading W) ((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.comp κ)
    (by rw [← Ideal.map_map, hκ, Ideal.map_top])

/-- A ring homomorphism out of `R[x, y, z]/(F)` is the evaluation of polynomials at the images of
the coordinates. -/
theorem comp_mk_eq_eval₂Hom {S : Type*} [CommRing S] (κ : CoordinateRing W →+* S) :
    κ.comp (Ideal.Quotient.mk _) =
      eval₂Hom ((κ.comp (Ideal.Quotient.mk _)).comp MvPolynomial.C) (fun i ↦ κ (coord W i)) :=
  MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- A point with values in `S` lies over `Spec S ⟶ Spec R` given by the coefficients. -/
theorem point_planeCubicToSpec {S : Type u} [CommRing S] (κ : CoordinateRing W →+* S)
    (hκ : (HomogeneousIdeal.irrelevant (grading W)).toIdeal.map κ = ⊤) :
    point W κ hκ ≫ planeCubicToSpec W =
      Spec.map (CommRingCat.ofHom (κ.comp (algebraMap R (CoordinateRing W)))) := by
  change Proj.fromOfGlobalSections _ _ _ ≫ Proj.toSpecZero (grading W) ≫
    Spec.map (CommRingCat.ofHom (toGradingZero W)) = _
  rw [Proj.fromOfGlobalSections_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : (((Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.comp κ).comp
      (algebraMap (grading W 0) (CoordinateRing W))).comp (toGradingZero W) =
      (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom.comp
        (κ.comp (algebraMap R (CoordinateRing W))) :=
    RingHom.ext fun _ ↦ rfl
  rw [this, CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, ← Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.id_comp]

/-- The ring homomorphism out of the degree-zero localization `R[x, y, z]/(F)_{(tᵢ)}` induced by
a ring homomorphism `κ` with `κ tᵢ = 1`: the fraction `p / tᵢᵏ` goes to `κ p`. -/
def awayLift {S : Type*} [CommRing S] (κ : CoordinateRing W →+* S) (i : Fin 3)
    (h : κ (coord W i) = 1) : Away (grading W) (coord W i) →+* S :=
  (Localization.awayLift κ _ (h ▸ isUnit_one)).comp
    (algebraMap _ (Localization.Away (coord W i)))

/-- `awayLift` sends the fraction `p / tᵢᵏ` to `κ p`. -/
theorem awayLift_mk {S : Type*} [CommRing S] (κ : CoordinateRing W →+* S) (i : Fin 3)
    (h : κ (coord W i) = 1) (k : ℕ) (p : CoordinateRing W) (hp : p ∈ grading W (k • 1)) :
    awayLift W κ i h (Away.mk _ (coord_mem_grading W i) k p hp) = κ p := by
  rw [awayLift, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  simpa using Localization.awayLift_mk κ _ p 1 (by rw [h, one_mul]) k

/-- The open immersion `Spec R[x, y, z]/(F)_{(tᵢ)} ⟶ E` of the standard chart `D₊(tᵢ)`. -/
def awayι (i : Fin 3) : Spec (CommRingCat.of (Away (grading W) (coord W i))) ⟶ planeCubic W :=
  Proj.awayι (grading W) (coord W i) (coord_mem_grading W i) one_pos

/-- The chart `awayι W i` is an open immersion. -/
instance instIsOpenImmersionAwayι (i : Fin 3) : IsOpenImmersion (awayι W i) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι (grading W) (coord W i) _ one_pos))

/-- The standard open `D₊(f)` of the plane cubic, for `f` in its homogeneous coordinate ring. -/
def basicOpen (f : CoordinateRing W) : (planeCubic W).Opens := Proj.basicOpen (grading W) f

/-- A point lies in `D₊(f)` when `f` is not in its homogeneous prime. -/
theorem mem_basicOpen (f : CoordinateRing W) (p : planeCubic W) :
    p ∈ basicOpen W f ↔ f ∉ (p : ProjectiveSpectrum (grading W)).asHomogeneousIdeal :=
  Iff.rfl

/-- The image of the chart `awayι W i` is `D₊(tᵢ)`. -/
theorem opensRange_awayι (i : Fin 3) : (awayι W i).opensRange = basicOpen W (coord W i) :=
  Proj.opensRange_awayι (grading W) (coord W i) _ one_pos

/-- **A point whose `i`-th homogeneous coordinate is `1` factors through the standard chart
`D₊(tᵢ)`**, as `Spec` of the ring homomorphism `awayLift` followed by `awayι`. -/
theorem point_eq_awayι {S : Type u} [CommRing S] (κ : CoordinateRing W →+* S) (i : Fin 3)
    (h : κ (coord W i) = 1)
    (hκ : (HomogeneousIdeal.irrelevant (grading W)).toIdeal.map κ = ⊤) :
    point W κ hκ = Spec.map (CommRingCat.ofHom (awayLift W κ i h)) ≫ awayι W i :=
  Proj.fromOfGlobalSections_eq_SpecMap_awayι _ κ (coord_mem_grading W i) one_pos h _

/-! ### Dehomogenization -/

/-- The constants `R → R[x, y, z]/(F)_{(tᵢ)}`. -/
def awayConst (i : Fin 3) : R →+* Away (grading W) (coord W i) :=
  (algebraMap (grading W 0) _).comp (toGradingZero W)

/-- The homogeneous coordinates have degree `1 • 1`, the degree of a fraction `tⱼ / tᵢ`. -/
theorem coord_mem_grading_smul (j : Fin 3) : coord W j ∈ grading W (1 • 1) := by
  simpa using coord_mem_grading W j

/-- The affine coordinate `tⱼ / tᵢ` of the chart `D₊(tᵢ)`. -/
def awayCoord (i j : Fin 3) : Away (grading W) (coord W i) :=
  Away.mk _ (coord_mem_grading W i) 1 (coord W j) (coord_mem_grading_smul W j)

/-- The affine coordinate `tᵢ / tᵢ` is `1`. -/
theorem awayCoord_self (i : Fin 3) : awayCoord W i i = 1 := by
  apply HomogeneousLocalization.val_injective
  simp [awayCoord]

/-- A constant of the chart `D₊(tᵢ)` is the fraction `a / tᵢ⁰`. -/
theorem awayConst_eq (i : Fin 3) (a : R) :
    awayConst W i a = Away.mk _ (coord_mem_grading W i) 0 (Ideal.Quotient.mk _ (MvPolynomial.C a))
      (DCAG.HomogeneousIdeal.mk_mem_quotientGrading _
        (by rw [mem_homogeneousSubmodule]; exact isHomogeneous_C _ _)) := by
  apply HomogeneousLocalization.val_injective
  simp only [awayConst, toGradingZero, HomogeneousLocalization.algebraMap_eq,
    HomogeneousLocalization.fromZeroRingHom, RingHom.comp_apply, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk,
    HomogeneousLocalization.Away.val_mk]
  congr 1

/-- `awayLift` sends the constant `a` to the image of `a`. -/
theorem awayLift_awayConst {S : Type*} [CommRing S] (κ : CoordinateRing W →+* S) (i : Fin 3)
    (h : κ (coord W i) = 1) (a : R) :
    awayLift W κ i h (awayConst W i a) = κ (Ideal.Quotient.mk _ (MvPolynomial.C a)) := by
  rw [awayConst_eq, awayLift_mk]

/-- `awayLift` sends the affine coordinate `tⱼ / tᵢ` to `κ tⱼ`. -/
theorem awayLift_awayCoord {S : Type*} [CommRing S] (κ : CoordinateRing W →+* S) (i : Fin 3)
    (h : κ (coord W i) = 1) (j : Fin 3) :
    awayLift W κ i h (awayCoord W i j) = κ (coord W j) :=
  awayLift_mk W κ i h 1 _ _

/-- In `R[x, y, z]/(F)_{tᵢ}` the constant `a` of the chart `D₊(tᵢ)` is `a`. -/
theorem algebraMap_awayConst (i : Fin 3) (a : R) :
    algebraMap _ (Localization.Away (coord W i)) (awayConst W i a) =
      algebraMap (CoordinateRing W) _ (algebraMap R _ a) := by
  rw [awayConst_eq, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    ← Localization.mk_one_eq_algebraMap]
  congr 1

/-- In `R[x, y, z]/(F)_{tᵢ}` the coordinate `tⱼ / tᵢ` is the product of `1 / tᵢ` and `tⱼ`. -/
theorem algebraMap_awayCoord (i j : Fin 3) :
    algebraMap _ (Localization.Away (coord W i)) (awayCoord W i j) =
      (Localization.mk 1 ⟨coord W i, 1, pow_one _⟩ : Localization.Away (coord W i)) *
        algebraMap _ _ (coord W j) := by
  simp only [HomogeneousLocalization.algebraMap_apply, awayCoord, Away.val_mk,
    ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one, pow_one]

/-- **Dehomogenization.** A homogeneous polynomial `P` of degree `k`, evaluated at the affine
coordinates `tⱼ / tᵢ` of the chart `D₊(tᵢ)`, is the fraction `P / tᵢᵏ`. -/
theorem eval₂_awayCoord (i : Fin 3) {P : MvPolynomial (Fin 3) R} {k : ℕ} (hP : P.IsHomogeneous k)
    (hp : Ideal.Quotient.mk (homogeneousIdeal W).toIdeal P ∈ grading W (k • 1)) :
    eval₂ (awayConst W i) (awayCoord W i) P =
      Away.mk _ (coord_mem_grading W i) k (Ideal.Quotient.mk _ P) hp := by
  apply HomogeneousLocalization.val_injective
  have hv : (⇑(algebraMap _ (Localization.Away (coord W i))) ∘ awayCoord W i) = fun j ↦
      (Localization.mk 1 ⟨coord W i, 1, pow_one _⟩ : Localization.Away (coord W i)) *
        algebraMap _ _ (coord W j) :=
    funext (algebraMap_awayCoord W i)
  have hc : (algebraMap _ (Localization.Away (coord W i))).comp (awayConst W i) =
      ((algebraMap (CoordinateRing W) _).comp (Ideal.Quotient.mk _)).comp MvPolynomial.C :=
    RingHom.ext (algebraMap_awayConst W i)
  have h2 := congr($(comp_mk_eq_eval₂Hom W (algebraMap _ (Localization.Away (coord W i)))) P)
  simp only [RingHom.comp_apply, coe_eval₂Hom] at h2
  rw [← HomogeneousLocalization.algebraMap_apply, MvPolynomial.eval₂_comp_left, hv,
    hP.eval₂_const_mul, Away.val_mk, hc, ← h2]
  simp only [← Localization.mk_one_eq_algebraMap, Localization.mk_pow, Localization.mk_mul,
    one_pow, one_mul, mul_one]
  exact congrArg _ (Subtype.ext (SubmonoidClass.coe_pow _ _))

/-- The affine coordinates of the chart `D₊(tᵢ)` satisfy the homogeneous Weierstrass
equation. -/
theorem awayCoord_equation (i : Fin 3) :
    awayCoord W i 2 * awayCoord W i 1 ^ 2 +
        awayConst W i W.a₁ * awayCoord W i 0 * awayCoord W i 1 * awayCoord W i 2 +
        awayConst W i W.a₃ * awayCoord W i 1 * awayCoord W i 2 ^ 2 -
      (awayCoord W i 0 ^ 3 + awayConst W i W.a₂ * awayCoord W i 0 ^ 2 * awayCoord W i 2 +
        awayConst W i W.a₄ * awayCoord W i 0 * awayCoord W i 2 ^ 2 +
        awayConst W i W.a₆ * awayCoord W i 2 ^ 3) = 0 := by
  have hF := W.toProjective.isHomogeneous_polynomial
  have hmem : Ideal.Quotient.mk (homogeneousIdeal W).toIdeal W.toProjective.polynomial ∈
      grading W (3 • 1) :=
    DCAG.HomogeneousIdeal.mk_mem_quotientGrading _ (by simpa using hF)
  have h := eval₂_awayCoord W i hF hmem
  have h0 : Ideal.Quotient.mk (homogeneousIdeal W).toIdeal W.toProjective.polynomial = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hz : Away.mk (grading W) (coord_mem_grading W i) 3 _ hmem = 0 := by
    apply HomogeneousLocalization.val_injective
    simp [h0, Localization.mk_zero]
  rw [hz] at h
  rw [← h]
  simp only [WeierstrassCurve.Projective.polynomial, eval₂_sub, eval₂_add, eval₂_mul,
    eval₂_pow, eval₂_X, eval₂_C]
  ring

/-- **The chart identification.** Let `κ` be a ring homomorphism out of `R[x, y, z]/(F)` with
`κ tᵢ = 1`, and `σ` a ring homomorphism into `R[x, y, z]/(F)_{(tᵢ)}` sending `κ tⱼ` to `tⱼ / tᵢ`
and the constants to the constants. If `σ` is a section of the induced homomorphism
`awayLift W κ i h`, then `awayLift W κ i h` is bijective. -/
theorem awayLift_bijective {S : Type*} [CommRing S] (κ : CoordinateRing W →+* S) (i : Fin 3)
    (h : κ (coord W i) = 1) (σ : S →+* Away (grading W) (coord W i))
    (hσX : ∀ j, σ (κ (coord W j)) = awayCoord W i j)
    (hσC : ∀ a, σ (κ (Ideal.Quotient.mk _ (MvPolynomial.C a))) = awayConst W i a)
    (hsec : ∀ s, awayLift W κ i h (σ s) = s) :
    Function.Bijective (awayLift W κ i h) := by
  refine ⟨Function.LeftInverse.injective (g := σ) fun z ↦ ?_, fun s ↦ ⟨σ s, hsec s⟩⟩
  obtain ⟨k, p, hp, rfl⟩ := Away.mk_surjective _ (coord_mem_grading W i) z
  rw [awayLift_mk]
  obtain ⟨P, hP, rfl⟩ := (DCAG.HomogeneousIdeal.mem_quotientGrading_iff _ p).mp hp
  rw [mem_homogeneousSubmodule, smul_eq_mul, mul_one] at hP
  have hσC' : ((σ.comp κ).comp (Ideal.Quotient.mk _)).comp MvPolynomial.C = awayConst W i :=
    RingHom.ext hσC
  have h1 := congr($(comp_mk_eq_eval₂Hom W (σ.comp κ)) P)
  simp only [RingHom.comp_apply, hσX, hσC', coe_eval₂Hom] at h1
  rw [h1]
  exact eval₂_awayCoord W i hP hp

end WeierstrassCurve.PlaneCubic
