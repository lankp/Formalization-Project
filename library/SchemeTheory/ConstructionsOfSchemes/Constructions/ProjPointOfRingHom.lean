/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjPointOfRingHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Dominant
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.Varieties.NoetherianDimensionOne.GloballyGenerated

/-!
# Points of `Proj` with values in a ring

Let `A` be a graded ring, `φ : A →+* B` a ring map and `t` a homogeneous element of positive
degree with `φ t` a unit.  Then `φ` induces `A_{(t)} → B`, `a / tⁿ ↦ φ(a) φ(t)⁻ⁿ`, and hence a
morphism `Spec B ⟶ Proj A` through the chart `D₊(t) = Spec A_{(t)}`.

## Main definitions

* `DCAG.ProjPoint.awayEval`: the map `A_{(t)} → B` induced by `φ`.
* `DCAG.ProjPoint.point`: the morphism `Spec B ⟶ Proj A`.
* `DCAG.ProjPoint.glue`: the morphism out of `Proj A` glued from compatible morphisms out of
  standard charts.

## Main results

* `DCAG.ProjPoint.point_indep`: the point does not depend on `t`.
* `DCAG.ProjPoint.SpecMap_comp_point`: points are natural in `B`.
* `DCAG.ProjPoint.point_comp_toSpecZero`: the composite with `Proj A ⟶ Spec A₀` is given by `φ` on
  `A₀`.
* `DCAG.ProjPoint.point_eq_of_scale`: the point does not change if `φ` is multiplied in degree `n`
  by the `n`-th power of a unit.
* `DCAG.ProjPoint.hom_ext_of_point`: morphisms out of `Proj A` are equal if they agree on a point
  that is generic on the charts.
* `DCAG.ProjPoint.point_comp_glue`: the composite of a point with a glued morphism.

## References

* [Stacks Project, Tag 01M3](https://stacks.math.columbia.edu/tag/01M3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u

namespace DCAG.ProjPoint

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜] {B : Type u} [CommRing B]

/-- An element `y` with `y * vⁿ = 1` is `v⁻¹ ^ n`. -/
private theorem eq_val_inv_pow_of_mul_eq_one {C : Type u} [CommRing C] (v : Cˣ) (n : ℕ) {y : C}
    (h : y * (v : C) ^ n = 1) : y = ↑(v⁻¹ ^ n) := by
  rw [← Units.val_pow_eq_pow_val, mul_comm] at h
  rw [inv_pow]
  exact Units.eq_inv_of_mul_eq_one_left h

/-- For a unit `x`, `x⁻¹ ^ n * x ^ n = 1`. -/
private theorem val_inv_pow_mul_pow {C : Type u} [CommRing C] {x : C} (hx : IsUnit x) (n : ℕ) :
    (↑(hx.unit⁻¹ ^ n) : C) * x ^ n = 1 := by
  rw [show x ^ n = ↑(hx.unit ^ n) by simp, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]

/-- The ring map `A_{(t)} → B` induced by a ring map `φ : A →+* B` with `φ t` a unit. -/
def awayEval (φ : A →+* B) (t : A) (hu : IsUnit (φ t)) : Away 𝒜 t →+* B :=
  (IsLocalization.Away.lift t hu).comp (algebraMap (Away 𝒜 t) (Localization.Away t))

/-- The value of `awayEval` on a fraction `a / tⁿ`. -/
theorem awayEval_mk (φ : A →+* B) {t : A} (hu : IsUnit (φ t)) {d : ℕ} (htd : t ∈ 𝒜 d)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) :
    awayEval 𝒜 φ t hu (Away.mk 𝒜 htd n a ha) = φ a * ↑(hu.unit⁻¹ ^ n) := by
  simp only [awayEval, RingHom.coe_comp, Function.comp_apply,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  rw [IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  change φ a = φ (t ^ n) * (φ a * ↑(hu.unit⁻¹ ^ n))
  rw [map_pow, mul_left_comm, mul_comm (φ t ^ n), val_inv_pow_mul_pow, mul_one]

/-- The morphism `Spec B ⟶ Proj A` determined by `φ : A →+* B` through the chart `D₊(t)`. -/
def point (φ : A →+* B) (t : A) {d : ℕ} (htd : t ∈ 𝒜 d) (hd : 0 < d) (hu : IsUnit (φ t)) :
    Spec (.of B) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (awayEval 𝒜 φ t hu)) ≫ Proj.awayι 𝒜 t htd hd

/-- Equal elements `t` give equal points. -/
theorem point_congr (φ : A →+* B) {t t' : A} (h : t = t') {d : ℕ} (htd : t ∈ 𝒜 d)
    (htd' : t' ∈ 𝒜 d) (hd : 0 < d) (hu : IsUnit (φ t)) (hu' : IsUnit (φ t')) :
    point 𝒜 φ t htd hd hu = point 𝒜 φ t' htd' hd hu' := by
  subst h
  rfl

/-- Equal ring maps give equal points. -/
theorem point_congr_ringHom {φ φ' : A →+* B} (h : φ = φ') (t : A) {d : ℕ} (htd : t ∈ 𝒜 d)
    (hd : 0 < d) (hu : IsUnit (φ t)) (hu' : IsUnit (φ' t)) :
    point 𝒜 φ t htd hd hu = point 𝒜 φ' t htd hd hu' := by
  subst h
  rfl

/-- The point does not depend on the degree named for `t`. -/
private theorem point_congr_deg (φ : A →+* B) {t : A} {d d' : ℕ} (h : d = d') (htd : t ∈ 𝒜 d)
    (htd' : t ∈ 𝒜 d') (hd : 0 < d) (hd' : 0 < d') (hu : IsUnit (φ t)) :
    point 𝒜 φ t htd hd hu = point 𝒜 φ t htd' hd' hu := by
  subst h
  rfl

/-- The map `A_{(t)} → A_{(t t')}` is compatible with the maps to `B` induced by `φ`. -/
theorem awayEval_comp_awayMap (φ : A →+* B) {t t' : A} {d d' : ℕ} (htd : t ∈ 𝒜 d)
    (htd' : t' ∈ 𝒜 d') (hu : IsUnit (φ t)) (hux : IsUnit (φ (t * t'))) :
    (awayEval 𝒜 φ (t * t') hux).comp (awayMap 𝒜 htd' (x := t * t') rfl) =
      awayEval 𝒜 φ t hu := by
  ext x
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 htd x
  rw [RingHom.comp_apply, awayMap_mk, awayEval_mk, awayEval_mk, map_mul, map_pow, mul_assoc]
  congr 1
  refine eq_val_inv_pow_of_mul_eq_one hu.unit n ?_
  have h1 : (↑(hux.unit⁻¹ ^ n) : B) * (φ t ^ n * φ t' ^ n) = 1 := by
    rw [← mul_pow, ← map_mul]
    exact val_inv_pow_mul_pow hux n
  rw [IsUnit.unit_spec]
  linear_combination h1

/-- The points through `D₊(t)` and through `D₊(t t')` are equal. -/
theorem point_eq_point_mul (φ : A →+* B) {t t' : A} {d d' : ℕ} (htd : t ∈ 𝒜 d)
    (htd' : t' ∈ 𝒜 d') (hd : 0 < d) (hu : IsUnit (φ t)) (hu' : IsUnit (φ t')) :
    point 𝒜 φ t htd hd hu =
      point 𝒜 φ (t * t') (SetLike.mul_mem_graded htd htd') (hd.trans_le (d.le_add_right d'))
        (by rw [map_mul]; exact hu.mul hu') := by
  have hux : IsUnit (φ (t * t')) := by simpa only [map_mul] using hu.mul hu'
  rw [point, point, ← awayEval_comp_awayMap 𝒜 φ htd htd' hu hux, CommRingCat.ofHom_comp,
    Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]

/-- The point does not depend on the chart. -/
theorem point_indep (φ : A →+* B) {t t' : A} {d d' : ℕ} (htd : t ∈ 𝒜 d) (htd' : t' ∈ 𝒜 d')
    (hd : 0 < d) (hd' : 0 < d') (hu : IsUnit (φ t)) (hu' : IsUnit (φ t')) :
    point 𝒜 φ t htd hd hu = point 𝒜 φ t' htd' hd' hu' := by
  rw [point_eq_point_mul 𝒜 φ htd htd' hd hu hu', point_eq_point_mul 𝒜 φ htd' htd hd' hu' hu]
  have hux : IsUnit (φ (t * t')) := by simpa only [map_mul] using hu.mul hu'
  rw [point_congr 𝒜 φ (mul_comm t t') _
    (by rw [mul_comm]; exact SetLike.mul_mem_graded htd htd') _ hux
    (by rw [mul_comm]; exact hux)]
  exact point_congr_deg 𝒜 φ (add_comm d d') _ _ _ _ _

/-- Points are natural in the ring of values. -/
theorem SpecMap_comp_point {C : Type u} [CommRing C] (g : B →+* C) (φ : A →+* B) (t : A)
    {d : ℕ} (htd : t ∈ 𝒜 d) (hd : 0 < d) (hu : IsUnit (φ t)) :
    Spec.map (CommRingCat.ofHom g) ≫ point 𝒜 φ t htd hd hu =
      point 𝒜 (g.comp φ) t htd hd (hu.map g) := by
  have key : g.comp (awayEval 𝒜 φ t hu) = awayEval 𝒜 (g.comp φ) t (hu.map g) := by
    ext x
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 htd x
    rw [RingHom.comp_apply, awayEval_mk, awayEval_mk, map_mul, RingHom.comp_apply]
    congr 1
    refine eq_val_inv_pow_of_mul_eq_one _ n ?_
    rw [IsUnit.unit_spec, RingHom.comp_apply, ← map_pow, ← map_mul, val_inv_pow_mul_pow,
      map_one]
  rw [point, point, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, key]

/-- For a graded ring map `f`, the map `A_{(s)} → A'_{(f s)}` is compatible with the maps to `B`
induced by `φ ∘ f` and by `φ`. -/
theorem awayEval_comp_awayMapOfGraded {A' τ : Type u} [CommRing A'] [SetLike τ A']
    [AddSubgroupClass τ A'] {ℬ : ℕ → τ} [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (φ : A' →+* B) {s : A} {d : ℕ} (hs : s ∈ 𝒜 d) (hu : IsUnit (φ (f s))) :
    (awayEval ℬ φ (f s) hu).comp (Away.map f s) =
      awayEval 𝒜 (φ.comp (f : A →+* A')) s hu := by
  ext x
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hs x
  rw [RingHom.comp_apply, Away.map_mk, awayEval_mk]
  exact (awayEval_mk 𝒜 (φ.comp (f : A →+* A')) hu hs n a ha).symm

/-- The map `awayEval` is `φ` on elements of degree zero. -/
theorem awayEval_fromZeroRingHom (φ : A →+* B) (t : A) {d : ℕ} (htd : t ∈ 𝒜 d)
    (hu : IsUnit (φ t)) (a : 𝒜 0) :
    awayEval 𝒜 φ t hu (fromZeroRingHom 𝒜 (Submonoid.powers t) a) = φ (a : A) := by
  have : fromZeroRingHom 𝒜 (Submonoid.powers t) a =
      Away.mk 𝒜 htd 0 (a : A) (by simp) := by
    ext
    change (HomogeneousLocalization.mk ⟨0, a, 1, one_mem _⟩).val = _
    rw [HomogeneousLocalization.val_mk, Away.val_mk]
    congr 1
    ext
    simp
  rw [this, awayEval_mk, pow_zero, Units.val_one, mul_one]

/-- The composite of a point with `Proj A ⟶ Spec A₀` is given by `φ` on `A₀`. -/
theorem point_comp_toSpecZero (φ : A →+* B) (t : A) {d : ℕ} (htd : t ∈ 𝒜 d) (hd : 0 < d)
    (hu : IsUnit (φ t)) :
    point 𝒜 φ t htd hd hu ≫ Proj.toSpecZero 𝒜 =
      Spec.map (CommRingCat.ofHom (φ.comp (algebraMap (𝒜 0) A))) := by
  have key : (awayEval 𝒜 φ t hu).comp (fromZeroRingHom 𝒜 (Submonoid.powers t)) =
      φ.comp (algebraMap (𝒜 0) A) :=
    RingHom.ext (awayEval_fromZeroRingHom 𝒜 φ t htd hu)
  rw [point, Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp, ← CommRingCat.ofHom_comp, key]

/-- The image of `a / fⁿ` under `A_{(f)} → A_{(x)}`, `x = f g`, is `a wⁿ` in `A_x`, for `w` the
inverse of `f`. -/
theorem val_awayMap_mk {f g x : A} {d m' : ℕ} (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 m') (hx : x = f * g)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) (w : Localization.Away x)
    (hw : algebraMap A (Localization.Away x) f * w = 1) :
    (awayMap 𝒜 hg hx (Away.mk 𝒜 hf n a ha)).val = algebraMap A _ a * w ^ n := by
  rw [val_awayMap]
  exact Localization.awayLift_mk _ _ _ _ hw n

/-- If `φ' = μⁿ φ` in degree `n` for a unit `μ`, then `φ` and `φ'` determine the same point. -/
theorem point_eq_of_scale {φ φ' : A →+* B} (μ : Bˣ)
    (hφ : ∀ (n : ℕ) (a : A), a ∈ 𝒜 n → φ' a = (μ : B) ^ n * φ a) (t : A) {d : ℕ}
    (htd : t ∈ 𝒜 d) (hd : 0 < d) (hu : IsUnit (φ t)) (hu' : IsUnit (φ' t)) :
    point 𝒜 φ t htd hd hu = point 𝒜 φ' t htd hd hu' := by
  have key : awayEval 𝒜 φ t hu = awayEval 𝒜 φ' t hu' := by
    ext x
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 htd x
    rw [awayEval_mk, awayEval_mk, hφ _ a ha]
    have h1 := val_inv_pow_mul_pow hu' n
    rw [show φ' t ^ n = (μ : B) ^ (n * d) * φ t ^ n by
      rw [hφ d t htd, mul_pow, ← pow_mul, mul_comm d n]] at h1
    have h2 : (μ : B) ^ (n * d) * ↑(hu'.unit⁻¹ ^ n) = ↑(hu.unit⁻¹ ^ n) :=
      eq_val_inv_pow_of_mul_eq_one hu.unit n (by rw [IsUnit.unit_spec]; linear_combination h1)
    rw [← h2]
    ring
  rw [point, point, key]

/-- The map from `A_{(t)}` to the total ring of fractions of `A` is injective. -/
theorem injective_awayEval_algebraMap (t : A)
    (hu : IsUnit (algebraMap A (FractionRing A) t)) :
    Function.Injective (awayEval 𝒜 (algebraMap A (FractionRing A)) t hu) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_zero]
  have hx' : IsLocalization.Away.lift t hu x.val = 0 := hx
  generalize x.val = y at hx' ⊢
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) y
  rw [IsLocalization.Away.lift, IsLocalization.lift_mk'_spec, mul_zero] at hx'
  rw [(IsFractionRing.injective A (FractionRing A)) (hx'.trans (map_zero _).symm)]
  exact IsLocalization.mk'_zero s

/-- Let `φ : A →+* L` be a ring map to a domain that sends each `t i` of a family spanning the
irrelevant ideal to a unit, with `A_{(t i)} → L` injective.  Two morphisms `Proj A ⟶ Z` over a
separated `Z ⟶ S` are equal if they agree on the points determined by `φ` through all charts
`D₊(t i)`. -/
theorem hom_ext_of_point {Z S : Scheme.{u}} (s : Z ⟶ S) [IsSeparated s]
    {f g : Proj 𝒜 ⟶ Z} (hfg : f ≫ s = g ≫ s) {ι : Type*} (t : ι → A) {m : ι → ℕ}
    (ht : ∀ i, t i ∈ 𝒜 (m i)) (hm : ∀ i, 0 < m i)
    (hspan : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Ideal.span (Set.range t))
    {L : Type u} [CommRing L] [IsDomain L] (φ : A →+* L) (hu : ∀ i, IsUnit (φ (t i)))
    (hinj : ∀ i, Function.Injective (awayEval 𝒜 φ (t i) (hu i)))
    (h : ∀ i, point 𝒜 φ (t i) (ht i) (hm i) (hu i) ≫ f = point 𝒜 φ (t i) (ht i) (hm i) (hu i) ≫ g) :
    f = g := by
  refine (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜 t ht hm hspan).openCover.hom_ext _ _
    (fun (i : ι) ↦ ?_)
  change Proj.awayι 𝒜 (t i) (ht i) (hm i) ≫ f = Proj.awayι 𝒜 (t i) (ht i) (hm i) ≫ g
  have : IsDomain (Away 𝒜 (t i)) := (hinj i).isDomain _
  have : IsDominant (Spec.map (CommRingCat.ofHom (awayEval 𝒜 φ (t i) (hu i)))) :=
    isDominant_Spec_map_of_injective (CommRingCat.ofHom (awayEval 𝒜 φ (t i) (hu i))) (hinj i)
  refine ext_of_isDominant_of_isSeparated s ?_ (Spec.map (CommRingCat.ofHom
    (awayEval 𝒜 φ (t i) (hu i)))) ?_
  · simp only [Category.assoc, hfg]
  · simpa only [point, Category.assoc] using h i

section Glue

variable {Z : Scheme.{u}} {ι : Type*} (t : ι → A) {m : ι → ℕ} (ht : ∀ i, t i ∈ 𝒜 (m i))
  (hm : ∀ i, 0 < m i) (hspan : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Ideal.span (Set.range t))
  (c : ∀ i, Spec (.of (Away 𝒜 (t i))) ⟶ Z)
  (hc : ∀ i j, Spec.map (CommRingCat.ofHom (awayMap 𝒜 (ht j) (rfl : t i * t j = t i * t j))) ≫
      c i = Spec.map (CommRingCat.ofHom (awayMap 𝒜 (ht i) (mul_comm (t i) (t j)))) ≫ c j)

/-- The morphism `Proj A ⟶ Z` glued from morphisms `Spec A_{(t i)} ⟶ Z`, for a family `t` spanning
the irrelevant ideal, that agree on `Spec A_{(t i t j)}`. -/
def glue : Proj 𝒜 ⟶ Z :=
  (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜 t ht hm hspan).openCover.glueMorphisms c
    (fun (i j : ι) ↦ by
      change Limits.pullback.fst (Proj.awayι 𝒜 (t i) (ht i) (hm i))
          (Proj.awayι 𝒜 (t j) (ht j) (hm j)) ≫ c i =
        Limits.pullback.snd (Proj.awayι 𝒜 (t i) (ht i) (hm i))
          (Proj.awayι 𝒜 (t j) (ht j) (hm j)) ≫ c j
      rw [← cancel_epi (Proj.pullbackAwayιIso 𝒜 (ht i) (hm i) (ht j) (hm j) rfl).inv]
      change (Proj.pullbackAwayιIso 𝒜 (ht i) (hm i) (ht j) (hm j) rfl).inv ≫
          Limits.pullback.fst _ _ ≫ c i =
        (Proj.pullbackAwayιIso 𝒜 (ht i) (hm i) (ht j) (hm j) rfl).inv ≫
          Limits.pullback.snd _ _ ≫ c j
      rw [Proj.pullbackAwayιIso_inv_fst_assoc, Proj.pullbackAwayιIso_inv_snd_assoc]
      exact hc i j)

/-- The glued morphism restricts to the given morphism on each chart. -/
theorem awayι_glue (i : ι) :
    Proj.awayι 𝒜 (t i) (ht i) (hm i) ≫ glue 𝒜 t ht hm hspan c hc = c i :=
  (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜 t ht hm hspan).openCover.ι_glueMorphisms _ _ i

/-- The composite of a point with a glued morphism is given by the morphism on its chart. -/
theorem point_comp_glue (φ : A →+* B) (i : ι) (hu : IsUnit (φ (t i))) :
    point 𝒜 φ (t i) (ht i) (hm i) hu ≫ glue 𝒜 t ht hm hspan c hc =
      Spec.map (CommRingCat.ofHom (awayEval 𝒜 φ (t i) hu)) ≫ c i := by
  rw [point, Category.assoc, awayι_glue]

end Glue

end DCAG.ProjPoint
