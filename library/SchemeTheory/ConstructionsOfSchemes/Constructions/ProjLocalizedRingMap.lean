/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjLocalizedRingMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjBasicOpen

/-!
# Restriction maps between localizations at standard opens of Proj

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring and let `f`, `g` be homogeneous of positive degree with
`D₊(g) ⊆ D₊(f)`. There are canonical maps `A_f → A_g` and `A₍f₎ → A₍g₎`, and `A₍g₎` is the
localization of `A₍f₎` at the fraction `g ^ deg f / f ^ deg g`.

## Main definitions

* `ProjectiveSpectrum.localizedRingMap`: If `f` and `g` are homogeneous elements of positive degree
  and `D₊(g) ⊆ D₊(f)`, then there is a canonical `S`-algebra map `S_f → S_g`.
* `ProjectiveSpectrum.degreeZeroRingMap`: If `f` and `g` are homogeneous elements of positive degree
  and `D₊(g) ⊆ D₊(f)`, then there is a canonical `S₀`-algebra map `S_(f) → S_(g)`.
* `HomogeneousLocalization.mapIdₐ`: `HomogeneousLocalization.mapId` as a map of `𝒜 0`-algebras:
  enlarging the denominators of a degree-zero fraction fixes the elements of degree zero.

## Main results

* `ProjectiveSpectrum.val_degreeZeroRingMap`: The degree-zero localization map agrees, under the
  canonical embeddings, with the map of ordinary localizations.
* `ProjectiveSpectrum.isLocalizationAway_degreeZeroRingMap`: The degree-zero localization `S_(g)` is
  the localization of `S_(f)` at the element `g ^ d / f ^ e`, where `d` and `e` are the positive
  degrees of `f` and `g` respectively.

## References

* [Stacks Project, Tag 01M4](https://stacks.math.columbia.edu/tag/01M4)
-/

@[expose] public section

namespace HomogeneousLocalization

variable {S σ : Type*} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- `HomogeneousLocalization.mapId` as a map of `𝒜 0`-algebras: enlarging the denominators of a
degree-zero fraction fixes the elements of degree zero. -/
def mapIdₐ {x y : S} (h : Submonoid.powers x ≤ Submonoid.powers y) :
    HomogeneousLocalization.Away 𝒜 x →ₐ[𝒜 0] HomogeneousLocalization.Away 𝒜 y where
  __ := HomogeneousLocalization.mapId 𝒜 h
  commutes' z := by
    ext
    rfl

/-- Enlarging denominators commutes with the embedding of a degree-zero localization into the
ordinary localization. -/
lemma val_mapIdₐ {x y : S} (h : Submonoid.powers x ≤ Submonoid.powers y)
    (z : HomogeneousLocalization.Away 𝒜 x) :
    HomogeneousLocalization.val (mapIdₐ 𝒜 h z) =
      IsLocalization.map (M := Submonoid.powers x) (S := Localization.Away x)
        (T := Submonoid.powers y) (Localization.Away y) (RingHom.id S)
        (by intro w hw; simpa using h hw) (HomogeneousLocalization.val z) := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective z
  change HomogeneousLocalization.val
      (HomogeneousLocalization.map (.id 𝒜) (by intro w hw; simpa using h hw)
        (HomogeneousLocalization.mk c)) = _
  simp only [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk', IsLocalization.map_mk']
  change IsLocalization.mk' _ (c.num : S) _ = IsLocalization.mk' _ (c.num : S) _
  rfl

end HomogeneousLocalization

namespace ProjectiveSpectrum

section AddSubmonoidClass

variable {S σ : Type*} [CommRing S] [SetLike σ S] [AddSubmonoidClass σ S]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- If `f` and `g` are homogeneous elements of positive degree and `D₊(g) ⊆ D₊(f)`,
then there is a canonical `S`-algebra map `S_f → S_g`. -/
noncomputable def localizedRingMap (f g : S)
    (hf : ∃ d : ℕ, 0 < d ∧ f ∈ 𝒜 d) (hg : ∃ d : ℕ, 0 < d ∧ g ∈ 𝒜 d)
    (hfg : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 f) :
    Localization.Away f →ₐ[S] Localization.Away g :=
  IsLocalization.Away.liftAlgHom (f := Algebra.ofId S (Localization.Away g)) f <| by
    obtain ⟨d, hd, hf⟩ := hf
    obtain ⟨e, he, hg⟩ := hg
    obtain ⟨n, -, a, -, hga⟩ := exists_pow_eq_mul_of_basicOpen_le 𝒜 hf hd hg he hfg
    exact (IsLocalization.Away.algebraMap_isUnit_iff g).2 ⟨n, a, hga.trans (mul_comm a f)⟩

end AddSubmonoidClass

section AddSubgroupClass

variable {S σ : Type*} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The map `S_(f) → S_(g)` of a factorization `g ^ e = a * f` with `a` homogeneous: the map
`HomogeneousLocalization.awayMapₐ` to `S_(g ^ e)`, followed by that to `S_(g)`. -/
noncomputable def degreeZeroMapOfFactorization {f g a : S} {e d : ℕ}
    (ha : a ∈ 𝒜 d) (hga : g ^ e = a * f) :
    HomogeneousLocalization.Away 𝒜 f →ₐ[𝒜 0] HomogeneousLocalization.Away 𝒜 g :=
  (HomogeneousLocalization.mapIdₐ 𝒜 (Submonoid.powers_le.mpr ⟨e, rfl⟩)).comp
    (HomogeneousLocalization.awayMapₐ 𝒜 ha (by rw [mul_comm]; exact hga))

/-- The map `S_(f) → S_(g)` of a factorization is the restriction of every map of `S`-algebras
`S_f → S_g`. -/
lemma val_degreeZeroMapOfFactorization {f g a : S} {e d : ℕ}
    (ha : a ∈ 𝒜 d) (hga : g ^ e = a * f) (φ : Localization.Away f →ₐ[S] Localization.Away g)
    (z : HomogeneousLocalization.Away 𝒜 f) :
    (degreeZeroMapOfFactorization 𝒜 ha hga z).val = φ z.val := by
  rw [degreeZeroMapOfFactorization, AlgHom.comp_apply, HomogeneousLocalization.val_mapIdₐ,
    HomogeneousLocalization.awayMapₐ_apply, HomogeneousLocalization.val_awayMap,
    ← RingHom.comp_apply]
  refine DFunLike.congr_fun (g := (φ : Localization.Away f →+* Localization.Away g))
    (IsLocalization.ringHom_ext (Submonoid.powers f) ?_) z.val
  ext s
  simp

/-- If `f` and `g` are homogeneous elements of positive degree and `D₊(g) ⊆ D₊(f)`, then
there is a canonical `S₀`-algebra map `S_(f) → S_(g)`. -/
noncomputable def degreeZeroRingMap (f g : S)
    (hf : ∃ d : ℕ, 0 < d ∧ f ∈ 𝒜 d) (hg : ∃ d : ℕ, 0 < d ∧ g ∈ 𝒜 d)
    (hfg : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 f) :
    HomogeneousLocalization.Away 𝒜 f →ₐ[𝒜 0] HomogeneousLocalization.Away 𝒜 g :=
  have h := (exists_pow_eq_mul_of_basicOpen_le 𝒜 hf.choose_spec.2 hf.choose_spec.1
    hg.choose_spec.2 hg.choose_spec.1 hfg).choose_spec.2.choose_spec
  degreeZeroMapOfFactorization 𝒜 h.1.choose_spec h.2

/-- The degree-zero localization map agrees, under the canonical embeddings, with the map of
ordinary localizations. -/
theorem val_degreeZeroRingMap (f g : S)
    (hf : ∃ d : ℕ, 0 < d ∧ f ∈ 𝒜 d) (hg : ∃ d : ℕ, 0 < d ∧ g ∈ 𝒜 d)
    (hfg : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 f)
    (x : HomogeneousLocalization.Away 𝒜 f) :
    HomogeneousLocalization.val (degreeZeroRingMap 𝒜 f g hf hg hfg x) =
      localizedRingMap 𝒜 f g hf hg hfg (HomogeneousLocalization.val x) :=
  have h := (exists_pow_eq_mul_of_basicOpen_le 𝒜 hf.choose_spec.2 hf.choose_spec.1
    hg.choose_spec.2 hg.choose_spec.1 hfg).choose_spec.2.choose_spec
  val_degreeZeroMapOfFactorization 𝒜 h.1.choose_spec h.2 _ x

/-- In `S_x`, the product of `x ^ n` with `a / x ^ n` is `a`. -/
private lemma algebraMap_pow_mul_mk (x : S) (n : ℕ) (a : S) :
    algebraMap S (Localization.Away x) (x ^ n) *
      Localization.mk a (⟨x ^ n, n, rfl⟩ : Submonoid.powers x) = algebraMap S _ a := by
  rw [Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec' (M := Submonoid.powers x) _ a ⟨x ^ n, n, rfl⟩

section

variable {f g : S} {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e)
  (hfg : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 f)

/-- In `S_g`, the product of `f ^ e` with the image of `g ^ d / f ^ e` is `g ^ d`. -/
lemma algebraMap_pow_mul_val_degreeZeroRingMap :
    algebraMap S (Localization.Away g) (f ^ e) *
        (degreeZeroRingMap 𝒜 f g ⟨d, hd, hf⟩ ⟨e, he, hg⟩ hfg
          (HomogeneousLocalization.Away.isLocalizationElem hf hg)).val =
      algebraMap S (Localization.Away g) (g ^ d) := by
  rw [val_degreeZeroRingMap, ← (localizedRingMap 𝒜 f g ⟨d, hd, hf⟩ ⟨e, he, hg⟩ hfg).commutes,
    ← map_mul, HomogeneousLocalization.Away.val_mk, algebraMap_pow_mul_mk, AlgHom.commutes]

include hd he hfg in
/-- The fraction `f ^ e / g ^ d` is a unit of `S_(g)`. -/
private lemma isUnit_isLocalizationElem :
    IsUnit (HomogeneousLocalization.Away.isLocalizationElem hg hf) := by
  refine isUnit_iff_exists_inv.mpr ⟨degreeZeroRingMap 𝒜 f g ⟨d, hd, hf⟩ ⟨e, he, hg⟩ hfg
    (HomogeneousLocalization.Away.isLocalizationElem hf hg),
    HomogeneousLocalization.val_injective _ ?_⟩
  have hu : IsUnit (algebraMap S (Localization.Away g) (g ^ d)) := by
    simpa only [map_pow] using (IsLocalization.Away.algebraMap_isUnit g).pow d
  apply hu.mul_left_cancel
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_one, mul_one, ← mul_assoc,
    HomogeneousLocalization.Away.val_mk, algebraMap_pow_mul_mk,
    algebraMap_pow_mul_val_degreeZeroRingMap 𝒜 hd he hf hg hfg]

/-- The maps `S_(f) → S_(g) → S_(f * g)` compose to `HomogeneousLocalization.awayMap`. -/
private lemma awayMap_degreeZeroRingMap (z : HomogeneousLocalization.Away 𝒜 f) :
    HomogeneousLocalization.awayMap 𝒜 hf (mul_comm f g)
        (degreeZeroRingMap 𝒜 f g ⟨d, hd, hf⟩ ⟨e, he, hg⟩ hfg z) =
      HomogeneousLocalization.awayMap 𝒜 hg rfl z := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.val_awayMap, HomogeneousLocalization.val_awayMap,
    val_degreeZeroRingMap, ← AlgHom.coe_toRingHom, ← RingHom.comp_apply]
  refine DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers f) ?_) z.val
  ext s
  simp

end

/-- The degree-zero localization `S_(g)` is the localization of `S_(f)` at the element
`g ^ d / f ^ e`, where `d` and `e` are the positive degrees of `f` and `g` respectively. -/
theorem isLocalizationAway_degreeZeroRingMap (f g : S) (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e)
    (hfg : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 f) :
    letI : Algebra (HomogeneousLocalization.Away 𝒜 f)
        (HomogeneousLocalization.Away 𝒜 g) :=
      (degreeZeroRingMap 𝒜 f g ⟨d, hd, hf⟩ ⟨e, he, hg⟩ hfg).toRingHom.toAlgebra
    IsLocalization.Away
      (HomogeneousLocalization.Away.mk 𝒜 hf e (g ^ d) (by
        simpa [mul_comm] using SetLike.pow_mem_graded d hg))
      (HomogeneousLocalization.Away 𝒜 g) := by
  let β := HomogeneousLocalization.awayMap 𝒜 hf (mul_comm f g)
  have hβ : Function.Bijective β := by
    let := β.toAlgebra
    have := HomogeneousLocalization.Away.isLocalization_mul hg hf (mul_comm f g) he.ne'
    exact (IsLocalization.atUnit _ (HomogeneousLocalization.Away 𝒜 (f * g)) _
      (isUnit_isLocalizationElem 𝒜 hd he hf hg hfg)).bijective
  let := (degreeZeroRingMap 𝒜 f g ⟨d, hd, hf⟩ ⟨e, he, hg⟩ hfg).toRingHom.toAlgebra
  let := (HomogeneousLocalization.awayMap 𝒜 hg (rfl : f * g = f * g)).toAlgebra
  have := HomogeneousLocalization.Away.isLocalization_mul hf hg rfl hd.ne'
  let E : HomogeneousLocalization.Away 𝒜 g ≃ₐ[HomogeneousLocalization.Away 𝒜 f]
      HomogeneousLocalization.Away 𝒜 (f * g) :=
    { RingEquiv.ofBijective β hβ with
      commutes' := awayMap_degreeZeroRingMap 𝒜 hd he hf hg hfg }
  exact IsLocalization.isLocalization_of_algEquiv _ E.symm

end AddSubgroupClass

end ProjectiveSpectrum
