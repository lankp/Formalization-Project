/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxClose/Chart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# Chart data for a subalgebra, and the image of one standard open

Let `A ⊆ R` be a subalgebra over the integers and let `r ∈ A`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- The localization `R_r` is generated over the integers by finitely many elements each of which
has a numerator in the subalgebra `A`. -/
def HasAwayNumerators (A : Subalgebra ℤ R) (r : R) : Prop :=
  ∃ s : Finset (Localization.Away r),
    Algebra.adjoin ℤ (s : Set (Localization.Away r)) = ⊤ ∧
      ∀ x ∈ s, ∃ (a : A) (m : ℕ),
        x * algebraMap R (Localization.Away r) r ^ m =
          algebraMap R (Localization.Away r) a.1

/-- `HasAwayNumerators` is monotone in the subalgebra. -/
lemma HasAwayNumerators.mono {A B : Subalgebra ℤ R} (hAB : A ≤ B) {r : R}
    (h : HasAwayNumerators A r) : HasAwayNumerators B r := by
  obtain ⟨s, hs, hnum⟩ := h
  refine ⟨s, hs, fun x hx ↦ ?_⟩
  obtain ⟨a, m, ham⟩ := hnum x hx
  exact ⟨⟨a.1, hAB a.2⟩, m, ham⟩

/-- Under `HasAwayNumerators A r`, the map `A_r ⟶ R_r` is surjective. -/
lemma HasAwayNumerators.surjective_awayMap {A : Subalgebra ℤ R} {r : R} (hr : r ∈ A)
    (h : HasAwayNumerators A r) :
    Function.Surjective (Localization.awayMap (A.val : A →+* R) (⟨r, hr⟩ : A)) := by
  obtain ⟨s, hs, hnum⟩ := h
  let rA : A := ⟨r, hr⟩
  let f : A →ₐ[ℤ] R := { toRingHom := A.val, commutes' := fun _ ↦ rfl }
  have : IsLocalization.Away (f rA) (Localization.Away r) := by
    change IsLocalization.Away r (Localization.Away r)
    infer_instance
  let g : Localization.Away rA →ₐ[ℤ] Localization.Away r :=
    IsLocalization.Away.mapₐ (Localization.Away rA) (Localization.Away r) f rA
  have hg : g.range = ⊤ := by
    apply le_antisymm le_top
    rw [← hs]
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨a, n, hax⟩ := hnum x hx
    change x ∈ g.range
    refine ⟨algebraMap A (Localization.Away rA) a * IsLocalization.Away.invSelf rA ^ n, ?_⟩
    have hmap : g.toRingHom (algebraMap A (Localization.Away rA) a *
        IsLocalization.Away.invSelf rA ^ n) =
        algebraMap R (Localization.Away r) a.1 * IsLocalization.Away.invSelf r ^ n := by
      simp [g, f, rA, IsLocalization.Away.mapₐ, IsLocalization.Away.invSelf,
        IsLocalization.Away.map, IsLocalization.map_mk']
    rw [hmap]
    calc
      algebraMap R (Localization.Away r) a.1 * IsLocalization.Away.invSelf r ^ n =
          (x * algebraMap R (Localization.Away r) r ^ n) *
            IsLocalization.Away.invSelf r ^ n := by rw [hax]
      _ = x := by
        rw [mul_assoc, ← mul_pow]
        simp [IsLocalization.Away.mul_invSelf]
  exact (AlgHom.range_eq_top g).mp hg

/-- Under `HasAwayNumerators A r`, the map `A_r ⟶ R_r` is bijective. -/
lemma HasAwayNumerators.bijective_awayMap {A : Subalgebra ℤ R} {r : R} (hr : r ∈ A)
    (h : HasAwayNumerators A r) :
    Function.Bijective (Localization.awayMap (A.val : A →+* R) (⟨r, hr⟩ : A)) := by
  refine ⟨?_, h.surjective_awayMap hr⟩
  rw [Localization.awayMap_injective_iff]
  intro a ha
  exact ⟨0, by simpa using ha⟩

section General

variable {B' R' : Type u} [CommRing B'] [CommRing R'] (φ : B' →+* R') (q : B')

/-- If a ring map `φ : B' ⟶ R'` identifies the localizations at `q` and `φ q` by `e`, then
`D(φ q) ⟶ Spec R' ⟶ Spec B'` is `D(φ q) ≅ Spec R'_{φ q}`, followed by the spectrum of `e` and that
of the localization map of `B'`. -/
lemma basicOpen_ι_comp_SpecMap_eq (e : Localization.Away q ≃ₐ[ℤ] Localization.Away (φ q))
    (he : ∀ b : B', e (algebraMap B' (Localization.Away q) b) =
      algebraMap R' (Localization.Away (φ q)) (φ b)) :
    Scheme.Opens.ι (X := Spec (.of R')) (PrimeSpectrum.basicOpen (φ q)) ≫
        Spec.map (CommRingCat.ofHom φ) =
      (basicOpenIsoSpecAway (R := CommRingCat.of R') (φ q)).hom ≫
        Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap B' (Localization.Away q))) := by
  let eR := basicOpenIsoSpecAway (R := CommRingCat.of R') (φ q)
  let kR : R' →+* Localization.Away (φ q) := algebraMap R' (Localization.Away (φ q))
  let kB : B' →+* Localization.Away q := algebraMap B' (Localization.Away q)
  rw [← basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R')]
  change eR.hom ≫ (Spec.map (CommRingCat.ofHom kR) ≫ Spec.map (CommRingCat.ofHom φ)) =
    eR.hom ≫ (Spec.map e.toRingEquiv.toCommRingCatIso.hom ≫ Spec.map (CommRingCat.ofHom kB))
  rw [cancel_epi, ← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff]
  ext x
  exact (he x).symm

/-- The isomorphism of localizations determined by bijectivity of the away map. -/
noncomputable def awayAlgEquivOfBijective
    (hbij : Function.Bijective (Localization.awayMap φ q)) :
    Localization.Away q ≃ₐ[ℤ] Localization.Away (φ q) :=
  have : IsLocalization.Away (φ.toIntAlgHom q) (Localization.Away (φ q)) :=
    inferInstanceAs (IsLocalization.Away (φ q) (Localization.Away (φ q)))
  AlgEquiv.ofBijective (IsLocalization.Away.mapₐ (Localization.Away q)
    (Localization.Away (φ q)) φ.toIntAlgHom q) hbij

/-- `awayAlgEquivOfBijective φ q hbij` sends the image of `b : B'` in `Localization.Away q` to the
image of `φ b` in `Localization.Away (φ q)`. -/
lemma awayAlgEquivOfBijective_algebraMap
    (hbij : Function.Bijective (Localization.awayMap φ q)) (b : B') :
    awayAlgEquivOfBijective φ q hbij (algebraMap B' (Localization.Away q) b) =
      algebraMap R' (Localization.Away (φ q)) (φ b) := by
  simp [awayAlgEquivOfBijective, IsLocalization.Away.mapₐ, IsLocalization.Away.map]

/-- The factorization of `basicOpen_ι_comp_SpecMap_eq` at the isomorphism of localizations given by
bijectivity of the away map. -/
private lemma basicOpen_ι_comp_SpecMap_eq_of_bijective
    (hbij : Function.Bijective (Localization.awayMap φ q)) :
    Scheme.Opens.ι (X := Spec (.of R')) (PrimeSpectrum.basicOpen (φ q)) ≫
        Spec.map (CommRingCat.ofHom φ) =
      (basicOpenIsoSpecAway (R := CommRingCat.of R') (φ q)).hom ≫
        Spec.map (awayAlgEquivOfBijective φ q hbij).toRingEquiv.toCommRingCatIso.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap B' (Localization.Away q))) :=
  basicOpen_ι_comp_SpecMap_eq φ q _ (awayAlgEquivOfBijective_algebraMap φ q hbij)

/-- If the away map of `φ` at `q` is bijective, `D(φ q)` maps by an open immersion to `Spec B'`. -/
lemma isOpenImmersion_basicOpen_ι_comp_SpecMap
    (hbij : Function.Bijective (Localization.awayMap φ q)) :
    IsOpenImmersion (Scheme.Opens.ι (X := Spec (.of R')) (PrimeSpectrum.basicOpen (φ q)) ≫
      Spec.map (CommRingCat.ofHom φ)) := by
  rw [basicOpen_ι_comp_SpecMap_eq_of_bijective φ q hbij]
  infer_instance

/-- If the away map of `φ` at `q` is bijective, the image of `D(φ q)` in `Spec B'` is `D(q)`. -/
lemma opensRange_basicOpen_ι_comp_SpecMap
    (hbij : Function.Bijective (Localization.awayMap φ q)) :
    haveI := isOpenImmersion_basicOpen_ι_comp_SpecMap φ q hbij
    (Scheme.Opens.ι (X := Spec (.of R')) (PrimeSpectrum.basicOpen (φ q)) ≫
        Spec.map (CommRingCat.ofHom φ)).opensRange = PrimeSpectrum.basicOpen q := by
  have := isOpenImmersion_basicOpen_ι_comp_SpecMap φ q hbij
  simp only [basicOpen_ι_comp_SpecMap_eq_of_bijective φ q hbij]
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso,
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of B')]

end General

/-- Under `HasAwayNumerators A r`, the standard open `D(r)` of `Spec R` maps by an open immersion to
`Spec A`. -/
lemma HasAwayNumerators.isOpenImmersion_basicOpen_ι_comp_SpecMap_val {A : Subalgebra ℤ R}
    {r : R} (hr : r ∈ A) (h : HasAwayNumerators A r) :
    IsOpenImmersion (Scheme.Opens.ι (X := Spec (.of R)) (PrimeSpectrum.basicOpen r) ≫
      Spec.map (CommRingCat.ofHom (A.val : A →+* R))) :=
  isOpenImmersion_basicOpen_ι_comp_SpecMap (A.val : A →+* R) (⟨r, hr⟩ : A)
    (h.bijective_awayMap hr)

/-- Under `HasAwayNumerators A r`, the image in `Spec A` of the standard open `D(r)` of `Spec R` is
`D(r)`. -/
lemma HasAwayNumerators.opensRange_basicOpen_ι_comp_SpecMap_val {A : Subalgebra ℤ R} {r : R}
    (hr : r ∈ A) (h : HasAwayNumerators A r) :
    haveI := h.isOpenImmersion_basicOpen_ι_comp_SpecMap_val hr
    (Scheme.Opens.ι (X := Spec (.of R)) (PrimeSpectrum.basicOpen r) ≫
        Spec.map (CommRingCat.ofHom (A.val : A →+* R))).opensRange =
      PrimeSpectrum.basicOpen (⟨r, hr⟩ : A) :=
  opensRange_basicOpen_ι_comp_SpecMap (A.val : A →+* R) (⟨r, hr⟩ : A) (h.bijective_awayMap hr)

end AlgebraicGeometry
