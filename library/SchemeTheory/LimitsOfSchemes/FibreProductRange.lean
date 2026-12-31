/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxFinish/StageOpenImmersion.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxClose/FibreProductRange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.Chart
public import SchemeTheory.LimitsOfSchemes.LimitApproxFinish.FibreProductColimit
public import SchemeTheory.LimitsOfSchemes.NoetherianApproximation.FibreProductOpenImmersion

/-!
# The image of an open immersion from a cartesian square of rings

In a cartesian square of rings, a finite union of standard opens of `Spec R'` which come from
`Spec B'` and over which `B ⟶ R` is an isomorphism maps by an open immersion to `Spec B'`
([Stacks, Tag 01Z9]). Its image is the union of the corresponding standard opens.

## Main results

* `AlgebraicGeometry.opensRange_iSup_basicOpen_comp_SpecMap_of_isPullback`: the image.
* `AlgebraicGeometry.opensRange_iSup_basicOpen_comp_SpecMap_snd`: the image for the fibre product
  `DCAG.FibreProduct.obj`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {K : Type u} [Category.{u} K] {F : K ⥤ CommRingCat.{u}} {R : CommRingCat.{u}}
  (τ : F ⟶ (Functor.const K).obj R) {B : CommRingCat.{u}} (s : B ⟶ R)

/-- Let `D(g_l)` be finitely many standard opens of `Spec B` on which `B_{g_l} → R_{s(g_l)}` is an
isomorphism, and let `f_l` lift `s(g_l)` to the stage `i`. Then the union of the `D(f_l)` in
`Spec R_i` maps by an open immersion to the spectrum of `B ×_R R_i`. -/
lemma isOpenImmersion_spec_fibreProduct_of_app_eq {n : ℕ} (g : Fin n → B) (i : K)
    (f : Fin n → F.obj i) (hf : ∀ l, τ.app i (f l) = s (g l))
    (hloc : ∀ l, Function.Bijective (Localization.awayMap s.hom (g l))) :
    IsOpenImmersion ((⨆ l, PrimeSpectrum.basicOpen (f l) : (Spec (F.obj i)).Opens).ι ≫
      Spec.map (DCAG.FibreProduct.snd s (τ.app i))) := by
  have hcart : IsPullback
      (CommRingCat.ofHom (DCAG.FibreProduct.fst s (τ.app i)).hom)
      (CommRingCat.ofHom (DCAG.FibreProduct.snd s (τ.app i)).hom)
      (CommRingCat.ofHom s.hom) (CommRingCat.ofHom (τ.app i).hom) := by
    simpa using DCAG.FibreProduct.isPullback s (τ.app i)
  simpa using isOpenImmersion_iSup_basicOpen_comp_SpecMap_of_isPullback
    s.hom (DCAG.FibreProduct.fst s (τ.app i)).hom
    (DCAG.FibreProduct.snd s (τ.app i)).hom (τ.app i).hom hcart f g hf hloc

end AlgebraicGeometry

namespace AlgebraicGeometry

section Abstract

variable {B R B' R' : Type u} [CommRing B] [CommRing R] [CommRing B'] [CommRing R']
  (s : B →+* R) (p : B' →+* B) (r : B' →+* R') (t : R' →+* R)
  (hcart : IsPullback (CommRingCat.ofHom p) (CommRingCat.ofHom r)
    (CommRingCat.ofHom s) (CommRingCat.ofHom t))

include hcart

/-- A cartesian square of rings commutes on elements. -/
lemma apply_comm_of_isPullback (b : B') : s (p b) = t (r b) :=
  congrArg (fun k : B' →+* R ↦ k b)
    (by simpa using congrArg CommRingCat.Hom.hom hcart.w)

/-- In a cartesian square of rings, if one side becomes bijective after localization at an element
of the upper left corner, so does the opposite side (compare [Stacks, Tag 01Z8]). -/
lemma bijective_awayMap_of_isPullback (b : B')
    (hloc : Function.Bijective (Localization.awayMap s (p b))) :
    Function.Bijective (Localization.awayMap r b) := by
  have hlocPB := RingFibreProduct.isPullback_localization_away s t p r hcart b (p b)
    (r b) rfl rfl (apply_comm_of_isPullback s p r t hcart b)
  have hs : IsIso (CommRingCat.ofHom (Localization.awayMap s (p b))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hloc
  have haway := hlocPB.isIso_snd_of_isIso
  have hmap : Localization.awayMap r b =
      Localization.awayLift ((algebraMap R' (Localization.Away (r b))).comp r) b
        (IsLocalization.Away.algebraMap_isUnit (r b)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers b)
    ext x
    simp [Localization.awayMap, IsLocalization.Away.map, Localization.awayLift]
  exact (ConcreteCategory.isIso_iff_bijective _).1 (by simpa only [hmap] using haway)

/-- In a cartesian square of rings, let `q i` be elements of the upper left corner at which the
opposite side becomes an isomorphism. The image in `Spec B'` of the union of the standard opens of
their images in `R'` is the union of the `D(q i)`. -/
theorem opensRange_iSup_basicOpen_comp_SpecMap_of_isPullback {n : ℕ} (q : Fin n → B')
    (hloc : ∀ i, Function.Bijective (Localization.awayMap s (p (q i)))) :
    haveI := isOpenImmersion_iSup_basicOpen_comp_SpecMap_of_isPullback s p r t hcart
      (fun i ↦ r (q i)) (fun i ↦ p (q i))
      (fun i ↦ (apply_comm_of_isPullback s p r t hcart (q i)).symm) hloc
    ((⨆ i, PrimeSpectrum.basicOpen (r (q i)) : (Spec (.of R')).Opens).ι ≫
        Spec.map (CommRingCat.ofHom r)).opensRange =
      (⨆ i, PrimeSpectrum.basicOpen (q i) : (Spec (.of B')).Opens) := by
  have hoi := isOpenImmersion_iSup_basicOpen_comp_SpecMap_of_isPullback s p r t hcart
    (fun i ↦ r (q i)) (fun i ↦ p (q i))
    (fun i ↦ (apply_comm_of_isPullback s p r t hcart (q i)).symm) hloc
  refine le_antisymm (fun y hy ↦ ?_) (iSup_le fun i y hy ↦ ?_)
  · obtain ⟨x, rfl⟩ := Scheme.Hom.mem_opensRange.mp hy
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.2
    exact Opens.mem_iSup.mpr ⟨i, (SpecMap_preimage_basicOpen (CommRingCat.ofHom r) (q i)).ge hi⟩
  · have hbij := bijective_awayMap_of_isPullback s p r t hcart (q i) (hloc i)
    have hoi' := isOpenImmersion_basicOpen_ι_comp_SpecMap r (q i) hbij
    rw [← opensRange_basicOpen_ι_comp_SpecMap r (q i) hbij] at hy
    obtain ⟨z, rfl⟩ := Scheme.Hom.mem_opensRange.mp hy
    have hle : (PrimeSpectrum.basicOpen (r (q i)) : (Spec (.of R')).Opens) ≤
        (⨆ i, PrimeSpectrum.basicOpen (r (q i)) : (Spec (.of R')).Opens) :=
      le_iSup (fun i ↦ (PrimeSpectrum.basicOpen (r (q i)) : (Spec (.of R')).Opens)) i
    have hfac : (Spec (.of R')).homOfLE hle ≫
        (⨆ i, PrimeSpectrum.basicOpen (r (q i)) : (Spec (.of R')).Opens).ι ≫
          Spec.map (CommRingCat.ofHom r) =
        Scheme.Opens.ι (X := Spec (.of R')) (PrimeSpectrum.basicOpen (r (q i))) ≫
          Spec.map (CommRingCat.ofHom r) := Scheme.homOfLE_ι_assoc _ _ _
    exact Scheme.Hom.mem_opensRange.mpr ⟨(Spec (.of R')).homOfLE hle z,
      congrArg (fun k : Scheme.Opens.toScheme (X := Spec (.of R'))
        (PrimeSpectrum.basicOpen (r (q i))) ⟶ Spec (.of B') ↦ k z) hfac⟩

end Abstract

/-- Let `B ⟶ R` and `R' ⟶ R` be ring maps. The image of the open immersion
`⋃ₗ D(fₗ) ⟶ Spec (B ×_R R')`, `fₗ ∈ R'` ([Stacks, Tag 01Z9]), is the union of the standard opens of
the compatible pairs. -/
theorem opensRange_iSup_basicOpen_comp_SpecMap_snd {B R R' : CommRingCat.{u}} (s : B ⟶ R)
    (t : R' ⟶ R) {n : ℕ} (g : Fin n → B) (f : Fin n → R') (hf : ∀ l, s (g l) = t (f l))
    (hloc : ∀ l, Function.Bijective (Localization.awayMap s.hom (g l)))
    (_hoi : IsOpenImmersion ((⨆ l, PrimeSpectrum.basicOpen (f l) : (Spec R').Opens).ι ≫
      Spec.map (DCAG.FibreProduct.snd s t))) :
    ((⨆ l, PrimeSpectrum.basicOpen (f l) : (Spec R').Opens).ι ≫
        Spec.map (DCAG.FibreProduct.snd s t)).opensRange =
      (⨆ l, PrimeSpectrum.basicOpen (DCAG.FibreProduct.mk s t (g l) (f l) (hf l)) :
        (Spec (DCAG.FibreProduct.obj s t)).Opens) := by
  have hcart : IsPullback (CommRingCat.ofHom (DCAG.FibreProduct.fst s t).hom)
      (CommRingCat.ofHom (DCAG.FibreProduct.snd s t).hom)
      (CommRingCat.ofHom s.hom) (CommRingCat.ofHom t.hom) := by
    simpa using DCAG.FibreProduct.isPullback s t
  simpa using opensRange_iSup_basicOpen_comp_SpecMap_of_isPullback s.hom
    (DCAG.FibreProduct.fst s t).hom (DCAG.FibreProduct.snd s t).hom t.hom hcart
    (fun l ↦ DCAG.FibreProduct.mk s t (g l) (f l) (hf l)) (fun l ↦ hloc l)

end AlgebraicGeometry
