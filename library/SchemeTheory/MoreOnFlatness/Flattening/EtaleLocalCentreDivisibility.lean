/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/EtaleLocalCentreDivisibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.AdmissibleExtension
public import SchemeTheory.MoreOnFlatness.Flattening.FittingIdealEtale
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.Schemes.QuasiCoherent.FiniteTypeIdealSheaf

/-!
# Ideals on the base that are divisible by given ideals on an étale covering

## Main definitions

* `DCAG.EtaleCentre.DvdNear`: the ideal `I` divides the ideal `J` on a neighbourhood of a point.

## Main results

* `DCAG.EtaleCentre.exists_forall_dvdNear_comap`: let `S` be a quasi-compact and quasi-separated
  scheme, `U` a quasi-compact open of `S` and `Iᵢ` ideals of finite presentation on finitely many
  quasi-compact étale schemes `Sᵢ` over `S`, with support outside the inverse image of `U`. There is
  an ideal `I` of finite presentation on `S` with support outside `U`, such that `Iᵢ` divides the
  inverse image of `I` near every point of `Sᵢ`.

## References

* [Stacks Project, Tag 0813](https://stacks.math.columbia.edu/tag/0813)
* [Stacks Project, Tag 0814](https://stacks.math.columbia.edu/tag/0814)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.EtaleCentre

/-! ### Divisibility near a point -/

/-- The ideal `I` divides the ideal `J` on a neighbourhood of `x`. -/
def DvdNear {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) : Prop :=
  ∃ V : X.Opens, x ∈ V ∧ I.comap V.ι ∣ J.comap V.ι

/-- If `I` divides `J`, then so do their inverse images. -/
private theorem comap_dvd_comap {X Y : Scheme.{u}} (f : Y ⟶ X) {I J : X.IdealSheafData}
    (h : I ∣ J) : I.comap f ∣ J.comap f := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K.comap f, DCAG.IdealSheaf.comap_mul _ _ _⟩

/-- An ideal that divides `J` near `x` divides `J * K` near `x`. -/
private theorem DvdNear.mul_right {X : Scheme.{u}} {I J : X.IdealSheafData} {x : X}
    (h : DvdNear I J x) (K : X.IdealSheafData) : DvdNear I (J * K) x := by
  obtain ⟨V, hx, hV⟩ := h
  exact ⟨V, hx, DCAG.IdealSheaf.comap_mul J K V.ι ▸ hV.mul_right _⟩

/-- Divisibility on an open passes to smaller opens. -/
private theorem comap_dvd_comap_of_le {X : Scheme.{u}} {I J : X.IdealSheafData} {V W : X.Opens}
    (hWV : W ≤ V) (h : I.comap V.ι ∣ J.comap V.ι) : I.comap W.ι ∣ J.comap W.ι := by
  simpa only [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι] using
    comap_dvd_comap (X.homOfLE hWV) h

/-- An ideal that divides `J` and `K` near `x` divides their sum near `x`. -/
private theorem DvdNear.sup {X : Scheme.{u}} {I J K : X.IdealSheafData} {x : X}
    (hJ : DvdNear I J x) (hK : DvdNear I K x) : DvdNear I (J ⊔ K) x := by
  obtain ⟨V, hxV, hV⟩ := hJ
  obtain ⟨W, hxW, hW⟩ := hK
  obtain ⟨A, hA⟩ := comap_dvd_comap_of_le (inf_le_left : V ⊓ W ≤ V) hV
  obtain ⟨B, hB⟩ := comap_dvd_comap_of_le (inf_le_right : V ⊓ W ≤ W) hW
  exact ⟨V ⊓ W, ⟨hxV, hxW⟩, A ⊔ B, by
    rw [Scheme.IdealSheafData.comap_sup, hA, hB]
    exact (mul_add _ _ _).symm⟩

/-- Divisibility near a point can be checked on an open subscheme. -/
private theorem DvdNear.of_comap {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    {I J : X.IdealSheafData} {y : Y} (h : DvdNear (I.comap j) (J.comap j) y) :
    DvdNear I J (j y) := by
  obtain ⟨V, hy, hV⟩ := h
  refine ⟨(V.ι ≫ j).opensRange, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  have h := comap_dvd_comap (V.ι ≫ j).isoOpensRange.inv hV
  simpa only [← Scheme.IdealSheafData.comap_comp, Category.assoc,
    (V.ι ≫ j).isoOpensRange_inv_comp] using h

/-! ### Ideals on affine schemes -/

/-- If `a` lies in the radical of `I`, then the closed subscheme of `I` has no point in the open
where `a` is invertible. -/
private theorem disjoint_basicOpen_support_of_mem_radical {X : Scheme.{u}} (a : Γ(X, ⊤))
    (I : Ideal Γ(X, ⊤)) (ha : a ∈ I.radical) :
    Disjoint (X.basicOpen a : Set X)
      ((Scheme.IdealSheafData.ofIdealTop I).support : Set X) := by
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop]
  refine Set.disjoint_left.mpr fun x hx hz ↦ ?_
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
  refine (Scheme.mem_zeroLocus_iff X (U := ⊤) (I : Set Γ(X, ⊤)) x).mp hz (a ^ n) hn
    ((X.mem_basicOpen_top (a ^ n) x).mpr ?_)
  change IsUnit ((X.presheaf.germ ⊤ x (by trivial)).hom (a ^ n))
  simpa only [map_pow] using ((X.mem_basicOpen_top a x).mp hx).pow n

/-- If the closed subscheme of an ideal on an affine scheme has no point in the open where `a` is
invertible, then `a` lies in the radical of the ideal. -/
private theorem mem_radical_of_disjoint_basicOpen_support {X : Scheme.{u}} [IsAffine X]
    (a : Γ(X, ⊤)) (I : X.IdealSheafData)
    (ha : Disjoint (X.basicOpen a : Set X) (I.support : Set X)) :
    a ∈ (I.ideal ⟨⊤, isAffineOpen_top X⟩).radical := by
  have hle : I.support ≤ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})).support := by
    intro x hx
    change x ∈ ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {a})).support : Set X)
    rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.zeroLocus_span]
    refine (Scheme.mem_zeroLocus_iff X _ x).mpr fun b hb h ↦ ?_
    rcases hb with rfl
    exact Set.disjoint_left.mp ha h hx
  rw [Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal,
    Scheme.IdealSheafData.vanishingIdeal_support] at hle
  simpa using hle ⟨⊤, isAffineOpen_top X⟩ (by simp)

/-- For a morphism of affine schemes, the inverse image of the ideal sheaf of an ideal is the ideal
sheaf of the extended ideal. -/
private theorem comap_ofIdealTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (I : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop I).comap f =
      Scheme.IdealSheafData.ofIdealTop (I.map f.appTop.hom) := by
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  rw [DCAG.IdealSheaf.ideal_comap_top_of_isAffine]
  simp

/-- Let `f : X ⟶ Y` be a morphism of affine schemes.  If an ideal of `X` divides the extension of an
ideal of `Y` after inverting `g`, then the same holds for the ideal sheaves on the open where `g` is
invertible. -/
private theorem ofIdealTop_dvd_on_basicOpen {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (I : Ideal Γ(Y, ⊤)) (J : Ideal Γ(X, ⊤)) (g : Γ(X, ⊤))
    (K : Ideal (Localization.Away g))
    (h : I.map ((algebraMap Γ(X, ⊤) (Localization.Away g)).comp f.appTop.hom) =
      J.map (algebraMap Γ(X, ⊤) (Localization.Away g)) * K) :
    (Scheme.IdealSheafData.ofIdealTop J).comap (X.basicOpen g).ι ∣
      ((Scheme.IdealSheafData.ofIdealTop I).comap f).comap (X.basicOpen g).ι := by
  let W := X.basicOpen g
  let ε := IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away g) Γ(W, ⊤)
  have hε : ε.toRingHom.comp (algebraMap Γ(X, ⊤) (Localization.Away g)) = W.ι.appTop.hom :=
    RingHom.ext ε.commutes
  have h := congrArg (Ideal.map ε.toRingHom) h
  simp only [Ideal.map_mul, Ideal.map_map] at h
  rw [← RingHom.comp_assoc, hε] at h
  refine ⟨Scheme.IdealSheafData.ofIdealTop (K.map ε.toRingHom), ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, comap_ofIdealTop, comap_ofIdealTop]
  change (Scheme.IdealSheafData.equivOfIsAffine (X := W)).symm _ =
    (Scheme.IdealSheafData.equivOfIsAffine (X := W)).symm _ *
      (Scheme.IdealSheafData.equivOfIsAffine (X := W)).symm _
  rw [← map_mul]
  exact congrArg _ h

/-! ### Affine schemes -/

/-- Let `e : T ⟶ S` be an étale morphism of affine schemes, `J` an ideal of finite type on `T` with
support outside the inverse image of the open where `a` is invertible, and `t` a point of `T`.
There is an ideal of finite type on `S` with support outside this open, such that `J` divides its
inverse image near `t`. -/
private theorem exists_dvdNear_comap_of_basicOpen {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    (e : T ⟶ S) [Etale e] (a : Γ(S, ⊤)) (J : T.IdealSheafData) (hJ : J.IsFiniteType)
    (hJU : Disjoint (e ⁻¹ᵁ S.basicOpen a : Set T) (J.support : Set T)) (t : T) :
    ∃ I : S.IdealSheafData, I.IsFiniteType ∧
      Disjoint (S.basicOpen a : Set S) (I.support : Set S) ∧ DvdNear J (I.comap e) t := by
  let J₀ := J.ideal ⟨⊤, isAffineOpen_top T⟩
  let q : PrimeSpectrum Γ(T, ⊤) := T.isoSpec.hom t
  have := q.isPrime
  have he : e.appTop.hom.Etale := by
    simpa [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] using
      e.etale_appLE (isAffineOpen_top S) (isAffineOpen_top T) (by simp)
  algebraize [e.appTop.hom]
  obtain ⟨I, hI, haI, g, hg, K, -, h⟩ := exists_ideal_map_eq_mul_after_localization Γ(S, ⊤)
    Γ(T, ⊤) a J₀ (hJ _) (mem_radical_of_disjoint_basicOpen_support (e.appTop.hom a) J (by
      simpa only [Scheme.Hom.preimage_basicOpen_top] using hJU)) q.asIdeal
  refine ⟨Scheme.IdealSheafData.ofIdealTop I, fun U ↦ ?_,
    disjoint_basicOpen_support_of_mem_radical a I haI, T.basicOpen g, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.ofIdealTop_ideal]
    exact hI.map _
  · have ht : t ∈ T.isoSpec.hom ⁻¹ᵁ PrimeSpectrum.basicOpen g := hg
    simpa only [Scheme.isoSpec_hom, Scheme.toSpecΓ_preimage_basicOpen] using ht
  · have hd := ofIdealTop_dvd_on_basicOpen e I J₀ g K h
    rwa [show Scheme.IdealSheafData.ofIdealTop J₀ = J from
      Scheme.IdealSheafData.equivOfIsAffine.symm_apply_apply J] at hd

/-- Let `e : T ⟶ S` be an étale morphism of affine schemes, `U` a quasi-compact open of `S`, `J` an
ideal of finite type on `T` with support outside the inverse image of `U` and `t` a point of `T`.
There is an ideal of finite type on `S` with support outside `U`, such that `J` divides its inverse
image near `t`. -/
private theorem exists_dvdNear_comap_of_isAffine {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    (e : T ⟶ S) [Etale e] (U : S.Opens) (hU : IsCompact (U : Set S)) (J : T.IdealSheafData)
    (hJ : J.IsFiniteType) (hJU : Disjoint (e ⁻¹ᵁ U : Set T) (J.support : Set T)) (t : T) :
    ∃ I : S.IdealSheafData, I.IsFiniteType ∧
      Disjoint (U : Set S) (I.support : Set S) ∧ DvdNear J (I.comap e) t := by
  classical
  obtain ⟨s, hs, hUs⟩ :=
    isCompact_and_isOpen_iff_finite_and_eq_biUnion_basicOpen.mp ⟨hU, U.isOpen⟩
  have h (s : Finset Γ(S, ⊤)) (hs : ∀ a ∈ s, S.basicOpen a ≤ U) :
      ∃ I : S.IdealSheafData, I.IsFiniteType ∧
        (∀ a ∈ s, Disjoint (S.basicOpen a : Set S) (I.support : Set S)) ∧
          DvdNear J (I.comap e) t := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨⊥, fun _ ↦ Submodule.fg_bot, by simp, ⊤, trivial, 0, by
        rw [Scheme.IdealSheafData.comap_bot, Scheme.IdealSheafData.comap_bot, mul_zero]
        rfl⟩
    | insert a s ha ih =>
      obtain ⟨I, hI, hIs, hIt⟩ := ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)
      obtain ⟨K, hK, hKa, hKt⟩ := exists_dvdNear_comap_of_basicOpen e a J hJ
        (hJU.mono_left fun x hx ↦ hs a (Finset.mem_insert_self ..) hx) t
      refine ⟨I ⊔ K, hI.sup hK, fun b hb ↦ ?_, Scheme.IdealSheafData.comap_sup I K e ▸ hIt.sup hKt⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hKa.mono_right (Scheme.IdealSheafData.support_antitone le_sup_right)
      · exact (hIs b hb).mono_right (Scheme.IdealSheafData.support_antitone le_sup_left)
  obtain ⟨I, hI, hIs, hIt⟩ := h hs.toFinset fun a ha x hx ↦
    hUs.ge (Set.mem_iUnion₂.mpr ⟨a, hs.mem_toFinset.mp ha, hx⟩)
  refine ⟨I, hI, Set.disjoint_left.mpr fun x hx ↦ ?_, hIt⟩
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hUs.le hx)
  exact Set.disjoint_left.mp (hIs a (hs.mem_toFinset.mpr ha)) hxa

/-! ### Quasi-compact and quasi-separated schemes -/

/-- Let `e : T ⟶ S` be étale, `S` quasi-compact and quasi-separated, `U` a quasi-compact open of
`S`, `J` an ideal of finite type on `T` with support outside the inverse image of `U` and `t` a
point of `T`.  There is an ideal of finite type on `S` with support outside `U`, such that `J`
divides its inverse image near `t`. -/
private theorem exists_dvdNear_comap {S T : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    (e : T ⟶ S) [Etale e] (U : S.Opens) (hU : IsCompact (U : Set S)) (J : T.IdealSheafData)
    (hJ : J.IsFiniteType) (hJU : Disjoint (e ⁻¹ᵁ U : Set T) (J.support : Set T)) (t : T) :
    ∃ I : S.IdealSheafData, I.IsFiniteType ∧
      Disjoint (U : Set S) (I.support : Set S) ∧ DvdNear J (I.comap e) t := by
  obtain ⟨A, hA, htA, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (e t))
  obtain ⟨B, hB, htB, hBA⟩ := exists_isAffineOpen_mem_and_subset (show t ∈ e ⁻¹ᵁ A from htA)
  have : IsAffine A.toScheme := hA
  have : IsAffine B.toScheme := hB
  have hBA : B ≤ e ⁻¹ᵁ A := hBA
  let e' : B.toScheme ⟶ A.toScheme := T.homOfLE hBA ≫ (e ∣_ A)
  have he' : e' ≫ A.ι = B.ι ≫ e := by simp [e', morphismRestrict_ι]
  obtain ⟨I, hI, hIU, h⟩ := exists_dvdNear_comap_of_isAffine e' (A.ι ⁻¹ᵁ U)
    (A.ι.isCompact_preimage hU) (J.comap B.ι) (hJ.comap _) (by
      rw [Scheme.IdealSheafData.support_comap, ← Scheme.Hom.comp_preimage, he']
      exact hJU.preimage B.ι) ⟨t, htB⟩
  obtain ⟨K, hK, hKU, rfl⟩ := DCAG.Blowup.exists_idealSheafData_comap_eq U A hU hA.isCompact I
    ((finitePresentation_subschemeι_iff_isFiniteType I).mpr hI) hIU
  refine ⟨K, (finitePresentation_subschemeι_iff_isFiniteType K).mp hK, hKU, ?_⟩
  rw [← Scheme.IdealSheafData.comap_comp, he', Scheme.IdealSheafData.comap_comp] at h
  exact h.of_comap

/-- Let `S` be quasi-compact and quasi-separated, `U` a quasi-compact open of `S`, `eᵢ : Sᵢ ⟶ S`
finitely many quasi-compact étale morphisms and `Iᵢ` an ideal of finite presentation on `Sᵢ` with
support outside the inverse image of `U`.  There is an ideal `I` of finite presentation on `S` with
support outside `U`, such that `Iᵢ` divides the inverse image of `I` near every point of `Sᵢ`. -/
theorem exists_forall_dvdNear_comap {S : Scheme.{u}} [CompactSpace S]
    [QuasiSeparatedSpace S] (U : S.Opens) (hU : IsCompact (U : Set S)) {ι : Type*} [Finite ι]
    (Sᵢ : ι → Scheme.{u}) (e : ∀ i, Sᵢ i ⟶ S) (Iᵢ : ∀ i, (Sᵢ i).IdealSheafData)
    (he : ∀ i, Etale (e i) ∧ QuasiCompact (e i))
    (hadm : ∀ i, FinitePresentation (Iᵢ i).subschemeι ∧
      Disjoint (e i ⁻¹ᵁ U : Set (Sᵢ i)) ((Iᵢ i).support : Set (Sᵢ i))) :
    ∃ I : S.IdealSheafData, FinitePresentation I.subschemeι ∧
      Disjoint (U : Set S) (I.support : Set S) ∧
      ∀ i t, DvdNear (Iᵢ i) (I.comap (e i)) t := by
  classical
  have := Fintype.ofFinite ι
  have hc (i : ι) : CompactSpace (Sᵢ i) := by
    have := (he i).2
    exact QuasiCompact.compactSpace_of_compactSpace (e i)
  have h (i : ι) (t : Sᵢ i) : ∃ I : S.IdealSheafData, I.IsFiniteType ∧
      Disjoint (U : Set S) (I.support : Set S) ∧ DvdNear (Iᵢ i) (I.comap (e i)) t := by
    have := (he i).1
    exact exists_dvdNear_comap (e i) U hU (Iᵢ i)
      ((finitePresentation_subschemeι_iff_isFiniteType _).mp (hadm i).1) (hadm i).2 t
  choose I hI hIU V htV hV using h
  choose s hs using fun i ↦ (isCompact_univ (X := Sᵢ i)).elim_finite_subcover
    (fun t ↦ (V i t : Set (Sᵢ i))) (fun t ↦ (V i t).2) fun t _ ↦ Set.mem_iUnion.mpr ⟨t, htV i t⟩
  refine ⟨∏ i, ∏ t ∈ s i, I i t, (finitePresentation_subschemeι_iff_isFiniteType _).mpr
    (DCAG.Blowup.isFiniteType_prod _ _ fun i ↦ DCAG.Blowup.isFiniteType_prod _ _ (hI i)),
    DCAG.Blowup.disjoint_support_prod U _ _ fun i _ ↦
      DCAG.Blowup.disjoint_support_prod U _ _ fun t _ ↦ hIU i t, fun i x ↦ ?_⟩
  obtain ⟨t, ht, hx⟩ := Set.mem_iUnion₂.mp (hs i (Set.mem_univ x))
  exact ⟨V i t, hx, (hV i t).trans (comap_dvd_comap _ (comap_dvd_comap _
    ((Finset.dvd_prod_of_mem (I i) ht).trans
      (Finset.dvd_prod_of_mem (fun i ↦ ∏ t ∈ s i, I i t) (Finset.mem_univ i)))))⟩

end DCAG.EtaleCentre
