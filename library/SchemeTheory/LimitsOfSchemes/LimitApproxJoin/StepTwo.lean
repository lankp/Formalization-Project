/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitApproxJoin/OpensRange.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxJoin/Localization.lean,
StacksFrontier/AlgebraicGeometry/LimitApproxJoin/StepTwo.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.CompactOpenLocalization.StageOpenImmersion
public import SchemeTheory.LimitsOfSchemes.FibreProductRange

/-!
# A stage of the overlap as an open of the spectrum of a fibre product

When a scheme is written as a limit of schemes of finite type over the integers
([Stacks, Tag 07RN]), an affine open `Y` is glued to a scheme along an overlap `V`. A quasi-affine
stage of the overlap covered by lifts of standard opens of `Y` maps by an open immersion to the
spectrum of the fibre product of the sections.

## Main results

* `AlgebraicGeometry.Scheme.opensRange_toSpecΓ_eq_iSup_basicOpen`: the image of a quasi-affine
  scheme in the spectrum of its global sections.
* `AlgebraicGeometry.bijective_awayMap_appTop_of_basicOpen_le_opensRange`: for an open immersion
  `V ⟶ Y` and a standard open of `Y` inside its image, the map on localizations is bijective.
* `AlgebraicGeometry.isOpenImmersion_toSpecΓ_comp_SpecMap_fibreProduct_snd_of_basicOpen_le`: the
  open immersion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe v u

namespace AlgebraicGeometry

/-- For a quasi-compact quasi-separated scheme `X` and `r : Γ(X, ⊤)`, the image of
`Spec Γ(X, X.basicOpen r) ⟶ Spec Γ(X, ⊤)` is the standard open `D(r)`. -/
lemma Scheme.range_SpecMap_res_basicOpen (X : Scheme.{u}) [CompactSpace X]
    [QuasiSeparatedSpace X] (r : Γ(X, ⊤)) :
    Set.range (Spec.map (X.presheaf.map (homOfLE (X.basicOpen_le r)).op)).base =
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum Γ(X, ⊤))) :=
  have := isLocalization_basicOpen_of_qcqs (X := X) isCompact_univ isQuasiSeparated_univ r
  PrimeSpectrum.localization_away_comap_range (Γ(X, X.basicOpen r)) r

/-- If `X` is quasi-affine and `X.basicOpen r` is affine, the standard open `D(r)` of `Spec Γ(X, ⊤)`
lies in the image of `X`. -/
lemma Scheme.basicOpen_le_opensRange_toSpecΓ (X : Scheme.{u}) [X.IsQuasiAffine] (r : Γ(X, ⊤))
    (hr : IsAffineOpen (X.basicOpen r)) :
    PrimeSpectrum.basicOpen r ≤ X.toSpecΓ.opensRange := by
  intro x hx
  have hx' : x ∈ Set.range (Spec.map (X.presheaf.map (homOfLE (X.basicOpen_le r)).op)).base := by
    rw [X.range_SpecMap_res_basicOpen r]; exact hx
  obtain ⟨y, rfl⟩ := hx'
  refine ⟨hr.fromSpec.base y, ?_⟩
  exact congrFun (congrArg (fun g : Spec Γ(X, X.basicOpen r) ⟶ Spec Γ(X, ⊤) ↦
    (g.base : _ → _)) hr.fromSpec_toSpecΓ) y

/-- If `X` is quasi-affine and the standard open `D(r)` of `Spec Γ(X, ⊤)` lies in the image of `X`,
then `X.basicOpen r` is affine. -/
lemma Scheme.isAffineOpen_basicOpen_of_basicOpen_le_opensRange (X : Scheme.{u})
    [X.IsQuasiAffine] (r : Γ(X, ⊤)) (hr : PrimeSpectrum.basicOpen r ≤ X.toSpecΓ.opensRange) :
    IsAffineOpen (X.basicOpen r) := by
  rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion X.toSpecΓ]
  have himg : X.toSpecΓ ''ᵁ X.basicOpen r = PrimeSpectrum.basicOpen r := by
    rw [← X.toSpecΓ_preimage_basicOpen r]
    exact Opens.ext (Set.image_preimage_eq_of_subset fun x hx ↦ hr hx)
  rw [himg]
  exact IsAffineOpen.Spec_basicOpen r

/-- A quasi-compact scheme covered by affine basic opens of global sections is quasi-affine. -/
lemma Scheme.isQuasiAffine_of_iSup_basicOpen_eq_top (X : Scheme.{u}) [CompactSpace X]
    {ι : Type v} (f : ι → Γ(X, ⊤)) (haff : ∀ l, IsAffineOpen (X.basicOpen (f l)))
    (hcov : ⨆ l, X.basicOpen (f l) = ⊤) : X.IsQuasiAffine :=
  .of_forall_exists_mem_basicOpen X fun x ↦ by
    obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (hcov.ge (show x ∈ (⊤ : X.Opens) from trivial))
    exact ⟨f l, haff l, hl⟩

/-- The image of a quasi-affine scheme in the spectrum of its global sections is the union of the
standard opens of a covering family of affine basic opens. -/
lemma Scheme.opensRange_toSpecΓ_eq_iSup_basicOpen (X : Scheme.{u}) [X.IsQuasiAffine]
    {ι : Type v} (f : ι → Γ(X, ⊤)) (haff : ∀ l, IsAffineOpen (X.basicOpen (f l)))
    (hcov : ⨆ l, X.basicOpen (f l) = ⊤) :
    X.toSpecΓ.opensRange = ⨆ l, PrimeSpectrum.basicOpen (f l) := by
  refine le_antisymm ?_ (iSup_le fun l ↦ X.basicOpen_le_opensRange_toSpecΓ (f l) (haff l))
  rintro x ⟨y, rfl⟩
  obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (hcov.ge (show y ∈ (⊤ : X.Opens) from trivial))
  exact Opens.mem_iSup.mpr ⟨l, (X.toSpecΓ_preimage_basicOpen (f l)).ge hl⟩

/-- Over a quasi-compact quasi-separated scheme, the sections over an open equal to `X.basicOpen r`
are the localization of the global sections at `r` (compare [Stacks, Tag 01P7]). -/
lemma isLocalization_away_of_eq_basicOpen {X : Scheme.{u}} [CompactSpace X]
    [QuasiSeparatedSpace X] (r : Γ(X, ⊤)) {V : X.Opens} (i : V ⟶ ⊤) (e : V = X.basicOpen r) :
    @IsLocalization.Away _ _ r Γ(X, V) _ (X.presheaf.map i.op).hom.toAlgebra := by
  subst e
  exact isLocalization_basicOpen_of_qcqs isCompact_univ isQuasiSeparated_univ r

/-- If a ring homomorphism `φ` extends to an isomorphism of localizations at `g` and at `φ g`, then
the map `Localization.awayMap φ g` is bijective. -/
private lemma bijective_awayMap_of_bijective {R R' S S' : Type*} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] [Algebra R S] [Algebra R' S'] (φ : R →+* R') (g : R)
    [IsLocalization.Away g S] [IsLocalization.Away (φ g) S'] (ψ : S →+* S')
    (hψ : Function.Bijective ψ) (h : ∀ c, ψ (algebraMap R S c) = algebraMap R' S' (φ c)) :
    Function.Bijective (Localization.awayMap φ g) := by
  constructor
  · rw [Localization.awayMap_injective_iff]
    intro a ha
    have h0 : algebraMap R S a = algebraMap R S 0 := hψ.1 (by rw [h, h, ha, map_zero φ])
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq g h0
    exact ⟨n, by simpa using hn⟩
  · rw [Localization.awayMap_surjective_iff]
    intro a
    obtain ⟨a₂, ha₂⟩ := hψ.2 (algebraMap R' S' a)
    obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj (S := S) g a₂
    have h1 := congrArg ψ hb
    rw [map_mul, ha₂, map_pow, h, h] at h1
    have key : algebraMap R' S' (φ g ^ m * a) = algebraMap R' S' (φ b) := by
      rw [map_mul, map_pow, mul_comm, h1]
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (φ g) key
    refine ⟨g ^ n * b, n + m, ?_⟩
    rw [map_mul, map_pow, ← hn, pow_add]
    ring

/-- Let `j : V ⟶ Y` be an open immersion with `V` quasi-compact and `Y` quasi-compact and
quasi-separated, and let the standard open of `g : Γ(Y, ⊤)` lie in the image of `j`. Then
`Γ(Y, ⊤)_g ⟶ Γ(V, ⊤)_{g|_V}` is bijective. -/
lemma bijective_awayMap_appTop_of_basicOpen_le_opensRange {V Y : Scheme.{u}} (j : V ⟶ Y)
    [IsOpenImmersion j] [CompactSpace V] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (g : Γ(Y, ⊤)) (hg : Y.basicOpen g ≤ j.opensRange) :
    Function.Bijective (Localization.awayMap j.appTop.hom g) := by
  have hqsV : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated j
  have hiso : IsIso (j.app (Y.basicOpen g)) := j.isIso_app _ hg
  have instY : IsLocalization.Away g Γ(Y, Y.basicOpen g) :=
    isLocalization_basicOpen_of_qcqs isCompact_univ isQuasiSeparated_univ g
  let algV : Algebra Γ(V, ⊤) Γ(V, j ⁻¹ᵁ Y.basicOpen g) :=
    (V.presheaf.map (homOfLE (le_top : j ⁻¹ᵁ Y.basicOpen g ≤ ⊤)).op).hom.toAlgebra
  have instV : IsLocalization.Away (j.appTop g) Γ(V, j ⁻¹ᵁ Y.basicOpen g) :=
    isLocalization_away_of_eq_basicOpen (X := V) (j.appTop g)
      (homOfLE (le_top : j ⁻¹ᵁ Y.basicOpen g ≤ ⊤)) (Scheme.preimage_basicOpen_top j g)
  have : IsLocalization.Away (j.appTop.hom g) Γ(V, j ⁻¹ᵁ Y.basicOpen g) := instV
  exact bijective_awayMap_of_bijective j.appTop.hom g (j.app (Y.basicOpen g)).hom
    ((ConcreteCategory.isIso_iff_bijective (j.app (Y.basicOpen g))).mp hiso) fun c ↦
      congrArg (fun k : Γ(Y, ⊤) ⟶ Γ(V, j ⁻¹ᵁ Y.basicOpen g) ↦ k.hom c)
        (j.naturality (homOfLE (le_top : Y.basicOpen g ≤ ⊤)).op)

/-- A quasi-affine stage of the overlap, covered by the basic opens of lifts `f` of the
elements `s (g l)`, maps by an open immersion to the spectrum of the fibre product
`B ×_R Γ(D.obj j, ⊤)` if the localizations of `B` and `R` at the `g l` agree. -/
lemma isOpenImmersion_toSpecΓ_comp_SpecMap_fibreProduct_snd {J : Type u} [Category.{u} J]
    {D : J ⥤ Scheme.{u}} {R : CommRingCat.{u}}
    (τ : D.op ⋙ Scheme.Γ ⟶ (Functor.const Jᵒᵖ).obj R) {B : CommRingCat.{u}} (s : B ⟶ R)
    (j : J) [(D.obj j).IsQuasiAffine] {n : ℕ} (g : Fin n → B) (f : Fin n → Γ(D.obj j, ⊤))
    (hf : ∀ l, τ.app (op j) (f l) = s (g l))
    (hloc : ∀ l, Function.Bijective (Localization.awayMap s.hom (g l)))
    (hcov : ⨆ l, (D.obj j).basicOpen (f l) = ⊤) :
    IsOpenImmersion ((D.obj j).toSpecΓ ≫
      Spec.map (DCAG.FibreProduct.snd s (τ.app (op j)))) :=
  isOpenImmersion_toSpecΓ_comp' f hcov _
    (isOpenImmersion_spec_fibreProduct_of_app_eq τ s g (op j) f hf hloc)

/-- A quasi-affine stage of the overlap, covered by the basic opens of lifts of sections
`g l` of `Y` whose standard opens lie in the overlap, maps by an open immersion to the spectrum of
the fibre product. -/
lemma isOpenImmersion_toSpecΓ_comp_SpecMap_fibreProduct_snd_of_basicOpen_le
    {J : Type u} [Category.{u} J]
    {D : J ⥤ Scheme.{u}} {V Y : Scheme.{u}} (jVY : V ⟶ Y) [IsOpenImmersion jVY]
    [CompactSpace V] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (τ : D.op ⋙ Scheme.Γ ⟶ (Functor.const Jᵒᵖ).obj Γ(V, ⊤))
    (j : J) [(D.obj j).IsQuasiAffine] {n : ℕ} (g : Fin n → Γ(Y, ⊤))
    (hgle : ∀ l, Y.basicOpen (g l) ≤ jVY.opensRange) (f : Fin n → Γ(D.obj j, ⊤))
    (hf : ∀ l, τ.app (op j) (f l) = jVY.appTop (g l))
    (hcov : ⨆ l, (D.obj j).basicOpen (f l) = ⊤) :
    IsOpenImmersion ((D.obj j).toSpecΓ ≫
      Spec.map (DCAG.FibreProduct.snd jVY.appTop (τ.app (op j)))) :=
  isOpenImmersion_toSpecΓ_comp_SpecMap_fibreProduct_snd τ jVY.appTop j g f hf
    (fun l ↦ bijective_awayMap_appTop_of_basicOpen_le_opensRange jVY (g l) (hgle l)) hcov

end AlgebraicGeometry
