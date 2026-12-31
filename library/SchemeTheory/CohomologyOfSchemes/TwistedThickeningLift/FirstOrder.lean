/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedThickeningLift/FirstOrder.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistedThickeningLift.Kernel

/-!
# Lifting sections of powers along a first-order thickening

Let `i : Z ⟶ X` be a first-order thickening of a quasi-compact separated scheme, `L` an invertible
module on `X` and `t` a section of `i^* L^{⊗ n}` with affine nonvanishing locus `Z_t`.  Then
`Z_t = i⁻¹(X_T)` for a section `T` of a power `L^{⊗ nN}`.

On a finite cover by affine charts `U_j` of `L` with generators `ε_j`, the section `t` lifts to
`β_j ε_j^n`, and over the open `V` with `i⁻¹ V = Z_t` to `γ_j ε_j^n`.  For large `K`, `M` and
`N = K + M + 1` there are functions `G_j` on `U_j` extending `β_j^M (β_j - γ_j)`, and the sections
`(β_j^N - N β_j^K G_j) ε_j^{nN}` agree on the intersections.  They define `T`.

## Main results

* `DCAG.TwistedThickeningLift.exists_corrected_functions`: the functions above.
* `DCAG.TwistedThickeningLift.exists_section_of_transition`: sections of `L^{⊗ k}` from functions in
  charts.
* `DCAG.TwistedThickeningLift.exists_preimage_nonvanishingLocus_eq`: the section `T`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01XR, 09MS, 0B8S, 0H78
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.Ample (IsInvertibleModule)
open DCAG.NonvanishingLocusRestrict (nonvanishingLocusOn)

universe u

namespace DCAG.TwistedThickeningLift

/-! ### Nonvanishing loci of restricted sections -/

/-- The nonvanishing locus of the restriction of a global section to `V` is the intersection of its
nonvanishing locus with `V`. -/
theorem nonvanishingLocusOn_res {X : Scheme.{u}} (M : X.Modules) (s : Γ(M, ⊤)) (V : X.Opens) :
    nonvanishingLocusOn M V ((M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom s) =
      (V : Set X) ∩ DCAG.Ample.nonvanishingLocus M s := by
  ext y
  constructor
  · rintro ⟨hy, h⟩
    refine ⟨hy, fun hc ↦ h ?_⟩
    rwa [TopCat.Presheaf.germ_res_apply]
  · rintro ⟨hy, h⟩
    refine ⟨hy, fun hc ↦ h ?_⟩
    rwa [TopCat.Presheaf.germ_res_apply] at hc

/-- A subset of `X` that meets each member of an open cover in the same set as the open `V` is `V`.
-/
theorem eq_of_inter_eq {X : TopCat} {ι : Type*} {U : ι → Opens X} (hU : ⨆ j, U j = ⊤)
    (V : Opens X) {S : Set X} (h : ∀ j, (U j : Set X) ∩ S = (U j : Set X) ∩ V) : S = V := by
  ext p
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hU.ge (Opens.mem_top p))
  have := congrArg (p ∈ ·) (h j)
  simpa [show p ∈ U j from hj] using this

variable {X Z : Scheme.{u}} {L : X.Modules} [IsInvertibleModule X L] {i : Z ⟶ X}

/-! ### Basic opens -/

/-- The basic opens of `f` and `f - r` agree for a nilpotent function `r`. -/
theorem basicOpen_sub_of_isNilpotent {X : Scheme.{u}} {U : X.Opens} (f r : Γ(X, U))
    (hr : IsNilpotent r) : X.basicOpen (f - r) = X.basicOpen f := by
  have key : ∀ (a b : Γ(X, U)), IsNilpotent b → X.basicOpen (a + b) ≤ X.basicOpen a := by
    intro a b hb p hp
    have hpU : p ∈ U := X.basicOpen_le _ hp
    rw [Scheme.mem_basicOpen X _ p hpU] at hp ⊢
    have hb' : IsNilpotent ((X.presheaf.germ U p hpU).hom (-b)) := hb.neg.map _
    have h := hb'.isUnit_add_left_of_commute hp (Commute.all _ _)
    rwa [← map_add, add_neg_cancel_right] at h
  refine le_antisymm (by simpa [sub_eq_add_neg] using key f (-r) hr.neg) ?_
  simpa only [sub_add_cancel] using key (f - r) r hr

/-- If `H² = 0`, then the basic open of `β ^ N - c β ^ K H` is that of `β`, for `N > 0`. -/
theorem basicOpen_pow_sub_mul {X : Scheme.{u}} {U : X.Opens} (β H c : Γ(X, U)) (hH : H * H = 0)
    {N : ℕ} (hN : 0 < N) (K : ℕ) : X.basicOpen (β ^ N - c * (β ^ K * H)) = X.basicOpen β := by
  have hnil : IsNilpotent (c * (β ^ K * H)) :=
    ⟨2, by rw [show (c * (β ^ K * H)) ^ 2 = c ^ 2 * β ^ (2 * K) * (H * H) by ring, hH, mul_zero]⟩
  rw [basicOpen_sub_of_isNilpotent _ _ hnil]
  exact X.toRingedSpace.basicOpen_pow β N hN

/-! ### Sections in a chart -/

/-- If the section `h ε ^ n` dies on `Z`, for a chart `ε`, then the function `h` vanishes on `Z`. -/
theorem app_eq_zero_of_dies_of_chart {W : X.Opens} {ε : LRing L W} (hε : IsChart L ε) {n : ℕ}
    {y : Γ(pow L n, W)} (hy : Dies L i y) {h : Γ(X, W)} (hyh : incl n y = alg L W h * ε ^ n) :
    (i.app W).hom h = 0 := by
  obtain ⟨-, ε', h2, h3⟩ := hε
  obtain ⟨E', hE'⟩ := h2.pow n
  have hmul : incl (L := L) 0 (show Γ(pow L 0, W) from h) =
      incl ((n : ℤ) + n * -1) (((situation L).laurentAlgebra.mul n (n * -1)).app (op W) y E') := by
    rw [incl_zero_eq_alg, ← incl_mul, hE', hyh, mul_assoc, ← mul_pow, h3, one_pow, mul_one]
  exact app_eq_zero_of_dies h (dies_of_incl_eq (by ring) hmul (hy.mul_right E'))

/-! ### Local lifts -/

variable (i) in
/-- The restriction of a section `t` of `i^* L^{⊗ n}` to `i⁻¹ W`, as a section of `i_* i^* L^{⊗ n}`
over `W`. -/
def tloc {n : ℕ} (t : Γ(DCAG.AmpleLocallyClosed.pullbackModule i (pow L n), ⊤)) (W : X.Opens) :
    Γ(ppiece L i n, W) :=
  ((DCAG.AmpleLocallyClosed.pullbackModule i (pow L n)).presheaf.map
    (homOfLE (le_top : i ⁻¹ᵁ W ≤ ⊤)).op).hom t

/-- The sections `tloc i t W` are compatible with restriction. -/
theorem tloc_res {n : ℕ} (t : Γ(DCAG.AmpleLocallyClosed.pullbackModule i (pow L n), ⊤))
    {W W' : X.Opens} (h : W' ≤ W) :
    ((Scheme.Modules.presheaf (ppiece L i n)).map (homOfLE h).op).hom (tloc i t W) =
      tloc i t W' := by
  change ((DCAG.AmpleLocallyClosed.pullbackModule i (pow L n)).presheaf.map
    (homOfLE (i.preimage_mono h)).op).hom (((DCAG.AmpleLocallyClosed.pullbackModule i
      (pow L n)).presheaf.map (homOfLE (le_top : i ⁻¹ᵁ W ≤ ⊤)).op).hom t) = _
  exact congr($((DCAG.AmpleLocallyClosed.pullbackModule i (pow L n)).presheaf.map_comp
    (homOfLE (le_top : i ⁻¹ᵁ W ≤ ⊤)).op (homOfLE (i.preimage_mono h)).op) t).symm

/-- The restrictions of a lift of `t` are lifts of `t`. -/
theorem up_pres_of_up_eq {n : ℕ} {t : Γ(DCAG.AmpleLocallyClosed.pullbackModule i (pow L n), ⊤)}
    {W W' : X.Opens} (h : W' ≤ W) {y : Γ(pow L n, W)} (hy : up i y = tloc i t W) :
    up i (pres h y) = tloc i t W' := by
  rw [up_pres, hy, tloc_res]

/-- Every section `t` of `i^* L^{⊗ n}` has a lift to `L^{⊗ n}` over each affine open of `X`, for a
closed immersion `i`. -/
theorem exists_up_eq [IsClosedImmersion i] {n : ℕ}
    (t : Γ(DCAG.AmpleLocallyClosed.pullbackModule i (pow L n), ⊤)) {W : X.Opens}
    (hW : IsAffineOpen W) : ∃ y : Γ(pow L n, W), up i y = tloc i t W := by
  have : Epi (unitApp L i n) :=
    DCAG.AmpleThickeningDevissage.epi_gradedUnit_app_of_isClosedImmersion i _ n
  have hq : (pow L n).IsQuasicoherent := (situation L).isQuasicoherent_tensorPower n
  have : (ppiece L i n).IsQuasicoherent :=
    DCAG.AmpleThickeningDevissage.isQuasicoherent_pushforwardPullbackGradedAlgebra_piece i _ n hq
  exact DCAG.SectionEpiAffine.surjective_app_of_isAffineOpen X (unitApp L i n) W hW _

/-- If a section `y` of `L^{⊗ n}` over `W` lifts `t`, then the inverse image of its nonvanishing
locus is `Z_t ∩ i⁻¹ W` ([Stacks Project, Tag 0H78]). -/
theorem preimage_nonvanishingLocusOn_eq {n : ℕ}
    {t : Γ(DCAG.AmpleLocallyClosed.pullbackModule i (pow L n), ⊤)} {W : X.Opens}
    {y : Γ(pow L n, W)} (hy : up i y = tloc i t W) :
    i.base ⁻¹' nonvanishingLocusOn (pow L n) W y =
      ((i ⁻¹ᵁ W : Z.Opens) : Set Z) ∩ DCAG.Ample.nonvanishingLocus _ t := by
  rw [DCAG.NonvanishingLocusRestrict.preimage_nonvanishingLocusOn, ← up_eq, hy]
  exact nonvanishingLocusOn_res _ t (i ⁻¹ᵁ W)

/-- If `ε_b = g ε_a` for charts and `γ_a ε_a ^ n = γ_b ε_b ^ n`, then `γ_a = g ^ n γ_b`. -/
theorem chart_transition {W : X.Opens} {εa εb : LRing L W} (hεa : IsChart L εa) {n : ℕ}
    {g γa γb : Γ(X, W)} (hg : εb = alg L W g * εa ^ 1)
    (h : alg L W γa * εa ^ n = alg L W γb * εb ^ n) : γa = g ^ n * γb := by
  refine hεa.eq_of_eq (k := n) ?_
  rw [h, hg, pow_one, mul_pow, ← mul_assoc, ← map_pow, ← map_mul, mul_comm (g ^ n)]

/-- Let `y` and `y'` be lifts of `t` over `W` with functions `f` and `f'` in a chart.  Then `f - f'`
vanishes on `Z`. -/
theorem app_sub_eq_zero_of_up_eq {n : ℕ}
    {t : Γ(DCAG.AmpleLocallyClosed.pullbackModule i (pow L n), ⊤)} {W : X.Opens} {ε : LRing L W}
    (hε : IsChart L ε) {y y' : Γ(pow L n, W)} (hy : up i y = tloc i t W)
    (hy' : up i y' = tloc i t W) {f f' : Γ(X, W)} (hf : incl n y = alg L W f * ε ^ n)
    (hf' : incl n y' = alg L W f' * ε ^ n) : (i.app W) (f - f') = 0 :=
  app_eq_zero_of_dies_of_chart hε (dies_sub_of_up_eq (hy.trans hy'.symm))
    (by rw [incl_sub, hf, hf', map_sub, sub_mul])

/-- Let `V` be the open of `X` with `i⁻¹ V = Z_t`, for a thickening `i`, and let `β ε ^ n` be a lift
of `t` in a chart over `U`.  Then `V ∩ U` is the basic open of `β`. -/
theorem inf_eq_basicOpen_of_up_eq (hi : DCAG.Thickenings.IsThickening i) {n : ℕ}
    {t : Γ(DCAG.AmpleLocallyClosed.pullbackModule i (pow L n), ⊤)} {U V : X.Opens}
    (hV : ((i ⁻¹ᵁ V : Z.Opens) : Set Z) = DCAG.Ample.nonvanishingLocus _ t) {ε : LRing L U}
    (hε : IsChart L ε) {b : Γ(pow L n, U)} (hb : up i b = tloc i t U) {β : Γ(X, U)}
    (hβ : incl n b = alg L U β * ε ^ n) : V ⊓ U = X.basicOpen β := by
  have h := preimage_nonvanishingLocusOn_eq hb
  rw [hε.nonvanishingLocusOn_eq n hβ, ← hV] at h
  have h' : i ⁻¹ᵁ (V ⊓ U) = i ⁻¹ᵁ X.basicOpen β :=
    Opens.ext ((Set.inter_comm _ _).trans h.symm)
  rw [← hi.opensCongr_preimage (V ⊓ U), h', hi.opensCongr_preimage]

/-- Let `c` be a section of `L^{⊗ n}` over `V` with functions `γ₁`, `γ₂` in charts over `U₁`, `U₂`
that differ by the function `g`.  Then `γ₁ = g ^ n γ₂` on `V ∩ U₁ ∩ U₂`. -/
theorem restrictOpen_eq_pow_mul_restrictOpen {U₁ U₂ V : X.Opens} {ε₁ : LRing L U₁}
    {ε₂ : LRing L U₂} (hε₁ : IsChart L ε₁) {g : Γ(X, U₁ ⊓ U₂)}
    (hg : res inf_le_right ε₂ = alg L (U₁ ⊓ U₂) g * res inf_le_left ε₁ ^ 1) {n : ℕ}
    {c : Γ(pow L n, V)} {γ₁ : Γ(X, V ⊓ U₁)} {γ₂ : Γ(X, V ⊓ U₂)}
    (h₁ : incl n (pres inf_le_left c) = alg L (V ⊓ U₁) γ₁ * res inf_le_right ε₁ ^ n)
    (h₂ : incl n (pres inf_le_left c) = alg L (V ⊓ U₂) γ₂ * res inf_le_right ε₂ ^ n) :
    TopCat.Presheaf.restrictOpen γ₁ (V ⊓ (U₁ ⊓ U₂)) (inf_le_inf le_rfl inf_le_left) =
      TopCat.Presheaf.restrictOpen (g ^ n) (V ⊓ (U₁ ⊓ U₂)) inf_le_right *
        TopCat.Presheaf.restrictOpen γ₂ (V ⊓ (U₁ ⊓ U₂)) (inf_le_inf le_rfl inf_le_right) := by
  have ha := congrArg (res (inf_le_inf le_rfl inf_le_left : V ⊓ (U₁ ⊓ U₂) ≤ V ⊓ U₁)) h₁
  have hd := congrArg (res (inf_le_inf le_rfl inf_le_right : V ⊓ (U₁ ⊓ U₂) ≤ V ⊓ U₂)) h₂
  rw [← res_incl, res_alg_mul_pow] at ha hd
  simp only [res_res] at ha hd
  have hgV := congrArg (res (inf_le_right : V ⊓ (U₁ ⊓ U₂) ≤ U₁ ⊓ U₂)) hg
  rw [res_alg_mul_pow, res_res, res_res] at hgV
  rw [DCAG.Thickenings.restrict_pow inf_le_right]
  exact chart_transition (hε₁.res (inf_le_right.trans inf_le_left)) hgV (ha.symm.trans hd)

/-! ### Correction of the functions -/

omit [IsInvertibleModule X L] in
/-- Let `U` be an affine open with `V ∩ U` the basic open of a function `β`, and let `γ` be a
function on `V ∩ U` such that `β - γ` vanishes on `Z`.  For all large `M` the function
`β ^ M (β - γ)` is the restriction of a function on `U` that vanishes on `Z`. -/
theorem exists_restrict_eq_pow_mul_sub [IsClosedImmersion i] {U V : X.Opens} (hU : IsAffineOpen U)
    {β : Γ(X, U)} {γ : Γ(X, V ⊓ U)} (hV : V ⊓ U = X.basicOpen β)
    (hγ : (i.app (V ⊓ U)) (β |_ (V ⊓ U) - γ) = 0) :
    ∃ m : ℕ, ∀ M, m ≤ M → ∃ G : Γ(X, U), (i.app U) G = 0 ∧
      G |_ (V ⊓ U) = (β |_ (V ⊓ U)) ^ M * (β |_ (V ⊓ U) - γ) := by
  obtain ⟨n, y, hy⟩ := DCAG.Thickenings.exists_eq_pow_mul_of_isAffineOpen' hU β inf_le_right hV
    (β |_ (V ⊓ U) - γ)
  have hy₀ : TopCat.Presheaf.restrictOpen ((i.app U) y) (i ⁻¹ᵁ (V ⊓ U))
      (i.preimage_mono inf_le_right) = 0 := by
    rw [← DCAG.Thickenings.app_restrict i inf_le_right (i.preimage_mono inf_le_right) y, hy,
      map_mul, map_pow, hγ, mul_zero]
  have hiV : i ⁻¹ᵁ (V ⊓ U) = Z.basicOpen ((i.app U) β) := by
    rw [hV, Scheme.preimage_basicOpen]
  obtain ⟨p, hp⟩ := DCAG.Thickenings.exists_pow_mul_eq_zero_of_res_eq_zero
    (hU.preimage i).isCompact ((i.app U) y) ((i.app U) β) (i.preimage_mono inf_le_right) hiV hy₀
  refine ⟨p + n, fun M hM ↦ ⟨β ^ (M - n) * y, ?_, ?_⟩⟩
  · rw [map_mul, map_pow, show M - n = p + (M - n - p) by lia, pow_add, mul_right_comm, hp,
      zero_mul]
  · rw [DCAG.Thickenings.restrict_mul inf_le_right, DCAG.Thickenings.restrict_pow inf_le_right,
      hy, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by lia)]

section Pair

variable {U₁ U₂ V : X.Opens} {β₁ G₁ : Γ(X, U₁)} {β₂ G₂ : Γ(X, U₂)} {u : Γ(X, U₁ ⊓ U₂)} {M : ℕ}

omit [IsInvertibleModule X L] in
/-- Let `β₁`, `β₂` be functions on `U₁`, `U₂` with `β₁ - u β₂` zero on `Z`, and let `γ₁`, `γ₂` be
functions on `V ∩ U₁`, `V ∩ U₂` with `γ₁ = u γ₂`.  If `G_j` extends `β_j ^ M (β_j - γ_j)`, then a
power of `β₁` annihilates `β₁ ^ M (β₁ - u β₂) - (G₁ - u ^ (M + 1) G₂)`. -/
theorem exists_pow_mul_cocycle_eq_zero (hi : DCAG.Thickenings.IsFirstOrderThickening i)
    (hU : IsAffineOpen (U₁ ⊓ U₂)) {γ₁ : Γ(X, V ⊓ U₁)} {γ₂ : Γ(X, V ⊓ U₂)}
    (hV : V ⊓ U₁ = X.basicOpen β₁)
    (hβ : (i.app (U₁ ⊓ U₂)) (β₁ |_ (U₁ ⊓ U₂) - u * β₂ |_ (U₁ ⊓ U₂)) = 0)
    (hγ₂ : (i.app (V ⊓ U₂)) (β₂ |_ (V ⊓ U₂) - γ₂) = 0)
    (hγ : TopCat.Presheaf.restrictOpen γ₁ (V ⊓ (U₁ ⊓ U₂)) (inf_le_inf le_rfl inf_le_left) =
      u |_ (V ⊓ (U₁ ⊓ U₂)) *
        TopCat.Presheaf.restrictOpen γ₂ (V ⊓ (U₁ ⊓ U₂)) (inf_le_inf le_rfl inf_le_right))
    (hG₁ : G₁ |_ (V ⊓ U₁) = (β₁ |_ (V ⊓ U₁)) ^ M * (β₁ |_ (V ⊓ U₁) - γ₁))
    (hG₂ : G₂ |_ (V ⊓ U₂) = (β₂ |_ (V ⊓ U₂)) ^ M * (β₂ |_ (V ⊓ U₂) - γ₂)) :
    ∃ q : ℕ, (β₁ |_ (U₁ ⊓ U₂)) ^ q *
      ((β₁ |_ (U₁ ⊓ U₂)) ^ M * (β₁ |_ (U₁ ⊓ U₂) - u * β₂ |_ (U₁ ⊓ U₂))
        - (G₁ |_ (U₁ ⊓ U₂) - u ^ (M + 1) * G₂ |_ (U₁ ⊓ U₂))) = 0 := by
  have h₁ : V ⊓ (U₁ ⊓ U₂) ≤ V ⊓ U₁ := inf_le_inf le_rfl inf_le_left
  have h₂ : V ⊓ (U₁ ⊓ U₂) ≤ V ⊓ U₂ := inf_le_inf le_rfl inf_le_right
  have hQ : V ⊓ (U₁ ⊓ U₂) = X.basicOpen (β₁ |_ (U₁ ⊓ U₂)) := by
    rw [DCAG.Thickenings.basicOpen_restrict_eq, ← hV]
    exact le_antisymm (le_inf inf_le_right (inf_le_inf le_rfl inf_le_left))
      (le_inf (inf_le_right.trans inf_le_left) inf_le_left)
  refine DCAG.Thickenings.exists_pow_mul_sub_eq_zero hi hU inf_le_right _ _ _ _
    (TopCat.Presheaf.restrictOpen γ₁ (V ⊓ (U₁ ⊓ U₂)) h₁) M hQ hβ ?_ ?_ ?_
  · have h := congrArg (fun z ↦ TopCat.Presheaf.restrictOpen z (i ⁻¹ᵁ (V ⊓ (U₁ ⊓ U₂)))
      (i.preimage_mono h₂)) hγ₂
    simp only [DCAG.Thickenings.restrict_zero] at h
    rw [← DCAG.Thickenings.app_restrict i h₂ (i.preimage_mono h₂),
      DCAG.Thickenings.restrict_sub h₂, TopCat.Presheaf.restrict_restrict] at h
    rw [hγ, DCAG.Thickenings.restrict_mul inf_le_right, TopCat.Presheaf.restrict_restrict,
      ← mul_sub, map_mul, h, mul_zero]
  · simpa only [TopCat.Presheaf.restrict_restrict, DCAG.Thickenings.restrict_mul,
      DCAG.Thickenings.restrict_pow, DCAG.Thickenings.restrict_sub] using
      congrArg (fun z ↦ TopCat.Presheaf.restrictOpen z (V ⊓ (U₁ ⊓ U₂)) h₁) hG₁
  · have h := congrArg (fun z ↦ TopCat.Presheaf.restrictOpen z (V ⊓ (U₁ ⊓ U₂)) h₂) hG₂
    simp only [TopCat.Presheaf.restrict_restrict, DCAG.Thickenings.restrict_mul,
      DCAG.Thickenings.restrict_pow, DCAG.Thickenings.restrict_sub] at h
    simp only [TopCat.Presheaf.restrict_restrict, DCAG.Thickenings.restrict_mul,
      DCAG.Thickenings.restrict_pow, h, hγ]
    ring

omit [IsInvertibleModule X L] in
/-- Let `β₁ - u β₂` and `G₂` vanish on `Z`, and let `β₁ ^ q` annihilate
`β₁ ^ M (β₁ - u β₂) - (G₁ - u ^ (M + 1) G₂)`.  For `K ≥ q` and `N = K + M + 1` the functions
`β_j ^ N - N β_j ^ K G_j` differ by the factor `u ^ N`. -/
theorem restrict_corrected_eq (hi : DCAG.Thickenings.IsFirstOrderThickening i)
    (hU : IsAffineOpen (U₁ ⊓ U₂))
    (hβ : (i.app (U₁ ⊓ U₂)) (β₁ |_ (U₁ ⊓ U₂) - u * β₂ |_ (U₁ ⊓ U₂)) = 0)
    (hG₂ : (i.app U₂) G₂ = 0) {K q : ℕ} (hq : q ≤ K)
    (h : (β₁ |_ (U₁ ⊓ U₂)) ^ q *
      ((β₁ |_ (U₁ ⊓ U₂)) ^ M * (β₁ |_ (U₁ ⊓ U₂) - u * β₂ |_ (U₁ ⊓ U₂))
        - (G₁ |_ (U₁ ⊓ U₂) - u ^ (M + 1) * G₂ |_ (U₁ ⊓ U₂))) = 0) :
    (β₁ ^ (K + M + 1) - ((K + M + 1 : ℕ) : Γ(X, U₁)) * (β₁ ^ K * G₁)) |_ (U₁ ⊓ U₂) =
      u ^ (K + M + 1) *
        (β₂ ^ (K + M + 1) - ((K + M + 1 : ℕ) : Γ(X, U₂)) * (β₂ ^ K * G₂)) |_ (U₁ ⊓ U₂) := by
  have hG : (i.app (U₁ ⊓ U₂)) (u ^ (M + 1) * G₂ |_ (U₁ ⊓ U₂)) = 0 := by
    rw [map_mul, DCAG.Thickenings.app_restrict i inf_le_right (i.preimage_mono inf_le_right) G₂,
      hG₂, DCAG.Thickenings.restrict_zero, mul_zero]
  simp only [DCAG.Thickenings.restrict_sub, DCAG.Thickenings.restrict_mul,
    DCAG.Thickenings.restrict_pow, DCAG.Thickenings.restrict_natCast]
  exact (corrected_pow_eq (DCAG.Thickenings.forall_mul_eq_zero_of_isFirstOrderThickening hi hU) K M
    (RingHom.mem_ker.mpr hβ) (RingHom.mem_ker.mpr hG)
    (DCAG.Thickenings.pow_mul_eq_zero_of_le hq h)).trans (by ring)

end Pair

omit [IsInvertibleModule X L] in
/-- Let `U_j` be finitely many affine opens with affine intersections, and `β_j` functions on `U_j`
with basic open `V ∩ U_j` such that `β_a - u_{ad} β_d` vanishes on `Z`.  Suppose that there are
functions `γ_j` on `V ∩ U_j` with `γ_a = u_{ad} γ_d` and `β_j - γ_j` zero on `Z`.  Then there are
functions `θ_j` on `U_j` with the same basic opens and `θ_a = u_{ad} ^ N θ_d`, for some `N > 0`. -/
theorem exists_corrected_functions (hi : DCAG.Thickenings.IsFirstOrderThickening i) {ι : Type*}
    [Finite ι] {U : ι → X.Opens} (hU : ∀ j, IsAffineOpen (U j))
    (hU₂ : ∀ a d, IsAffineOpen (U a ⊓ U d)) {V : X.Opens} {β : ∀ j, Γ(X, U j)}
    {γ : ∀ j, Γ(X, V ⊓ U j)} {u : ∀ a d, Γ(X, U a ⊓ U d)} (hV : ∀ j, V ⊓ U j = X.basicOpen (β j))
    (hβ : ∀ a d, (i.app (U a ⊓ U d)) (β a |_ (U a ⊓ U d) - u a d * β d |_ (U a ⊓ U d)) = 0)
    (hβγ : ∀ j, (i.app (V ⊓ U j)) (β j |_ (V ⊓ U j) - γ j) = 0)
    (hγ : ∀ a d,
      TopCat.Presheaf.restrictOpen (γ a) (V ⊓ (U a ⊓ U d)) (inf_le_inf le_rfl inf_le_left) =
        u a d |_ (V ⊓ (U a ⊓ U d)) *
          TopCat.Presheaf.restrictOpen (γ d) (V ⊓ (U a ⊓ U d)) (inf_le_inf le_rfl inf_le_right)) :
    ∃ N : ℕ, 0 < N ∧ ∃ θ : ∀ j, Γ(X, U j), (∀ j, X.basicOpen (θ j) = V ⊓ U j) ∧
      ∀ a d, θ a |_ (U a ⊓ U d) = u a d ^ N * θ d |_ (U a ⊓ U d) := by
  have := hi.1
  choose m hm using fun j ↦ exists_restrict_eq_pow_mul_sub (hU j) (hV j) (hβγ j)
  obtain ⟨M, hM⟩ := Finite.exists_le m
  choose G hG₀ hG using fun j ↦ hm j M (hM j)
  choose q hq using fun a d ↦ exists_pow_mul_cocycle_eq_zero hi (hU₂ a d) (hV a) (hβ a d) (hβγ d)
    (hγ a d) (hG a) (hG d)
  obtain ⟨K, hK⟩ := Finite.exists_le fun p : ι × ι ↦ q p.1 p.2
  refine ⟨K + M + 1, Nat.succ_pos _,
    fun j ↦ β j ^ (K + M + 1) - ((K + M + 1 : ℕ) : Γ(X, U j)) * (β j ^ K * G j), fun j ↦ ?_,
    fun a d ↦ restrict_corrected_eq hi (hU₂ a d) (hβ a d) (hG₀ d) (hK (a, d)) (hq a d)⟩
  rw [basicOpen_pow_sub_mul (β j) (G j) _ (DCAG.Thickenings.mul_eq_zero_of_isFirstOrderThickening
    hi (hU j) (hG₀ j) (hG₀ j)) (Nat.succ_pos _) K, hV j]

/-! ### Sections from functions in charts -/

variable (L) in
/-- A quasi-compact scheme has a finite cover by affine charts of `L`. -/
theorem exists_finite_isChart [CompactSpace X] :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → X.Opens) (ε : ∀ j, LRing L (U j)),
      (∀ j, IsAffineOpen (U j)) ∧ (∀ j, IsChart L (ε j)) ∧ ⨆ j, U j = ⊤ := by
  choose U hpU hU hch using fun p : X ↦ exists_isAffineOpen_isChart (L := L) p
  choose ε hε using hch
  obtain ⟨F, hF⟩ := (isCompact_univ (X := X)).elim_finite_subcover (fun p ↦ (U p : Set X))
    (fun p ↦ (U p).isOpen) fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hpU p⟩
  refine ⟨{p // p ∈ F}, inferInstance, fun j ↦ U j, fun j ↦ ε j, fun j ↦ hU j, fun j ↦ hε j,
    top_le_iff.mp fun p _ ↦ Opens.mem_iSup.mpr ?_⟩
  obtain ⟨q, hq, h⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ p))
  exact ⟨⟨q, hq⟩, h⟩

/-- Let `ε_j` be charts of `L` over a cover `U_j` with `ε_d = g_{ad} ε_a`, and `θ_j` functions on
`U_j` with `θ_a = g_{ad} ^ k θ_d`.  Then there is a section of `L^{⊗ k}` whose nonvanishing locus
meets each `U_j` in the basic open of `θ_j`. -/
theorem exists_section_of_transition {ι : Type u} {U : ι → X.Opens} (hU : ⨆ j, U j = ⊤)
    {ε : ∀ j, LRing L (U j)} (hε : ∀ j, IsChart L (ε j)) {g : ∀ a d, Γ(X, U a ⊓ U d)}
    (hg : ∀ a d, res inf_le_right (ε d) = alg L (U a ⊓ U d) (g a d) * res inf_le_left (ε a) ^ 1)
    {k : ℕ} {θ : ∀ j, Γ(X, U j)}
    (hθ : ∀ a d, θ a |_ (U a ⊓ U d) = g a d ^ k * θ d |_ (U a ⊓ U d)) :
    ∃ T : Γ(pow L k, ⊤), ∀ j,
      (U j : Set X) ∩ DCAG.Ample.nonvanishingLocus (pow L k) T = X.basicOpen (θ j) := by
  choose T hT using fun j ↦ (((hε j).1.pow k).alg_mul (θ j)).of_eq (mul_one (k : ℤ))
  have hglue : ∀ a d, pres (inf_le_left : U a ⊓ U d ≤ U a) (T a) =
      pres (inf_le_right : U a ⊓ U d ≤ U d) (T d) := by
    intro a d
    refine incl_injective _ ?_
    rw [← res_incl, ← res_incl, hT a, hT d, res_alg_mul_pow, res_alg_mul_pow, hg a d]
    change alg L _ (θ a |_ (U a ⊓ U d)) * _ = alg L _ (θ d |_ (U a ⊓ U d)) * _
    rw [hθ a d, map_mul, map_pow]
    ring
  obtain ⟨T₀, hT₀, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨(pow L k).presheaf, (pow L k).isSheaf⟩ : TopCat.Sheaf Ab X)
    U ⊤ (fun j ↦ homOfLE le_top) hU.ge T hglue
  refine ⟨T₀, fun j ↦ ?_⟩
  rw [← nonvanishingLocusOn_res, ← (hε j).nonvanishingLocusOn_eq k (hT j)]
  exact congrArg _ (hT₀ j)

/-! ### The lift -/

/-- Let `i : Z ⟶ X` be a first-order thickening of a quasi-compact separated scheme, `L` an
invertible module on `X`, and `t` a section of `i^* L^{⊗ n}` with affine nonvanishing locus.  Then
there are `N > 0` and a section `T` of `L^{⊗ nN}` with `i⁻¹(X_T) = Z_t`. -/
theorem exists_preimage_nonvanishingLocus_eq [IsClosedImmersion i] (hker : i.ker ^ 2 = ⊥)
    [X.IsSeparated] [CompactSpace X] (n : ℕ)
    (t : Γ(DCAG.AmpleLocallyClosed.pullbackModule i (pow L n), ⊤)) (Wt : Z.Opens)
    (hWt : (Wt : Set Z) = DCAG.Ample.nonvanishingLocus _ t) (hWaff : IsAffineOpen Wt) :
    ∃ N : ℕ, 0 < N ∧ ∃ T : Γ(pow L ((n * N : ℕ) : ℤ), ⊤),
      i.base ⁻¹' DCAG.Ample.nonvanishingLocus (pow L ((n * N : ℕ) : ℤ)) T =
        DCAG.Ample.nonvanishingLocus _ t := by
  have hk : DCAG.Thickenings.IsFirstOrderThickening i := ⟨inferInstance, hker⟩
  have hi : DCAG.Thickenings.IsThickening i := hk.isThickening
  obtain ⟨V, rfl⟩ : ∃ V : X.Opens, i ⁻¹ᵁ V = Wt := ⟨_, hi.preimage_opensCongr Wt⟩
  have hVaff : IsAffineOpen V :=
    (DCAG.Thickenings.isAffineOpen_iff_isAffineOpen_preimage hi V).mpr hWaff
  obtain ⟨ι, _, U, ε, hU, hε, hcov⟩ := exists_finite_isChart L
  choose b hb using fun j ↦ exists_up_eq t (hU j)
  obtain ⟨c, hc⟩ := exists_up_eq t hVaff
  choose β hβ using fun j ↦ (hε j).exists_eq (k := n) ⟨b j, rfl⟩
  choose γ hγ using fun j ↦ ((hε j).res (inf_le_right : V ⊓ U j ≤ U j)).exists_eq (k := n)
    ⟨pres (inf_le_left : V ⊓ U j ≤ V) c, rfl⟩
  choose g hg using fun a d ↦ ((hε a).res (inf_le_left : U a ⊓ U d ≤ U a)).exists_eq (k := 1)
    (((hε d).1.res (inf_le_right : U a ⊓ U d ≤ U d)).of_eq Nat.cast_one.symm)
  have hres : ∀ {W : X.Opens} (j : ι) (h : W ≤ U j), incl n (pres h (b j)) =
      alg L W (TopCat.Presheaf.restrictOpen (β j) W h) * res h (ε j) ^ n := fun j h ↦ by
    rw [← res_incl, hβ j, res_alg_mul_pow]
  obtain ⟨N, hN, θ, hθ, hθg⟩ := exists_corrected_functions hk hU
    (fun a d ↦ (hU a).inf (hU d)) (V := V) (β := β) (γ := γ) (u := fun a d ↦ g a d ^ n)
    (fun j ↦ inf_eq_basicOpen_of_up_eq hi hWt (hε j) (hb j) (hβ j))
    (fun a d ↦ app_sub_eq_zero_of_up_eq ((hε a).res inf_le_left) (up_pres_of_up_eq _ (hb a))
      (up_pres_of_up_eq _ (hb d)) (hres a inf_le_left)
      (by rw [hres d inf_le_right, hg a d, map_mul, map_pow]; ring))
    (fun j ↦ app_sub_eq_zero_of_up_eq ((hε j).res inf_le_right) (up_pres_of_up_eq _ (hb j))
      (up_pres_of_up_eq _ hc) (hres j inf_le_right) (hγ j))
    (fun a d ↦ restrictOpen_eq_pow_mul_restrictOpen (hε a) (hg a d) (hγ a) (hγ d))
  obtain ⟨T, hT⟩ := exists_section_of_transition hcov hε hg (k := n * N) (θ := θ)
    fun a d ↦ by rw [hθg a d, pow_mul]
  refine ⟨N, hN, T, ?_⟩
  exact (congrArg (i.base ⁻¹' ·) (eq_of_inter_eq hcov V fun j ↦ by
    rw [hT j, hθ j, Opens.coe_inf, Set.inter_comm])).trans hWt

end DCAG.TwistedThickeningLift
