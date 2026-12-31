/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HomogeneousLocalization/DegreeZero/AtPrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# The degree-zero localization of a graded module at a point of `D₊(f)`

## Main results

* `HomogeneousLocalization.isLocalizedModule_atPrime`: let `𝔭` be a homogeneous prime and `f ∉ 𝔭`
  homogeneous of positive degree. Then `M_(𝔭)` is the localization of `M_(f)` at the prime of the
  fractions with numerator in `𝔭`.

## References

* [Stacks Project, Tag 00JR](https://stacks.math.columbia.edu/tag/00JR)
-/

@[expose] public section

open DirectSum

namespace DCAG.GradedModule.DegreeZeroAtPrime

open HomogeneousLocalization

/-- `LocalizedModule.liftOfLE` sends the fraction `y/s` to the fraction `y/s`. -/
private lemma liftOfLE_mk {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {S T : Submonoid R} (h : S ≤ T) (y : M) (s : S) :
    LocalizedModule.liftOfLE S T h (.mk y s) = .mk y ⟨s, h s.2⟩ := by
  rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.liftOfLE_mk', ← IsLocalizedModule.mk_eq_mk']

/-- `LocalizedModule.liftOfLE` commutes with multiplication by a fraction. -/
private lemma liftOfLE_mk_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {S T : Submonoid R} (h : S ≤ T) (a : R) (s : S) (z : LocalizedModule S M) :
    LocalizedModule.liftOfLE S T h (Localization.mk a s • z) =
      Localization.mk a ⟨s, h s.2⟩ • LocalizedModule.liftOfLE S T h z := by
  induction z using LocalizedModule.induction_on with
  | _ y t => simp only [LocalizedModule.mk_smul_mk, liftOfLE_mk]; rfl

variable {σ τ A M : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] [AddCommGroup M]
  [Module A M] [SetLike τ M] [AddSubmonoidClass τ M] (𝒜 : ℕ → σ) [GradedRing 𝒜] (ℳ : ℤ → τ)

/-- The fractions `y/g` in `M_x` with `y` and `g` homogeneous of the same degree. -/
private abbrev degreeZero (x : Submonoid A) : Set (LocalizedModule x M) :=
  {z | ∃ (i : ℕ) (y : M) (g : x), y ∈ ℳ (i : ℤ) ∧ (g : A) ∈ 𝒜 i ∧ z = .mk y g}

variable {𝒜 ℳ}
  (hℳ : ∀ (i : ℕ) (j : ℤ) (a : A) (y : M), a ∈ 𝒜 i → y ∈ ℳ j → a • y ∈ ℳ (i + j))

include hℳ in
/-- For `y` homogeneous of degree `e`, the component of degree `i + e` of `c • y` is `cᵢ • y`. -/
private lemma coe_decompose_smul [DirectSum.Decomposition ℳ] {e : ℤ} {y : M} (hy : y ∈ ℳ e) (c : A)
    (i : ℕ) : (decompose ℳ (c • y) (i + e) : M) = (decompose 𝒜 c i : A) • y := by
  classical
  induction c using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous j c =>
    have hc := hℳ j e c y c.2 hy
    obtain rfl | hij := eq_or_ne j i
    · rw [decompose_of_mem_same ℳ hc, decompose_of_mem_same 𝒜 c.2]
    · rw [decompose_of_mem_ne ℳ hc (by lia), decompose_of_mem_ne 𝒜 c.2 hij, zero_smul]
  | add c c' hc hc' => simp only [add_smul, decompose_add, add_apply, AddMemClass.coe_add, hc, hc']

omit [AddSubmonoidClass τ M] in
include hℳ in
/-- The product of homogeneous fractions of degree zero has degree zero. -/
private lemma mk_smul_mem_degreeZero {x : Submonoid A} {i : ℕ} {a : A} {s : x} (ha : a ∈ 𝒜 i)
    (hs : (s : A) ∈ 𝒜 i) {z : LocalizedModule x M} (hz : z ∈ degreeZero 𝒜 ℳ x) :
    Localization.mk a s • z ∈ degreeZero 𝒜 ℳ x := by
  obtain ⟨j, y, g, hy, hg, rfl⟩ := hz
  exact ⟨i + j, a • y, s * g, by simpa using hℳ i j a y ha hy, SetLike.mul_mem_graded hs hg,
    LocalizedModule.mk_smul_mk ..⟩

include hℳ in
/-- The fractions of degree zero form a submodule over every ring that acts through homogeneous
fractions of degree zero. -/
private lemma mem_degreeZero_of_mem_span {R : Type*} [CommRing R] {x : Submonoid A}
    [Module R (LocalizedModule x M)]
    (hR : ∀ r : R, ∃ (i : ℕ) (a : A) (s : x), a ∈ 𝒜 i ∧ (s : A) ∈ 𝒜 i ∧
      ∀ z : LocalizedModule x M, r • z = Localization.mk a s • z) {z : LocalizedModule x M}
    (hz : z ∈ Submodule.span R (degreeZero 𝒜 ℳ x)) : z ∈ degreeZero 𝒜 ℳ x := by
  induction hz using Submodule.span_induction with
  | mem z hz => exact hz
  | zero => exact ⟨0, 0, 1, zero_mem _, SetLike.one_mem_graded 𝒜, (LocalizedModule.zero_mk 1).symm⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨i, y, g, hy, hg, rfl⟩ := hz
    obtain ⟨i', y', g', hy', hg', rfl⟩ := hz'
    refine ⟨i + i', (g' : A) • y + (g : A) • y', g * g', ?_, SetLike.mul_mem_graded hg hg',
      LocalizedModule.mk_add_mk ..⟩
    rw [Nat.cast_add]
    exact add_mem (add_comm (i : ℤ) i' ▸ hℳ i' i g' y hg' hy) (hℳ i i' g y' hg hy')
  | smul r z _ hz =>
    obtain ⟨i, a, s, ha, hs, hr⟩ := hR r
    exact hr z ▸ mk_smul_mem_degreeZero hℳ ha hs hz

/-- If `a` and `s` lie in the submonoid, then `a/s` acts bijectively. -/
private lemma mk_smul_mk_smul {x : Submonoid A} (a s : x) (z : LocalizedModule x M) :
    Localization.mk (s : A) a • Localization.mk (a : A) s • z = z := by
  rw [smul_smul, Localization.mk_mul, mul_comm (s : A), ← Submonoid.coe_mul, mul_comm a,
    Localization.mk_self, one_smul]

include hℳ in
/-- A ring element that acts on `M_x` through `a/s`, with `a` and `s` in `x` homogeneous of the same
degree, acts bijectively on the fractions of degree zero. -/
private lemma isUnit_algebraMap_end_of_smul_eq {R : Type*} [CommRing R] {x : Submonoid A}
    [Module R (LocalizedModule x M)]
    (hR : ∀ r : R, ∃ (i : ℕ) (a : A) (s : x), a ∈ 𝒜 i ∧ (s : A) ∈ 𝒜 i ∧
      ∀ z : LocalizedModule x M, r • z = Localization.mk a s • z) (r : R) {i : ℕ} {a s : x}
    (ha : (a : A) ∈ 𝒜 i) (hs : (s : A) ∈ 𝒜 i)
    (hr : ∀ z : LocalizedModule x M, r • z = Localization.mk (a : A) s • z) :
    IsUnit (algebraMap R (Module.End R (Submodule.span R (degreeZero 𝒜 ℳ x))) r) := by
  refine (Module.End.isUnit_iff _).mpr ⟨fun z z' h ↦ Subtype.ext ?_, fun z ↦
    ⟨⟨Localization.mk (s : A) a • z, Submodule.subset_span
      (mk_smul_mem_degreeZero hℳ hs ha (mem_degreeZero_of_mem_span hℳ hR z.2))⟩, Subtype.ext ?_⟩⟩
  · have h : r • (z : LocalizedModule x M) = r • z' := congr(($h).1)
    rw [← mk_smul_mk_smul a s (z : LocalizedModule x M), ← hr, h, hr, mk_smul_mk_smul]
  · exact (hr _).trans (mk_smul_mk_smul s a _)

include hℳ in
/-- The map from the fractions of degree zero in `M_x` to those in `M_{x'}`, for `x ≤ x'`, over a
ring that acts through homogeneous fractions of degree zero. -/
private noncomputable def degreeZeroMap {R : Type*} [CommRing R] {x x' : Submonoid A} (h : x ≤ x')
    [Module R (LocalizedModule x M)] [Module R (LocalizedModule x' M)]
    (hR : ∀ r : R, ∃ (i : ℕ) (a : A) (s : x), a ∈ 𝒜 i ∧ (s : A) ∈ 𝒜 i ∧
      (∀ z : LocalizedModule x M, r • z = Localization.mk a s • z) ∧
      ∀ z : LocalizedModule x' M, r • z = Localization.mk a ⟨s, h s.2⟩ • z) :
    Submodule.span R (degreeZero 𝒜 ℳ x) →ₗ[R] Submodule.span R (degreeZero 𝒜 ℳ x') where
  toFun z := ⟨LocalizedModule.liftOfLE _ _ h z, Submodule.subset_span <| by
    obtain ⟨i, y, g, hy, hg, hz⟩ := mem_degreeZero_of_mem_span hℳ
      (fun r ↦ let ⟨i, a, s, ha, hs, hr, _⟩ := hR r; ⟨i, a, s, ha, hs, hr⟩) z.2
    exact ⟨i, y, ⟨g, h g.2⟩, hy, hg, hz ▸ liftOfLE_mk h y g⟩⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' r z := Subtype.ext <| by
    obtain ⟨i, a, s, -, -, hr, hr'⟩ := hR r
    exact (congrArg _ (hr z)).trans ((liftOfLE_mk_smul h a s _).trans (hr' _).symm)

variable {𝔭 : Ideal A} [𝔭.IsPrime] {f : A} {m : ℕ} (hm : 0 < m) (hf𝔭 : f ∉ 𝔭)

omit [AddSubmonoidClass τ M] in
include hℳ hm in
/-- Every fraction of degree zero in `M_𝔭` is one in `M_f` after multiplication by a fraction
`cᵐ/fʲ` with `c ∉ 𝔭` of degree `j`. -/
private lemma exists_mk_smul_eq_liftOfLE {z : LocalizedModule 𝔭.primeCompl M} (hf : f ∈ 𝒜 m)
    (hz : z ∈ degreeZero 𝒜 ℳ 𝔭.primeCompl) :
    ∃ (j : ℕ) (c : A), c ∈ 𝒜 j ∧ c ∉ 𝔭 ∧ ∃ w ∈ degreeZero 𝒜 ℳ (Submonoid.powers f),
      Localization.mk (c ^ m) ⟨f ^ j, pow_mem (S := 𝔭.primeCompl) hf𝔭 j⟩ • z =
        LocalizedModule.liftOfLE _ _ (Submonoid.powers_le.mpr hf𝔭) w := by
  obtain ⟨i, y, g, hy, hg, rfl⟩ := hz
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
  have hgy := hℳ _ i _ y (SetLike.pow_mem_graded m hg) hy
  refine ⟨i, g, hg, g.2, _, ⟨(m + 1) • i, (g : A) ^ m • y, ⟨f ^ i, i, rfl⟩, ?_, ?_, rfl⟩, ?_⟩
  · simpa [add_mul] using hgy
  · simpa [mul_comm] using SetLike.pow_mem_graded i hf
  · rw [LocalizedModule.mk_smul_mk, liftOfLE_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, smul_smul]
    congr 1
    ring

include hℳ hm in
/-- A fraction of degree zero in `M_f` that vanishes in `M_𝔭` is killed by a fraction `cᵐ/fʲ` with
`c ∉ 𝔭` of degree `j`. -/
private lemma exists_mk_smul_eq_zero [DirectSum.Decomposition ℳ] (h𝔭 : 𝔭.IsHomogeneous 𝒜)
    {z : LocalizedModule (Submonoid.powers f) M} (hz : z ∈ degreeZero 𝒜 ℳ (Submonoid.powers f))
    (h : LocalizedModule.liftOfLE _ 𝔭.primeCompl (Submonoid.powers_le.mpr hf𝔭) z = 0) :
    ∃ (j : ℕ) (c : A), c ∈ 𝒜 j ∧ c ∉ 𝔭 ∧
      Localization.mk (c ^ m) (⟨f ^ j, j, rfl⟩ : Submonoid.powers f) • z = 0 := by
  classical
  obtain ⟨i, y, g, hy, hg, rfl⟩ := hz
  rw [liftOfLE_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h
  obtain ⟨u, hu⟩ := h
  have hu : (u : A) • y = 0 := by simpa [Submonoid.smul_def] using hu
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (decompose 𝒜 (u : A) j : A) ∉ 𝔭 := by
    by_contra hcon
    exact u.2 ((h𝔭.mem_iff 𝒜).mpr (by simpa using hcon))
  refine ⟨j, _, (decompose 𝒜 (u : A) j).2, hj, ?_⟩
  rw [LocalizedModule.mk_smul_mk, ← Nat.sub_add_cancel hm, pow_succ, mul_smul,
    ← coe_decompose_smul hℳ hy, hu]
  simp

include hℳ hm in
/-- Let `R` act on `M_f` and `M_𝔭` through homogeneous fractions of degree zero, and let `S` be a
submonoid of `R`. If the elements of `S` act on `M_𝔭` through fractions with numerator outside `𝔭`,
and every fraction `cᵐ/fʲ` with `c ∉ 𝔭` of degree `j` is the action of an element of `S`, then the
fractions of degree zero in `M_𝔭` are the localization at `S` of those in `M_f`. -/
private lemma isLocalizedModule_degreeZeroMap [DirectSum.Decomposition ℳ] (h𝔭 : 𝔭.IsHomogeneous 𝒜)
    (hf : f ∈ 𝒜 m) {R : Type*} [CommRing R] [Module R (LocalizedModule (Submonoid.powers f) M)]
    [Module R (LocalizedModule 𝔭.primeCompl M)] (S : Submonoid R)
    (hle : Submonoid.powers f ≤ 𝔭.primeCompl)
    (hR : ∀ r : R, ∃ (i : ℕ) (a : A) (s : Submonoid.powers f), a ∈ 𝒜 i ∧ (s : A) ∈ 𝒜 i ∧
      (∀ z : LocalizedModule (Submonoid.powers f) M, r • z = Localization.mk a s • z) ∧
      ∀ z : LocalizedModule 𝔭.primeCompl M, r • z = Localization.mk a ⟨s, hle s.2⟩ • z)
    (hS : ∀ r ∈ S, ∃ (i : ℕ) (a s : 𝔭.primeCompl), (a : A) ∈ 𝒜 i ∧ (s : A) ∈ 𝒜 i ∧
      ∀ z : LocalizedModule 𝔭.primeCompl M, r • z = Localization.mk (a : A) s • z)
    (hc : ∀ (j : ℕ) (c : A), c ∈ 𝒜 j → c ∉ 𝔭 → ∃ r ∈ S,
      (∀ z : LocalizedModule (Submonoid.powers f) M,
        r • z = Localization.mk (c ^ m) (⟨f ^ j, j, rfl⟩ : Submonoid.powers f) • z) ∧
      ∀ z : LocalizedModule 𝔭.primeCompl M,
        r • z = Localization.mk (c ^ m) ⟨f ^ j, hle ⟨j, rfl⟩⟩ • z) :
    IsLocalizedModule S (degreeZeroMap hℳ hle hR) := by
  have hR₂ (r : R) : ∃ (i : ℕ) (a : A) (s : 𝔭.primeCompl), a ∈ 𝒜 i ∧ (s : A) ∈ 𝒜 i ∧
      ∀ z : LocalizedModule 𝔭.primeCompl M, r • z = Localization.mk a s • z :=
    let ⟨i, a, s, ha, hs, _, h⟩ := hR r
    ⟨i, a, ⟨s, hle s.2⟩, ha, hs, h⟩
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_, fun {z z'} h ↦ ?_⟩
  · obtain ⟨i, a, b, ha, hb, h⟩ := hS s hs
    exact isUnit_algebraMap_end_of_smul_eq hℳ hR₂ s ha hb h
  · obtain ⟨j, c, hcj, hc𝔭, w, hw, h⟩ := exists_mk_smul_eq_liftOfLE hℳ hm (hle ⟨1, pow_one f⟩) hf
      (mem_degreeZero_of_mem_span hℳ hR₂ hy)
    obtain ⟨r, hrS, -, hr⟩ := hc j c hcj hc𝔭
    exact ⟨⟨⟨w, Submodule.subset_span hw⟩, ⟨r, hrS⟩⟩, Subtype.ext ((hr y).trans h)⟩
  · obtain ⟨j, c, hcj, hc𝔭, h⟩ := exists_mk_smul_eq_zero hℳ hm (hle ⟨1, pow_one f⟩) h𝔭
      (mem_degreeZero_of_mem_span hℳ
        (fun r ↦ let ⟨i, a, s, ha, hs, h, _⟩ := hR r; ⟨i, a, s, ha, hs, h⟩) (z - z').2)
      ((map_sub _ _ _).trans (sub_eq_zero.2 congr(($h).1)))
    obtain ⟨r, hrS, hr, -⟩ := hc j c hcj hc𝔭
    exact ⟨⟨r, hrS⟩, Subtype.ext (sub_eq_zero.1
      ((smul_sub _ _ _).symm.trans ((hr (z - z' : _)).trans h)))⟩

/-- A fraction `r` of degree `0` acts on the fractions with denominators in `S`, and on those with
denominators in `T ⊇ S`, as `a/s` with `a` and `s` homogeneous of the same degree. -/
private lemma exists_smul_eq_mk_smul {σ A M : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] [AddCommGroup M] [Module A M] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {S T : Submonoid A} (hle : S ≤ T) :
    letI : Module (HomogeneousLocalization 𝒜 S) (LocalizedModule S M) :=
      Module.compHom _ (algebraMap (HomogeneousLocalization 𝒜 S) (Localization S))
    letI : Module (HomogeneousLocalization 𝒜 S) (LocalizedModule T M) :=
      Module.compHom _ ((algebraMap (HomogeneousLocalization 𝒜 T) (Localization T)).comp
        (mapId 𝒜 hle))
    ∀ r : HomogeneousLocalization 𝒜 S, ∃ (i : ℕ) (a : A) (s : S), a ∈ 𝒜 i ∧ (s : A) ∈ 𝒜 i ∧
      (∀ z : LocalizedModule S M, r • z = Localization.mk a s • z) ∧
      ∀ z : LocalizedModule T M, r • z = Localization.mk a ⟨s, hle s.2⟩ • z :=
  mk_surjective.forall.2 fun w ↦
    ⟨_, _, ⟨w.den, w.den_mem⟩, w.num.2, w.den.2, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Let `M` be a graded module over the graded ring `A`, `𝔭` a homogeneous prime of `A` and `f ∉ 𝔭`
homogeneous of positive degree. Let `𝔭'` be the prime of `A_(f)` of the fractions `a/fⁿ` with
`a ∈ 𝔭`. Then the module `M_(𝔭)` of the fractions `y/g` of degree `0` with `g ∉ 𝔭` is the
localization of `M_(f)` at `𝔭'`. -/
@[stacks 00JR]
theorem _root_.HomogeneousLocalization.isLocalizedModule_atPrime {σ τ A M : Type*}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] [AddCommGroup M] [Module A M] [SetLike τ M]
    [AddSubmonoidClass τ M] (𝒜 : ℕ → σ) [GradedRing 𝒜] (ℳ : ℤ → τ) [DirectSum.Decomposition ℳ]
    (hℳ : ∀ (i : ℕ) (j : ℤ) (a : A) (y : M), a ∈ 𝒜 i → y ∈ ℳ j → a • y ∈ ℳ (i + j)) (𝔭 : Ideal A)
    [𝔭.IsPrime] (h𝔭 : 𝔭.IsHomogeneous 𝒜) {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) (hf𝔭 : f ∉ 𝔭)
    (𝔭' : Ideal (Away 𝒜 f)) [𝔭'.IsPrime]
    (h𝔭' : ∀ z : NumDenSameDeg 𝒜 (Submonoid.powers f), mk z ∈ 𝔭' ↔ (z.num : A) ∈ 𝔭) :
    letI : Module (Away 𝒜 f) (LocalizedModule (Submonoid.powers f) M) :=
      Module.compHom _ (algebraMap (Away 𝒜 f) (Localization (Submonoid.powers f)))
    letI : Module (Away 𝒜 f) (LocalizedModule 𝔭.primeCompl M) :=
      Module.compHom _
        ((algebraMap (AtPrime 𝒜 𝔭) (Localization 𝔭.primeCompl)).comp
          (mapId 𝒜 (Submonoid.powers_le.mpr hf𝔭)))
    ∃ φ :
      ↥(Submodule.span (Away 𝒜 f)
            {z : LocalizedModule (Submonoid.powers f) M |
              ∃ (i : ℕ) (y : M) (g : Submonoid.powers f),
                y ∈ ℳ (i : ℤ) ∧ (g : A) ∈ 𝒜 i ∧ z = .mk y g}) →ₗ[Away 𝒜 f]
        ↥(Submodule.span (Away 𝒜 f)
            {z : LocalizedModule 𝔭.primeCompl M |
              ∃ (i : ℕ) (y : M) (g : 𝔭.primeCompl), y ∈ ℳ (i : ℤ) ∧ (g : A) ∈ 𝒜 i ∧ z = .mk y g}),
      (∀ z,
          (φ z : LocalizedModule 𝔭.primeCompl M) =
            LocalizedModule.liftOfLE _ _ (Submonoid.powers_le.mpr hf𝔭) (z : _)) ∧
        IsLocalizedModule 𝔭'.primeCompl φ := by
  have hle : Submonoid.powers f ≤ 𝔭.primeCompl := Submonoid.powers_le.mpr hf𝔭
  let _ : Module (Away 𝒜 f) (LocalizedModule (Submonoid.powers f) M) :=
    Module.compHom _ (algebraMap (Away 𝒜 f) (Localization (Submonoid.powers f)))
  let _ : Module (Away 𝒜 f) (LocalizedModule 𝔭.primeCompl M) :=
    Module.compHom _ ((algebraMap (AtPrime 𝒜 𝔭) (Localization 𝔭.primeCompl)).comp (mapId 𝒜 hle))
  refine ⟨degreeZeroMap hℳ hle (exists_smul_eq_mk_smul hle), fun z ↦ rfl,
    isLocalizedModule_degreeZeroMap hℳ hm h𝔭 hf 𝔭'.primeCompl hle _
      (mk_surjective.forall.2 fun w hw ↦ ⟨_, ⟨w.num, fun h ↦ hw ((h𝔭' w).2 h)⟩,
        ⟨w.den, hle w.den_mem⟩, w.num.2, w.den.2, fun _ ↦ rfl⟩) fun j c hc hc𝔭 ↦ ?_⟩
  -- the fraction `cᵐ/fʲ`
  let r : NumDenSameDeg 𝒜 (Submonoid.powers f) := ⟨m • j, ⟨c ^ m, SetLike.pow_mem_graded m hc⟩,
    ⟨f ^ j, by simpa [mul_comm] using SetLike.pow_mem_graded j hf⟩, j, rfl⟩
  exact ⟨mk r, fun h ↦ hc𝔭 (‹𝔭.IsPrime›.mem_of_pow_mem _ ((h𝔭' r).1 h)), fun _ ↦ rfl, fun _ ↦ rfl⟩

end DCAG.GradedModule.DegreeZeroAtPrime
