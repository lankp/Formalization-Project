/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalRing/EmbeddingDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Regular.Free
public import Preliminaries.CommutativeAlgebra.LocalRing.MinimalGenerators

/-!
# The embedding dimension and the projective dimension of the residue field

## Main results

* `IsLocalRing.finrank_cotangentSpace_le_projectiveDimension_residueField`:
  `dim_κ(𝔪 ⧸ 𝔪²) ≤ pd_R(κ)` for a Noetherian local ring `R`.

## References

* [Stacks Project, Tag 00OA](https://stacks.math.columbia.edu/tag/00OA)
-/

@[expose] public section

universe u

public section

namespace DCAG.LocalRing.EmbeddingDimension

open CategoryTheory IsLocalRing Pointwise

/-- A module has projective dimension at most `0` if and only if it is projective. -/
private theorem hasProjectiveDimensionLE_zero_iff_projective {R : Type u} [Ring R] {M : Type u}
    [AddCommGroup M] [Module R M] :
    HasProjectiveDimensionLE (ModuleCat.of R M) 0 ↔ Module.Projective R M := by
  rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]

/-- A projective module has projective dimension at most `n`, for every `n`. -/
private theorem hasProjectiveDimensionLE_of_projective {R : Type u} [Ring R] {M : Type u}
    [AddCommGroup M] [Module R M] [Module.Projective R M] (n : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  have : HasProjectiveDimensionLE (ModuleCat.of R M) 0 :=
    hasProjectiveDimensionLE_zero_iff_projective.mpr ‹_›
  infer_instance

/-- The kernel of a surjection from a projective module onto a module of projective dimension at
most `n + 1` has projective dimension at most `n`. -/
private theorem hasProjectiveDimensionLE_ker_of_projective {R : Type u} [Ring R] {F M : Type u}
    [AddCommGroup F] [Module R F] [Module.Projective R F] [AddCommGroup M] [Module R M]
    {f : F →ₗ[R] M} (hf : Function.Surjective f) (n : ℕ)
    (h : HasProjectiveDimensionLE (ModuleCat.of R M) (n + 1)) :
    HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker f)) n :=
  (LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₁ (n + 1)
    (hasProjectiveDimensionLE_of_projective n) h

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- A local ring whose residue field is projective as a module over it is a field: the residue
field is then finite free, so its annihilator is zero, while the maximal ideal annihilates it. -/
private theorem isField_of_projective_residueField
    (h : Module.Projective R (ResidueField R)) : IsField R := by
  have hfree : Module.Free R (ResidueField R) := by
    have := h
    exact Module.free_of_flat_of_isLocalRing
  have hann : Module.annihilator R (ResidueField R) = ⊥ :=
    Module.annihilator_eq_bot.mpr inferInstance
  rw [isField_iff_maximalIdeal_eq, ← le_bot_iff, ← hann]
  intro x hx
  rw [Module.mem_annihilator]
  intro m
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := maximalIdeal R) m
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mul_mem_right _ _ hx)

omit [IsNoetherianRing R] in
/-- If the residue field has projective dimension at most `n + 1`, then the maximal ideal has
projective dimension at most `n`. -/
private theorem hasProjectiveDimensionLE_maximalIdeal {n : ℕ}
    (h : HasProjectiveDimensionLE (ModuleCat.of R (ResidueField R)) (n + 1)) :
    HasProjectiveDimensionLE (ModuleCat.of R (maximalIdeal R)) n :=
  have := hasProjectiveDimensionLE_ker_of_projective (maximalIdeal R).mkQ_surjective n h
  ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
    (M := ModuleCat.of R (LinearMap.ker (maximalIdeal R).mkQ))
    (LinearEquiv.ofEq _ _ (maximalIdeal R).ker_mkQ) n

omit [IsLocalRing R]
  [IsNoetherianRing R] in
/-- If `x` is a nonzerodivisor on `M`, then `ker π / x ker π → F / x F` is injective for a map
`π : F → M`. -/
private lemma injective_quotSMulTop_map_ker {F M : Type*} [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M] (π : F →ₗ[R] M) {x : R} (hx : IsSMulRegular M x) :
    Function.Injective (QuotSMulTop.map x (LinearMap.ker π).subtype) := by
  have h₀ : Function.Exact (0 : LinearMap.ker π →ₗ[R] LinearMap.ker π) (LinearMap.ker π).subtype :=
    (LinearMap.exact_zero_iff_injective _ _).mpr (LinearMap.ker π).injective_subtype
  have := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last h₀
    (LinearMap.exact_subtype_ker_map π) hx
  rw [map_zero] at this
  exact (LinearMap.exact_zero_iff_injective _ _).mp this

/-- If `x` is a nonzerodivisor on `R` and on a finite module `M`, then
`pd_{R/xR}(M/xM) ≤ pd_R(M)`. -/
private theorem hasProjectiveDimensionLE_quotSMulTop {x : R} (hx : IsSMulRegular R x) :
    ∀ (n : ℕ) (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Finite R M),
      IsSMulRegular M x → HasProjectiveDimensionLE (ModuleCat.of R M) n →
        HasProjectiveDimensionLE
          (ModuleCat.of (R ⧸ Ideal.span ({x} : Set R)) (QuotSMulTop x M)) n := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ h
    have := hasProjectiveDimensionLE_zero_iff_projective.mp h
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    exact hasProjectiveDimensionLE_zero_iff_projective.mpr Module.Projective.of_free
  | succ n ih =>
    intro M _ _ _ hxM h
    obtain ⟨F, _, _, _, _, π, hπ⟩ := Module.exists_finite_presentation R M
    have hxF : IsSMulRegular F x :=
      Module.Flat.isSMulRegular_of_isRegular (isLeftRegular_iff_isRegular.mp hx)
    let K := LinearMap.ker π
    have hsurj : Function.Surjective (algebraMap R (R ⧸ Ideal.span ({x} : Set R))) :=
      Ideal.Quotient.mk_surjective
    let f := (QuotSMulTop.map x K.subtype).extendScalarsOfSurjective hsurj
    let g := (QuotSMulTop.map x π).extendScalarsOfSurjective hsurj
    have hex : Function.Exact f g := QuotSMulTop.map_exact x (LinearMap.exact_subtype_ker_map π) hπ
    have hS : (ModuleCat.shortComplexOfCompEqZero f g hex.linearMap_comp_eq_zero).ShortExact :=
      { exact := ModuleCat.shortComplex_exact _ hex
        mono_f := (ModuleCat.mono_iff_injective _).mpr (injective_quotSMulTop_map_ker π hxM)
        epi_g := (ModuleCat.epi_iff_surjective _).mpr (QuotSMulTop.map_surjective x hπ) }
    have : Module.Projective (R ⧸ Ideal.span ({x} : Set R)) (QuotSMulTop x F) := .of_free
    exact hS.hasProjectiveDimensionLT_X₃ (n + 1)
      (ih K inferInstance inferInstance inferInstance (hxF.submodule _ x)
        (hasProjectiveDimensionLE_ker_of_projective hπ n h))
      (hasProjectiveDimensionLE_of_projective _)

omit [IsNoetherianRing R] in
/-- A finite module over a local ring has a surjection from a finite free module `F` whose kernel
lies in `𝔪F`. See also [SGA, 6 I 1.3]. -/
private theorem exists_surjective_forall_mem_maximalIdeal_of_mem_ker
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (s : Set M) (_ : Finite s) (f : (s →₀ R) →ₗ[R] M), Function.Surjective f ∧
      ∀ a ∈ LinearMap.ker f, ∀ i, a i ∈ maximalIdeal R := by
  obtain ⟨s, hs, hspan⟩ :=
    (Module.Finite.fg_top (R := R) (M := M)).exists_span_set_encard_eq_spanFinrank
  classical
  have hfin : s.Finite := Set.finite_of_encard_eq_coe hs
  refine ⟨s, hfin, Finsupp.linearCombination R (↑), ?_, fun a ha i ↦ ?_⟩
  · rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe, hspan]
  by_contra hai
  obtain ⟨u, hu⟩ := not_not.mp ((mem_maximalIdeal _).not.mp hai)
  -- `i` lies in the span of the other generators
  have hi : (i : M) ∈ Submodule.span R (s \ {(i : M)}) := by
    rw [← Submodule.smul_mem_iff' _ u, Units.smul_def, hu]
    have h := LinearMap.mem_ker.mp ha
    rw [← Finsupp.single_add_erase i a, map_add, Finsupp.linearCombination_single] at h
    rw [eq_neg_of_add_eq_zero_left h]
    refine neg_mem (Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨j.2, fun hji ↦ ?_⟩))
    rw [Finsupp.support_erase] at hj
    exact Finset.ne_of_mem_erase hj (Subtype.ext hji)
  have hle := Submodule.spanFinrank_span_le_encard (R := R) (s \ {(i : M)})
  rw [← Submodule.span_insert_eq_span hi, Set.insert_sdiff_self_of_mem i.2, hspan, ← hs] at hle
  exact absurd hle (not_le.mpr (hfin.sdiff.encard_lt_encard (Set.sdiff_singleton_ssubset.mpr i.2)))

/-- If the maximal ideal annihilates some `y ≠ 0`, then finite modules of finite projective
dimension are free. -/
private theorem free_of_hasProjectiveDimensionLE_of_mul_eq_zero
    {y : R} (hy : y ≠ 0) (hann : ∀ c ∈ maximalIdeal R, c * y = 0) :
    ∀ (n : ℕ) (M : Type u) (_ : AddCommGroup M) (_ : Module R M) (_ : Module.Finite R M),
      HasProjectiveDimensionLE (ModuleCat.of R M) n → Module.Free R M := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ h
    have := hasProjectiveDimensionLE_zero_iff_projective.mp h
    exact Module.free_of_flat_of_isLocalRing
  | succ n ih =>
    intro M _ _ _ h
    obtain ⟨s, _, f, hf, hker⟩ := exists_surjective_forall_mem_maximalIdeal_of_mem_ker (R := R) M
    have : Module.Free R (LinearMap.ker f) := ih _ inferInstance inferInstance inferInstance
      (hasProjectiveDimensionLE_ker_of_projective hf n h)
    let b := Module.Free.chooseBasis R (LinearMap.ker f)
    have hempty : IsEmpty (Module.Free.ChooseBasisIndex R (LinearMap.ker f)) := by
      refine ⟨fun i ↦ hy ?_⟩
      have hz : y • b i = 0 := Subtype.ext <| Finsupp.ext fun j ↦ by
        simpa [mul_comm] using hann _ (hker _ (b i).2 j)
      simpa using congr(b.repr $hz i)
    have hbot : LinearMap.ker f = ⊥ :=
      (Submodule.subsingleton_iff_eq_bot).mp b.repr.toEquiv.subsingleton
    exact Module.Free.of_equiv (LinearEquiv.ofBijective f ⟨LinearMap.ker_eq_bot.mp hbot, hf⟩)

/-- If the residue field has finite projective dimension and `𝔪` is an associated prime of `R`,
then `𝔪 = 0`. -/
private theorem maximalIdeal_eq_bot_of_mem_associatedPrimes {n : ℕ}
    (h : HasProjectiveDimensionLE (ModuleCat.of R (ResidueField R)) n)
    (hass : maximalIdeal R ∈ associatedPrimes R R) : maximalIdeal R = ⊥ := by
  obtain ⟨-, y, hy⟩ := isAssociatedPrime_iff.mp hass
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr
      (hy ▸ Submodule.mem_colon_singleton.mpr (by simp)))
  have hann : ∀ c ∈ maximalIdeal R, c * y = 0 := by
    intro c hc
    rw [hy, Submodule.mem_colon_singleton] at hc
    simpa using hc
  have := free_of_hasProjectiveDimensionLE_of_mul_eq_zero hy0 hann n (ResidueField R)
    inferInstance inferInstance inferInstance h
  exact isField_iff_maximalIdeal_eq.mp
    (isField_of_projective_residueField Module.Projective.of_free)

/-- If the residue field has finite projective dimension and `𝔪 ≠ 0`, then `𝔪 ∖ 𝔪²` contains a
nonzerodivisor. -/
private theorem exists_isSMulRegular_notMem_sq {n : ℕ} (hm : maximalIdeal R ≠ ⊥)
    (h : HasProjectiveDimensionLE (ModuleCat.of R (ResidueField R)) n) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ IsSMulRegular R x := by
  have hsqtop : maximalIdeal R ^ 2 ≠ ⊤ :=
    ((Ideal.pow_le_self two_ne_zero).trans_lt (maximalIdeal.isMaximal R).lt_top).ne
  have hnot : maximalIdeal R ∉ insert (maximalIdeal R ^ 2) (associatedPrimes R R) := by
    rintro (heq | hass)
    · exact hm (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _
        (IsNoetherian.noetherian _) (by rw [smul_eq_mul, ← pow_two]; exact heq.le)
        (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge)
    · exact hm (maximalIdeal_eq_bot_of_mem_associatedPrimes h hass)
  rw [← Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite ((associatedPrimes.finite R R).insert _)
    (maximalIdeal R ^ 2) (maximalIdeal R ^ 2) (fun I hI hne _ ↦ (hI.resolve_left hne).isPrime)
    hsqtop hsqtop, Set.not_subset] at hnot
  obtain ⟨x, hxm, hx⟩ := hnot
  simp only [Set.mem_iUnion, exists_prop, not_exists, not_and, Set.mem_insert_iff] at hx
  refine ⟨x, hxm, hx _ (.inl rfl), isSMulRegular_iff_right_eq_zero_of_smul.mpr fun y hy ↦ ?_⟩
  by_contra hy0
  have : x ∈ ⋃ p ∈ associatedPrimes R R, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    exact ⟨y, hy0, hy⟩
  obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp this
  exact hx p (.inr hp) hxp

omit [IsNoetherianRing R] in
/-- If the maximal ideal annihilates `y ∈ M ∖ 𝔪M`, then the residue field is a direct summand of
`M`. -/
private theorem nonempty_retract_residueField {M : Type u} [AddCommGroup M] [Module R M] {y : M}
    (hy : ∀ c ∈ maximalIdeal R, c • y = 0) (hym : y ∉ maximalIdeal R • (⊤ : Submodule R M)) :
    Nonempty (Retract (ModuleCat.of R (ResidueField R)) (ModuleCat.of R M)) := by
  let q := (maximalIdeal R • (⊤ : Submodule R M)).mkQ
  have : IsScalarTower R (R ⧸ maximalIdeal R) (M ⧸ maximalIdeal R • (⊤ : Submodule R M)) :=
    inferInstance
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (R ⧸ maximalIdeal R) (x := q y)
    (by simpa [q] using hym)
  let i : ResidueField R →ₗ[R] M := (maximalIdeal R).liftQ (LinearMap.toSpanSingleton R M y) hy
  let r : M →ₗ[R] ResidueField R := φ.restrictScalars R ∘ₗ q
  refine ⟨⟨ModuleCat.ofHom i, ModuleCat.ofHom r, ?_⟩⟩
  rw [← ModuleCat.ofHom_comp]
  refine congrArg ModuleCat.ofHom (Submodule.linearMap_qext _ (LinearMap.ext_ring ?_))
  exact (congrArg (φ <| q ·) (one_smul R y)).trans hφ

omit [IsNoetherianRing R] in
/-- For `x ∈ 𝔪 ∖ 𝔪²` the projective dimension of the residue field over `R/xR` is at most that of
`𝔪/x𝔪`. -/
private theorem hasProjectiveDimensionLE_residueField_quotient {x : R} (hxm : x ∈ maximalIdeal R)
    (hx2 : x ∉ maximalIdeal R ^ 2)
    [IsLocalRing (R ⧸ Ideal.span ({x} : Set R))] (n : ℕ)
    (h : HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span ({x} : Set R))
      (QuotSMulTop x (maximalIdeal R))) n) :
    HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span ({x} : Set R))
      (ResidueField (R ⧸ Ideal.span ({x} : Set R)))) n := by
  have hmax : maximalIdeal (R ⧸ Ideal.span ({x} : Set R)) = (maximalIdeal R).map (algebraMap R _) :=
    (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  let y : QuotSMulTop x (maximalIdeal R) := Submodule.Quotient.mk ⟨x, hxm⟩
  have hy : ∀ c ∈ maximalIdeal (R ⧸ Ideal.span ({x} : Set R)), c • y = 0 := by
    rw [hmax]
    intro d hd
    obtain ⟨c, hc, rfl⟩ := (Ideal.mem_map_iff_of_surjective (algebraMap R _)
      Ideal.Quotient.mk_surjective).mp hd
    rw [algebraMap_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact (Submodule.mem_smul_pointwise_iff_exists _ x _).mpr
      ⟨⟨c, hc⟩, trivial, Subtype.ext (mul_comm x c)⟩
  have hym : y ∉ maximalIdeal (R ⧸ Ideal.span ({x} : Set R)) •
      (⊤ : Submodule (R ⧸ Ideal.span ({x} : Set R)) (QuotSMulTop x (maximalIdeal R))) := by
    rw [hmax, ← Submodule.restrictScalars_mem R, Ideal.smul_restrictScalars,
      Submodule.restrictScalars_top, ← Submodule.range_mkQ, LinearMap.range_eq_map,
      ← Submodule.map_smul'']
    intro hmem
    have hmem := Submodule.mem_comap (f := (x • (⊤ : Submodule R (maximalIdeal R))).mkQ)
      (x := ⟨x, hxm⟩) |>.mpr hmem
    rw [Submodule.comap_map_mkQ, ← Submodule.ideal_span_singleton_smul, sup_eq_right.mpr
      (Submodule.smul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr hxm))] at hmem
    have := Submodule.mem_map_of_mem (f := (maximalIdeal R).subtype) hmem
    rw [Submodule.map_smul'', Submodule.map_subtype_top, smul_eq_mul, ← pow_two] at this
    exact hx2 this
  exact (nonempty_retract_residueField hy hym).some.hasProjectiveDimensionLT (n + 1)

/-- If the residue field of a Noetherian local ring has projective dimension at most `d`, then the
maximal ideal is generated by `d` elements. -/
private theorem spanFinrank_maximalIdeal_le_of_hasProjectiveDimensionLE :
    ∀ (d : ℕ) (S : Type u) [CommRing S] [IsLocalRing S] [IsNoetherianRing S],
      HasProjectiveDimensionLE (ModuleCat.of S (ResidueField S)) d →
        (maximalIdeal S).spanFinrank ≤ d := by
  intro d
  induction d with
  | zero =>
    intro S _ _ _ h
    rw [isField_iff_maximalIdeal_eq.mp (isField_of_projective_residueField
      (hasProjectiveDimensionLE_zero_iff_projective.mp h)), Submodule.spanFinrank_bot]
  | succ d ih =>
    intro S _ _ _ h
    by_cases hm : maximalIdeal S = ⊥
    · simp [hm]
    obtain ⟨x, hxm, hx2, hx⟩ := exists_isSMulRegular_notMem_sq hm h
    have hxle : Ideal.span ({x} : Set S) ≤ maximalIdeal S :=
      (Ideal.span_singleton_le_iff_mem _).mpr hxm
    have : Nontrivial (S ⧸ Ideal.span ({x} : Set S)) := Ideal.Quotient.nontrivial_iff.mpr
      (hxle.trans_lt (maximalIdeal.isMaximal S).lt_top).ne
    have : IsLocalRing (S ⧸ Ideal.span ({x} : Set S)) :=
      .of_surjective' _ Ideal.Quotient.mk_surjective
    have h' := ih _ (hasProjectiveDimensionLE_residueField_quotient hxm hx2 d
      (hasProjectiveDimensionLE_quotSMulTop hx d (maximalIdeal S) inferInstance inferInstance
        inferInstance (hx.submodule _ x) (hasProjectiveDimensionLE_maximalIdeal h)))
    rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective] at h'
    have hone := Submodule.spanFinrank_span_le_ncard_of_finite (R := S) (Set.finite_singleton x)
    rw [Set.ncard_singleton] at hone
    exact (Ideal.spanFinrank_le_add_spanFinrank_map_quotientMk hxle).trans (by lia)

/-- For a Noetherian local ring `(R, 𝔪, κ)`, the projective dimension of `κ` as an `R`-module is at
least `dim_κ 𝔪/𝔪²`, the dimension of the cotangent space of `R`. -/
@[stacks 00OA]
theorem _root_.IsLocalRing.finrank_cotangentSpace_le_projectiveDimension_residueField
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    (Module.finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞) ≤
      projectiveDimension (ModuleCat.of R (ResidueField R)) := by
  rw [projectiveDimension_ge_iff]
  rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  rcases hn : (maximalIdeal R).spanFinrank with _ | d
  · rw [hasProjectiveDimensionLT_zero_iff_isZero, ModuleCat.isZero_iff_subsingleton]
    exact not_subsingleton (ResidueField R)
  · intro h
    have := spanFinrank_maximalIdeal_le_of_hasProjectiveDimensionLE d R h
    lia

end DCAG.LocalRing.EmbeddingDimension

end
