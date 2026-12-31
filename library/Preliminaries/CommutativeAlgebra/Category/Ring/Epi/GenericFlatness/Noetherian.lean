/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/Ring/Epi/GenericFlatness/Noetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Data.Finsupp.PWO
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.MvPolynomial.Groebner
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.PicardGroup
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Generic freeness over a Noetherian domain

## Main results

* `Module.exists_ne_zero_free_localizedModule_away`: a finite module over an algebra of finite type
  over a Noetherian domain `R` is free over `R_f` after inverting some nonzero `f ∈ R`.
* `Algebra.IsFinitePresentationFreeAway.of_dvd`: the condition that `S_f` and `M_f` are of finite
  presentation and free passes to the multiples of `f`.

## References

* [StacksProject 051Q](https://stacks.math.columbia.edu/tag/051Q)
* [StacksProject 051R](https://stacks.math.columbia.edu/tag/051R)
* [StacksProject 051S](https://stacks.math.columbia.edu/tag/051S)
* [StacksProject 051T](https://stacks.math.columbia.edu/tag/051T)
* [StacksProject 051W](https://stacks.math.columbia.edu/tag/051W)
* [StacksProject 051X](https://stacks.math.columbia.edu/tag/051X)
* [StacksProject 051Y](https://stacks.math.columbia.edu/tag/051Y)

## Tags

generic freeness, generic flatness, finite presentation, free module, localization, dense open
-/

@[expose] public section

universe u v w

/-- If `0 → N₁ → N₂ → N₃ → 0` is a short exact sequence of `A`-modules with `N₁` and `N₃` free, then
`N₂` is free: `N₃` is free, hence projective, so the sequence splits and `N₂ ≃ N₁ × N₃`. This is
`ModuleCat.free_shortExact` for three modules in three different universes. -/
private theorem free_of_shortExact {A N₁ N₂ N₃ : Type*} [Ring A] [AddCommGroup N₁] [Module A N₁]
    [AddCommGroup N₂] [Module A N₂] [AddCommGroup N₃] [Module A N₃] {i : N₁ →ₗ[A] N₂}
    {q : N₂ →ₗ[A] N₃} (hi : Function.Injective i) (hq : Function.Surjective q)
    (hiq : Function.Exact i q) [Module.Free A N₁] [Module.Free A N₃] : Module.Free A N₂ := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective q (LinearMap.range_eq_top.mpr hq)
  exact Module.Free.of_equiv (lequivProdOfRightSplitExact hi (LinearMap.exact_iff.mp hiq).symm hs)

/-- Base change along a flat algebra preserves injectivity. This is
`Module.Flat.lTensor_preserves_injective_linearMap` for `LinearMap.baseChange`. -/
private theorem baseChange_injective {S : Type*} [CommSemiring S] (T : Type*) [Semiring T]
    [Algebra S T] [Module.Flat S T] {M N : Type*} [AddCommMonoid M] [Module S M] [AddCommMonoid N]
    [Module S N] {f : M →ₗ[S] N} (hf : Function.Injective f) :
    Function.Injective (f.baseChange T) := by
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap f hf

/-- Base change along a flat algebra preserves exactness. This is `Module.Flat.lTensor_exact` for
`LinearMap.baseChange`. -/
private theorem baseChange_exact {S : Type*} [CommRing S] (T : Type*) [Ring T] [Algebra S T]
    [Module.Flat S T] {M N P : Type*} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P] {f : M →ₗ[S] N} {g : N →ₗ[S] P} (h : Function.Exact f g) :
    Function.Exact (f.baseChange T) (g.baseChange T) := by
  rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_exact T h

/-! ### Generic freeness over a Noetherian domain -/

section
open MvPolynomial MonomialOrder TensorProduct

/-- Dickson's lemma, over an arbitrary well-quasi-ordered partial order: every set `U` has a finite
subset `D` of minimal elements such that every element of `U` dominates one of them. For exponents
this is the classical statement, the instance being `Finsupp.wellQuasiOrderedLE`. -/
private theorem exists_finset_forall_exists_le {α : Type*} [PartialOrder α]
    [WellQuasiOrderedLE α] (U : Set α) :
    ∃ D : Finset α, ↑D ⊆ U ∧ ∀ ν ∈ U, ∃ μ ∈ D, μ ≤ ν := by
  classical
  have hanti : IsAntichain (· ≤ ·) {a | Minimal (· ∈ U) a} :=
    fun a ha b hb hne hab ↦ hne (le_antisymm hab (hb.2 ha.1 hab))
  refine ⟨(WellQuasiOrderedLE.finite_of_isAntichain hanti).toFinset,
    fun a ha ↦ ?_, fun ν hν ↦ ?_⟩
  · simpa using ((Set.Finite.mem_toFinset _).mp ha).1
  · obtain ⟨μ, hμν, hμ⟩ := (Set.isPWO_of_wellQuasiOrderedLE U).exists_le_minimal hν
    exact ⟨μ, by simpa using hμ, hμν⟩

/-- A polynomial lies in the `B`-span of the monomials `y ^ ν` with `ν ∈ s` if and only if its
support is contained in `s`; the module analogue of `MvPolynomial.mem_ideal_span_monomial_image`. -/
private theorem mem_span_monomial_image_iff {σ B : Type*} [CommRing B] {s : Set (σ →₀ ℕ)}
    {p : MvPolynomial σ B} :
    p ∈ Submodule.span B ((fun ν ↦ monomial ν (1 : B)) '' s) ↔ ↑p.support ⊆ s := by
  rw [← coe_basisMonomials]
  exact (basisMonomials σ B).mem_span_image

/-- The leading exponent of a polynomial is unchanged by an injective change of coefficients. -/
private theorem degree_map_of_injective {σ : Type*} (m : MonomialOrder σ) {R B : Type*}
    [CommRing R] [CommRing B] {φ : R →+* B} (hφ : Function.Injective φ) (q : MvPolynomial σ R) :
    m.degree (MvPolynomial.map φ q) = m.degree q := by
  unfold MonomialOrder.degree
  rw [MvPolynomial.support_map_of_injective _ hφ]

/-- The leading coefficient of a polynomial is transported by an injective change of
coefficients. -/
private theorem leadingCoeff_map_of_injective {σ : Type*} (m : MonomialOrder σ) {R B : Type*}
    [CommRing R] [CommRing B] {φ : R →+* B} (hφ : Function.Injective φ) (q : MvPolynomial σ R) :
    m.leadingCoeff (MvPolynomial.map φ q) = φ (m.leadingCoeff q) := by
  rw [MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff, degree_map_of_injective m hφ,
    MvPolynomial.coeff_map]

/-- Let `D` be a set of exponents such that the leading exponent of every nonzero element of an
ideal `J` of `B[y]` is divisible by a member of `D`, and every member of `D` is the leading exponent
of an element of `J` with unit leading coefficient. Then `B[y] ⧸ J` is free over `B`. -/
private theorem free_quotient_of_degrees {σ B : Type*} [CommRing B] [LinearOrder σ]
    [WellFoundedGT σ] (J : Ideal (MvPolynomial σ B)) (D : Set (σ →₀ ℕ))
    (hD : ∀ μ ∈ D, ∃ p ∈ J, degLex.degree p = μ ∧ IsUnit (degLex.leadingCoeff p))
    (hD' : ∀ p ∈ J, p ≠ 0 → ∃ μ ∈ D, μ ≤ degLex.degree p) :
    Module.Free B (MvPolynomial σ B ⧸ J) := by
  classical
  set Std : Set (σ →₀ ℕ) := {ν | ∀ μ ∈ D, ¬μ ≤ ν}
  set π : MvPolynomial σ B →ₗ[B] MvPolynomial σ B ⧸ J := (Ideal.Quotient.mkₐ B J).toLinearMap
  have hspan : Submodule.span B (Set.range fun ν : Std ↦ π (monomial (ν : σ →₀ ℕ) 1))
      = (Submodule.span B ((fun ν ↦ monomial ν (1 : B)) '' Std)).map π := by
    rw [Submodule.map_span, ← Set.image_comp, Set.image_eq_range]; rfl
  refine Module.Free.of_basis (Module.Basis.mk
    (v := fun ν : Std ↦ π (monomial (ν : σ →₀ ℕ) 1)) ?_ ?_)
  · refine ((basisMonomials σ B).linearIndependent.comp _ Subtype.val_injective).map ?_
    rw [Submodule.disjoint_def]
    intro p hp hpJ
    rw [show ⇑(basisMonomials σ B) ∘ (fun ν : Std ↦ (ν : σ →₀ ℕ)) =
      fun ν : Std ↦ monomial (ν : σ →₀ ℕ) (1 : B) by rw [coe_basisMonomials]; rfl,
      ← Set.image_eq_range (fun ν ↦ monomial ν (1 : B)), mem_span_monomial_image_iff] at hp
    by_contra hp0
    obtain ⟨μ, hμD, hμle⟩ := hD' p (Ideal.Quotient.eq_zero_iff_mem.mp hpJ) hp0
    exact hp (degLex.degree_mem_support hp0) μ hμD hμle
  · intro X _
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective X
    obtain ⟨g, r, hqr, -, hrsupp⟩ := degLex.div_set
      (B := {p : MvPolynomial σ B | p ∈ J ∧ IsUnit (degLex.leadingCoeff p)}) (fun b hb ↦ hb.2) q
    have hgJ : Finsupp.linearCombination (MvPolynomial σ B)
        (fun b : {p : MvPolynomial σ B | p ∈ J ∧ IsUnit (degLex.leadingCoeff p)} =>
          (b : MvPolynomial σ B)) g ∈ J :=
      Submodule.sum_mem _ fun b _ ↦ Ideal.mul_mem_left _ _ b.2.1
    rw [hqr, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hgJ, zero_add, hspan]
    refine Submodule.mem_map_of_mem (mem_span_monomial_image_iff.mpr fun ν hν μ hμD ↦ ?_)
    obtain ⟨p, hpJ, hpdeg, hpunit⟩ := hD μ hμD
    exact hpdeg ▸ hrsupp ν hν p ⟨hpJ, hpunit⟩

section Localization

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Let `B` be a localization of a ring `R` with `R → B` injective and let `I` be an ideal of
`R[y_1, …, y_d]`. Every nonzero element of `I B[y_1, …, y_d]` has the leading exponent of a nonzero
element of `I`. -/
private theorem exists_mem_degree_eq_of_mem_map {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (N : Submonoid R) [IsLocalization N B]
    (hinj : Function.Injective (algebraMap R B)) {d : ℕ} (I : Ideal (MvPolynomial (Fin d) R))
    {q : MvPolynomial (Fin d) B} (hq : q ∈ Ideal.map (MvPolynomial.map (algebraMap R B)) I)
    (hq0 : q ≠ 0) :
    ∃ y ∈ I, y ≠ 0 ∧ degLex.degree y = degLex.degree q := by
  obtain ⟨⟨⟨y, hyI⟩, s⟩, hs⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (M := N.map (MvPolynomial.C (σ := Fin d)))
      (S := MvPolynomial (Fin d) B)).mp hq
  obtain ⟨c, hcN, hcs⟩ := s.2
  have hcunit : IsUnit (algebraMap R B c) := IsLocalization.map_units B (⟨c, hcN⟩ : N)
  have halg : ∀ z : MvPolynomial (Fin d) R,
      algebraMap (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) B) z =
        MvPolynomial.map (algebraMap R B) z := fun _ ↦ rfl
  have hs' : q * MvPolynomial.C (algebraMap R B c) = MvPolynomial.map (algebraMap R B) y := by
    rw [halg, halg, show (s : MvPolynomial (Fin d) R) = MvPolynomial.C c from hcs.symm,
      MvPolynomial.map_C] at hs
    exact hs
  refine ⟨y, hyI, fun hy ↦ hq0 ?_, ?_⟩
  · rw [hy, map_zero] at hs'
    simpa using ((hcunit.map (MvPolynomial.C (σ := Fin d))).mul_left_eq_zero).mp hs'
  · rw [← degree_map_of_injective degLex hinj y, ← hs', degLex.degree_mul_of_isRegular_right hq0
      (by rw [degLex.leadingCoeff_C]; exact hcunit.isRegular), degLex.degree_C, add_zero]

/-- Let `R` be a domain and let `I` be an ideal of `R[y_1, …, y_d]`. For some nonzero `f ∈ R` the
quotient `B[y_1, …, y_d] ⧸ I B[y_1, …, y_d]` is free over every localization `B` of `R` in which `f`
is invertible. -/
private theorem exists_ne_zero_free_quotient_map {R : Type u} [CommRing R] [IsDomain R] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin d) R)) :
    ∃ f : R, f ≠ 0 ∧ ∀ (N : Submonoid R) (B : Type v) [CommRing B] [Algebra R B]
      [IsLocalization N B], IsUnit (algebraMap R B f) →
      Module.Free B (MvPolynomial (Fin d) B ⧸
        Ideal.map (MvPolynomial.map (algebraMap R B)) I) := by
  classical
  obtain ⟨D, hDU, hDle⟩ := exists_finset_forall_exists_le
    {ν : Fin d →₀ ℕ | ∃ p ∈ I, p ≠ 0 ∧ degLex.degree p = ν}
  choose! p hpI hp0 hpdeg using fun μ (hμ : μ ∈ D) ↦ hDU hμ
  refine ⟨∏ μ ∈ D, degLex.leadingCoeff (p μ), Finset.prod_ne_zero_iff.mpr fun μ hμ ↦
    degLex.leadingCoeff_ne_zero_iff.mpr (hp0 μ hμ), fun N B _ _ _ hfunit ↦ ?_⟩
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact Module.Free.of_subsingleton' B _
  have hNnzd : N ≤ nonZeroDivisors R := fun n hn ↦
    mem_nonZeroDivisors_of_ne_zero fun h ↦
      absurd (IsLocalization.subsingleton (S := B) (h ▸ hn)) (not_subsingleton B)
  have hinj : Function.Injective (algebraMap R B) := IsLocalization.injective B hNnzd
  refine free_quotient_of_degrees _ (↑D : Set (Fin d →₀ ℕ)) (fun μ hμ ↦ ?_) (fun q hq hq0 ↦ ?_)
  · refine ⟨MvPolynomial.map (algebraMap R B) (p μ), Ideal.mem_map_of_mem _ (hpI μ hμ), by
      rw [degree_map_of_injective _ hinj, hpdeg μ hμ], ?_⟩
    rw [leadingCoeff_map_of_injective _ hinj]
    exact isUnit_of_dvd_unit
      (map_dvd _ (Finset.dvd_prod_of_mem (fun μ ↦ degLex.leadingCoeff (p μ)) hμ)) hfunit
  · obtain ⟨y, hyI, hy0, hdegq⟩ := exists_mem_degree_eq_of_mem_map N hinj I hq hq0
    obtain ⟨μ, hμD, hμle⟩ := hDle _ ⟨y, hyI, hy0, rfl⟩
    exact ⟨μ, by simpa using hμD, hdegq ▸ hμle⟩

end Localization

/-- If `B` is a flat `R`-algebra and `0 → M₁ → M₂ → M₃ → 0` is a short exact sequence of `R`-modules
whose base changes `B ⊗[R] M₁` and `B ⊗[R] M₃` are free over `B`, then `B ⊗[R] M₂` is free over `B`:
flatness keeps the base-changed sequence short exact. -/
private theorem free_baseChange_of_exact {R : Type u} [CommRing R] (B : Type v) [CommRing B]
    [Algebra R B] [Module.Flat R B] {M₁ M₂ M₃ : Type w} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (ι : M₁ →ₗ[R] M₂) (π : M₂ →ₗ[R] M₃) (hι : Function.Injective ι)
    (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (h₁ : Module.Free B (B ⊗[R] M₁)) (h₃ : Module.Free B (B ⊗[R] M₃)) :
    Module.Free B (B ⊗[R] M₂) :=
  have := h₁
  have := h₃
  free_of_shortExact (baseChange_injective B hι) (LinearMap.baseChange_surjective B hπ)
    (baseChange_exact B hex)

/-- Freeness over `B` passes from `B[y] ⧸ I B[y]` to `B ⊗_R (R[y] ⧸ I)`, the two being isomorphic
as `B`-algebras. -/
private theorem free_tensor_quotient_of_free_quotient {R : Type u} [CommRing R] {σ : Type*}
    (B : Type v) [CommRing B] [Algebra R B] (I : Ideal (MvPolynomial σ R))
    (h : Module.Free B (MvPolynomial σ B ⧸
      Ideal.map (MvPolynomial.map (algebraMap R B)) I)) :
    Module.Free B (B ⊗[R] (MvPolynomial σ R ⧸ I)) := by
  have hcomp : (MvPolynomial.map (algebraMap R B) : MvPolynomial σ R →+* MvPolynomial σ B) =
      (MvPolynomial.algebraTensorAlgEquiv R B).toAlgHom.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := R) (A := B)
          (B := MvPolynomial σ R)).toRingHom :=
    RingHom.ext fun x ↦ by
      rw [RingHom.comp_apply]
      exact ((MvPolynomial.algebraTensorAlgEquiv R B).eq_symm_apply.mp
        (MvPolynomial.algebraTensorAlgEquiv_symm_map R B x).symm).symm
  refine Module.Free.of_equiv' h
    (((Algebra.TensorProduct.tensorQuotientEquiv (R := R) B (MvPolynomial σ R) B I).trans
      (Ideal.quotientEquivAlg _ _ (MvPolynomial.algebraTensorAlgEquiv R B) ?_)).symm.toLinearEquiv)
  change Ideal.map (MvPolynomial.map (algebraMap R B)) I =
    Ideal.map (MvPolynomial.algebraTensorAlgEquiv R B).toAlgHom.toRingHom
      (Ideal.map (Algebra.TensorProduct.includeRight (R := R) (A := B)
        (B := MvPolynomial σ R)).toRingHom I)
  rw [Ideal.map_map, ← hcomp]

/-- Generators of `M` other than one lying in `Q` still generate `M ⧸ Q`. -/
private theorem span_image_mkQ_diff_singleton_eq_top {A M : Type*} [Ring A] [AddCommGroup M]
    [Module A M] (Q : Submodule A M) {t : Set M} {x : M} (hx : x ∈ Q)
    (ht : Submodule.span A t = ⊤) : Submodule.span A (Q.mkQ '' (t \ {x})) = ⊤ := by
  have h0 : Q.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr hx
  rw [← Submodule.span_insert_zero, ← h0, ← Set.image_insert_eq]
  refine top_le_iff.mp (le_trans ?_ (Submodule.span_mono
    (Set.image_mono (Set.subset_insert_sdiff_singleton x t))))
  rw [← Submodule.map_span, ht, Submodule.map_top, Submodule.range_mkQ]

/-- A cyclic submodule `A ∙ x` of a module over `A = R[y_1, …, y_d]` is `A ⧸ I` for the annihilator
`I` of `x`, so by the key case there is a nonzero `f ∈ R` making `B ⊗_R (A ∙ x)` free over every
localization `B` of `R` in which `f` becomes invertible. -/
private theorem exists_ne_zero_free_tensor_span_singleton {R : Type u} [CommRing R] [IsDomain R]
    {d : ℕ} {M : Type w} [AddCommGroup M] [Module R M] [Module (MvPolynomial (Fin d) R) M]
    [IsScalarTower R (MvPolynomial (Fin d) R) M] (x : M) :
    ∃ f : R, f ≠ 0 ∧ ∀ (N : Submonoid R) (B : Type v) [CommRing B] [Algebra R B]
      [IsLocalization N B], IsUnit (algebraMap R B f) →
      Module.Free B (B ⊗[R] Submodule.span (MvPolynomial (Fin d) R) ({x} : Set M)) := by
  obtain ⟨f, hf, hfree⟩ := exists_ne_zero_free_quotient_map (R := R) (d := d)
    (LinearMap.ker (LinearMap.toSpanSingleton (MvPolynomial (Fin d) R) M x))
  set A := MvPolynomial (Fin d) R
  have e : (A ⧸ LinearMap.ker (LinearMap.toSpanSingleton A M x)) ≃ₗ[A]
      Submodule.span A ({x} : Set M) :=
    (LinearMap.quotKerEquivRange (LinearMap.toSpanSingleton A M x)).trans
      (LinearEquiv.ofEq _ _ (LinearMap.span_singleton_eq_range A M x).symm)
  exact ⟨f, hf, fun N B _ _ _ hu ↦ Module.Free.of_equiv'
    (free_tensor_quotient_of_free_quotient B _ (hfree N B hu))
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) (e.restrictScalars R))⟩

/-- Let `R` be a domain and let `M` be a finite module over `R[y_1, …, y_d]`. For some nonzero
`f ∈ R` the module `B ⊗_R M` is free over every localization `B` of `R` in which `f` is invertible.
See also [EGA, IV 6.11.9], [SGA, 1 IV 6.7]. -/
private theorem exists_ne_zero_free_tensor {R : Type u} [CommRing R] [IsDomain R] (d : ℕ) :
    ∀ (n : ℕ) (M : Type w) [AddCommGroup M] [Module R M]
      [Module (MvPolynomial (Fin d) R) M] [IsScalarTower R (MvPolynomial (Fin d) R) M]
      (s : Finset M), s.card ≤ n →
      Submodule.span (MvPolynomial (Fin d) R) (s : Set M) = ⊤ →
      ∃ f : R, f ≠ 0 ∧ ∀ (N : Submonoid R) (B : Type v) [CommRing B] [Algebra R B]
        [IsLocalization N B], IsUnit (algebraMap R B f) → Module.Free B (B ⊗[R] M) := by
  classical
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ s hcard hspan
    obtain rfl := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    rw [Finset.coe_empty, Submodule.span_empty] at hspan
    have : Subsingleton M := subsingleton_of_forall_eq 0 fun y ↦ by
      simpa using (hspan.ge Submodule.mem_top : y ∈ (⊥ : Submodule (MvPolynomial (Fin d) R) M))
    exact ⟨1, one_ne_zero, fun N B _ _ _ _ ↦ Module.Free.of_subsingleton B _⟩
  | succ n ih =>
    intro M _ _ _ _ s hcard hspan
    rcases Finset.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
    · exact ih M ∅ (by simp) hspan
    set C : Submodule (MvPolynomial (Fin d) R) M := Submodule.span _ ({x} : Set M)
    obtain ⟨f₁, hf₁, hfree₁⟩ := exists_ne_zero_free_tensor_span_singleton (R := R) (d := d) x
    obtain ⟨f₂, hf₂, hfree₂⟩ := ih (M ⧸ C) ((s.erase x).image C.mkQ)
      (le_trans Finset.card_image_le (by rw [Finset.card_erase_of_mem hx]; lia))
      (by rw [Finset.coe_image, Finset.coe_erase]
          exact span_image_mkQ_diff_singleton_eq_top C
            (Submodule.mem_span_singleton_self x) hspan)
    refine ⟨f₁ * f₂, mul_ne_zero hf₁ hf₂, fun N B _ _ _ hu ↦ ?_⟩
    rw [map_mul] at hu
    have : Module.Flat R B := IsLocalization.flat B N
    exact free_baseChange_of_exact B (C.subtype.restrictScalars R) (C.mkQ.restrictScalars R)
      C.injective_subtype C.mkQ_surjective (LinearMap.exact_subtype_mkQ C)
      (hfree₁ N B (isUnit_of_mul_isUnit_left hu)) (hfree₂ N B (isUnit_of_mul_isUnit_right hu))

/-- Let `R` be a domain, let `S` be an `R`-algebra of finite type and let `M` be a finite
`S`-module. For some nonzero `f ∈ R` the module `B ⊗_R M` is free over every localization `B` of `R`
in which `f` is invertible. -/
private theorem exists_ne_zero_free_tensor_of_finiteType {R : Type u} [CommRing R] [IsDomain R]
    (S : Type*) [CommRing S] [Algebra R S] [Algebra.FiniteType R S] (M : Type w) [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M] [Module.Finite S M] :
    ∃ f : R, f ≠ 0 ∧ ∀ (N : Submonoid R) (B : Type v) [CommRing B] [Algebra R B]
      [IsLocalization N B], IsUnit (algebraMap R B f) → Module.Free B (B ⊗[R] M) := by
  obtain ⟨d, ψ, hψ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R S)
  let _ : Algebra (MvPolynomial (Fin d) R) S := ψ.toRingHom.toAlgebra
  have _ : IsScalarTower R (MvPolynomial (Fin d) R) S :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  let _ : Module (MvPolynomial (Fin d) R) M :=
    Module.compHom M (algebraMap (MvPolynomial (Fin d) R) S)
  have hsmul : ∀ (b : MvPolynomial (Fin d) R) (y : M),
      b • y = algebraMap (MvPolynomial (Fin d) R) S b • y := fun _ _ ↦ rfl
  have _ : IsScalarTower (MvPolynomial (Fin d) R) S M :=
    ⟨fun a s m ↦ by rw [hsmul, Algebra.smul_def, mul_smul]⟩
  have _ : IsScalarTower R (MvPolynomial (Fin d) R) M :=
    ⟨fun r a m ↦ by
      rw [hsmul, hsmul, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply R (MvPolynomial (Fin d) R) S, mul_smul, algebraMap_smul]⟩
  have _ : Module.Finite (MvPolynomial (Fin d) R) S :=
    Module.Finite.of_surjective (Algebra.linearMap (MvPolynomial (Fin d) R) S) fun y ↦ by
      obtain ⟨z, hz⟩ := hψ y
      exact ⟨z, by rw [Algebra.linearMap_apply, RingHom.algebraMap_toAlgebra]; exact hz⟩
  have _ : Module.Finite (MvPolynomial (Fin d) R) M := Module.Finite.trans S M
  obtain ⟨s, hs⟩ := Module.finite_def.mp ‹Module.Finite (MvPolynomial (Fin d) R) M›
  exact exists_ne_zero_free_tensor (R := R) d s.card M s le_rfl hs

end

namespace Module

/-- Let `R` be a Noetherian domain, let `S` be an `R`-algebra of finite type and let `M` be a finite
`S`-module. For some nonzero `f ∈ R` the localization `M_f` is a free `R_f`-module. See also
[EGA, IV 8.9.4]. -/
@[nolint unusedArguments, stacks 051R, ega "IV 6.9.2", sga "1 IV 6.7"]
theorem exists_ne_zero_free_localizedModule_away
    {R S M : Type*} [CommRing R] [IsNoetherianRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Finite S M] :
    ∃ f : R, f ≠ 0 ∧ ∀ (Rf : Type*) [CommRing Rf] [Algebra R Rf] [IsLocalization.Away f Rf]
      (Mf : Type*) [AddCommGroup Mf] [Module R Mf] [Module Rf Mf] [IsScalarTower R Rf Mf]
      (g : M →ₗ[R] Mf) [IsLocalizedModule (Submonoid.powers f) g],
      Module.Free Rf Mf := by
  obtain ⟨f, hf, hfree⟩ := exists_ne_zero_free_tensor_of_finiteType (R := R) S M
  refine ⟨f, hf, fun Rf _ _ _ Mf _ _ _ _ g _ ↦ Module.Free.of_equiv' (hfree (.powers f) Rf ?_)
    (IsLocalizedModule.isBaseChange (Submonoid.powers f) Rf g).equiv⟩
  exact IsLocalization.map_units Rf (⟨f, Submonoid.mem_powers f⟩ : Submonoid.powers f)

end Module
