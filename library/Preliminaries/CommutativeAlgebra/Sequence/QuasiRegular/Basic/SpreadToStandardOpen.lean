/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Sequence/QuasiRegular/Basic/SpreadToStandardOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.ENatToNat
import Std.Tactic.BVDecide.Normalize.Prop
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Defs.Defs
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan

/-!
# Quasi-regular sequences near a prime

## Main results

* `RingTheory.Sequence.exists_notMem_isQuasiRegular_away_of_isQuasiRegular_atPrime`: for a finite
  module `M` over a Noetherian ring, a sequence quasi-regular on `M_𝔭` is quasi-regular on `M_g` for
  some `g ∉ 𝔭`.

## References

* [Stacks Project, Tag 061Q](https://stacks.math.columbia.edu/tag/061Q)
-/

@[expose] public section

open scoped Finset

namespace DCAG.QuasiregularSequence.BasicOpenSpread

open RingTheory.Sequence

section GenericLocalization

variable {R : Type*} [CommRing R] (T : Submonoid R)

/-- If every component of a finitely supported family is killed by an element of `T`, then one
element of `T` kills the whole family. -/
private theorem exists_mem_smul_eq_zero_dfinsupp {ι : Type*} {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (x : Π₀ i, N i)
    (h : ∀ i, ∃ t ∈ T, t • x i = 0) : ∃ t ∈ T, t • x = 0 := by
  classical
  choose t ht hx using h
  refine ⟨∏ i ∈ x.support, t i, Submonoid.prod_mem _ fun i _ ↦ ht i, DFinsupp.ext fun i ↦ ?_⟩
  rw [DFinsupp.smul_apply, DFinsupp.zero_apply]
  by_cases hi : i ∈ x.support
  · rw [← Finset.prod_erase_mul _ _ hi, mul_smul, hx i, smul_zero]
  · rw [DFinsupp.notMem_support_iff.1 hi, smul_zero]

end GenericLocalization

section Comparison

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] (T : Submonoid R)
  {c : ℕ} (f : Fin c → R) (R' : Type*) [CommRing R'] [Algebra R R'] [IsLocalization T R']
  (M' : Type*) [AddCommGroup M'] [Module R M'] [Module R' M'] [IsScalarTower R R' M']
  (l : M →ₗ[R] M') [IsLocalizedModule T l]

/-- Let `K ⊆ N` be a submodule and `g : N → N'` a localization at `T`. Then `g m ∈ T⁻¹K` if and only
if `t m ∈ K` for some `t ∈ T`. -/
private theorem mem_localized'_iff {N : Type*} [AddCommGroup N] [Module R N] (S : Type*)
    [CommRing S] [Algebra R S] {N' : Type*} [AddCommGroup N'] [Module R N'] [Module S N']
    [IsScalarTower R S N'] [IsLocalization T S] (g : N →ₗ[R] N') [IsLocalizedModule T g]
    (K : Submodule R N) (m : N) : g m ∈ K.localized' S T g ↔ ∃ t : T, (t : R) • m ∈ K := by
  rw [Submodule.mem_localized']
  constructor
  · rintro ⟨k, hk, s, hs⟩
    have h1 : g k = g ((s : R) • m) := by
      rw [map_smul, ← hs]
      exact (IsLocalizedModule.mk'_cancel' g k s).symm
    obtain ⟨cc, hcc⟩ := IsLocalizedModule.exists_of_eq (S := T) (f := g) h1
    simp only [Submonoid.smul_def] at hcc
    refine ⟨cc * s, ?_⟩
    rw [Submonoid.coe_mul, mul_smul, ← hcc]
    exact K.smul_mem _ hk
  · rintro ⟨t, ht⟩
    refine ⟨(t : R) • m, ht, t, ?_⟩
    rw [← Submonoid.smul_def]
    exact IsLocalizedModule.mk'_cancel g m t

/-- The localization of `JⁿM` is `(J')ⁿM'`. -/
private theorem localized'_JpowM (n : ℕ) :
    (JpowM M f n).localized' R' T l = JpowM M' (fun i ↦ algebraMap R R' (f i)) n := by
  rw [JpowM_eq_span, Submodule.localized'_span, JpowM_eq_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro y ⟨x, ⟨e, m, he, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨e, l m, he, ?_⟩
    rw [map_smul, ← fpow_algebraMap, algebraMap_smul]
  · rw [Submodule.span_le]
    rintro y ⟨e, y', he, rfl⟩
    obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective T l y'
    obtain ⟨u, hu⟩ := IsLocalization.map_units R' s
    have hs : (u : R') • IsLocalizedModule.mk' l m s = l m := by
      rw [hu, algebraMap_smul, ← Submonoid.smul_def]
      exact IsLocalizedModule.mk'_cancel' l m s
    have key :
      fpow (fun i ↦ algebraMap R R' (f i)) e • l m ∈
        Submodule.span R'
          (l '' {x : M | ∃ (e : Fin c →₀ ℕ) (m : M), qrMdeg e = n ∧ x = fpow f e • m}) := by
      refine Submodule.subset_span ⟨fpow f e • m, ⟨e, m, he, rfl⟩, ?_⟩
      rw [map_smul, ← fpow_algebraMap, algebraMap_smul]
    rw [← hs, smul_comm] at key
    have h3 := Submodule.smul_mem _ ((u⁻¹ : R'ˣ) : R') key
    rwa [smul_smul, Units.inv_mul, one_smul] at h3

/-- The elementwise form of `DCAG.QuasiregularSequence.BasicOpenSpread.localized'_JpowM`. -/
private theorem mem_JpowM_map_iff (n : ℕ) (m : M) :
    l m ∈ JpowM M' (fun i ↦ algebraMap R R' (f i)) n ↔ ∃ t : T, (t : R) • m ∈ JpowM M f n := by
  rw [← localized'_JpowM T f R' M' l n, mem_localized'_iff T R' l]

/-- The `n = 1` case of `DCAG.QuasiregularSequence.BasicOpenSpread.localized'_JpowM`, in the
shape in which `M/JM` occurs. -/
private theorem localized'_Jid_smul_top :
    (Jid f • (⊤ : Submodule R M)).localized' R' T l =
      Jid (fun i ↦ algebraMap R R' (f i)) • (⊤ : Submodule R' M') := by
  have h1 : (Jid f • (⊤ : Submodule R M)) = JpowM M f 1 := by rw [JpowM, pow_one]
  have h2 :
    (Jid (fun i ↦ algebraMap R R' (f i)) • (⊤ : Submodule R' M')) =
      JpowM M' (fun i ↦ algebraMap R R' (f i)) 1 := by
    rw [JpowM, pow_one]
  rw [h1, h2, localized'_JpowM]

private theorem isLocalizedModule_barMap : IsLocalizedModule T (barMap R' f l) := by
  have heq : barMap R' f l =
      ((Submodule.quotEquivOfEq _ _ (localized'_Jid_smul_top T f R' M' l)).restrictScalars R :
            _ ≃ₗ[R] _).toLinearMap ∘ₗ
        (Jid f • (⊤ : Submodule R M)).toLocalizedQuotient' R' T l := by
    refine LinearMap.ext fun x ↦ ?_
    induction x using Submodule.Quotient.induction_on with
    | H m => rfl
  rw [heq]
  exact IsLocalizedModule.of_linearEquiv T _ _

private theorem isLocalizedModule_srcMap : IsLocalizedModule T (srcMap R' f l) := by
  have := isLocalizedModule_barMap T f R' M' l
  have := IsLocalizedModule.of_linearEquiv_right T (Finsupp.mapRange.linearMap (barMap R' f l))
    ((srcFinsuppEquiv M f).restrictScalars R)
  exact IsLocalizedModule.of_linearEquiv T _ _

/-- An element of `J^nM/J^{n+1}M` that maps to zero in the localization is killed by some
`t ∈ T`. -/
private theorem exists_smul_eq_zero_of_tgtMapComp (n : ℕ) (y : Tcomp M f n)
    (h : tgtMapComp R' f l n y = 0) : ∃ t : T, (t : R) • y = 0 := by
  induction y using Submodule.Quotient.induction_on with
  | H x =>
    rw [tgtMapComp_mk] at h
    have h1 : l (x : M) ∈ JpowM M' (fun i ↦ algebraMap R R' (f i)) (n + 1) := by
      simpa only [Tsub, Submodule.mem_comap, Submodule.coe_subtype] using
        (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨t, ht⟩ := (mem_JpowM_map_iff T f R' M' l (n + 1) (x : M)).1 h1
    refine ⟨t, ?_⟩
    rw [← Submodule.Quotient.mk_smul]
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    simpa only [Tsub, Submodule.mem_comap, Submodule.coe_subtype, SetLike.val_smul] using ht

/-- An element of `⨁ₙ JⁿM/J^{n+1}M` killed by the comparison map is killed by an element of `T`:
finitely many components, one denominator each. -/
private theorem exists_smul_eq_zero_of_tgtMap (x : Target M f) (h : tgtMap R' f l x = 0) :
    ∃ t ∈ T, t • x = 0 := by
  classical
  refine exists_mem_smul_eq_zero_dfinsupp T x fun n ↦ ?_
  obtain ⟨t, ht⟩ := exists_smul_eq_zero_of_tgtMapComp T f R' M' l n (x n) (by
    have hn : (tgtMap R' f l x) n = tgtMapComp R' f l n (x n) :=
      DFinsupp.mapRange_apply (fun n ↦ (tgtMapComp R' f l n : Tcomp M f n → _))
        (fun n ↦ map_zero (tgtMapComp R' f l n)) x n
    rw [← hn, h]
    rfl)
  exact ⟨t, t.2, ht⟩

end Comparison

/-- Let `R'` and `M'` be the localizations of `R` and `M` at a submonoid `T`. Then the image of `f`
in `R'` is `M'`-quasi-regular if and only if every element of the kernel of the canonical map of `f`
on `M` is killed by some element of `T`. -/
private theorem bijective_quasiRegularCanonicalMap_localization_iff {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] (T : Submonoid R) {c : ℕ} (f : Fin c → R)
    (R' : Type*) [CommRing R'] [Algebra R R'] [IsLocalization T R'] (M' : Type*) [AddCommGroup M']
    [Module R M'] [Module R' M'] [IsScalarTower R R' M'] (l : M →ₗ[R] M') [IsLocalizedModule T l] :
    Function.Bijective (quasiRegularCanonicalMap (M := M') fun i ↦ algebraMap R R' (f i)) ↔
      ∀ k ∈ LinearMap.ker (quasiRegularCanonicalMap (M := M) f), ∃ t ∈ T, t • k = 0 := by
  have := isLocalizedModule_srcMap T f R' M' l
  have hsq := quasiRegularCanonicalMap_srcMap R' f l
  constructor
  · intro hbij k hk
    have h0 : srcMap R' f l k = 0 := by
      refine hbij.1 ?_
      rw [hsq, LinearMap.mem_ker.1 hk, map_zero, map_zero]
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff T (srcMap R' f l)).1 h0
    exact ⟨t, t.2, ht⟩
  · intro hK
    refine ⟨IsLocalizedModule.injective_of_map_zero (S := T) (srcMap R' f l) (g :=
      (quasiRegularCanonicalMap (M := M') (fun i ↦ algebraMap R R' (f i))).restrictScalars R)
        fun k hk ↦ ?_, quasiRegularCanonicalMap_surjective _⟩
    rw [LinearMap.coe_restrictScalars, hsq] at hk
    obtain ⟨t', ht'mem, ht'⟩ := exists_smul_eq_zero_of_tgtMap T f R' M' l _ hk
    obtain ⟨t'', ht''mem, ht''eq⟩ :=
      hK (t' • k) (by rwa [LinearMap.mem_ker, LinearMap.map_smul_of_tower])
    exact
      (IsLocalizedModule.eq_zero_iff T (srcMap R' f l)).2
        ⟨⟨t'' * t', mul_mem ht''mem ht'mem⟩,
          show (t'' * t') • k = 0 by rwa [mul_smul]⟩

/-- Let `N` be a module over `R` and over a ring `A` with commuting actions, and `K` a finitely
generated `A`-submodule. If every element of `K` is annihilated by some element of the submonoid `T`
of `R`, then a single element of `T` annihilates `K`. -/
private theorem exists_mem_forall_smul_eq_zero_of_fg {R A N : Type*} [CommRing R] [Semiring A]
    [AddCommGroup N] [Module R N] [Module A N] [SMulCommClass R A N] {K : Submodule A N}
    (hK : K.FG) (T : Submonoid R) (h : ∀ k ∈ K, ∃ t ∈ T, t • k = 0) :
    ∃ t ∈ T, ∀ k ∈ K, t • k = 0 := by
  classical
  obtain ⟨s, rfl⟩ := hK
  choose! t ht hts using h
  have hs {k} (hk : k ∈ s) := Submodule.subset_span (R := A) (Finset.mem_coe.2 hk)
  refine ⟨∏ k ∈ s, t k, prod_mem fun k hk ↦ ht k (hs hk), fun k hk ↦ ?_⟩
  induction hk using Submodule.span_induction with
  | mem x hx => rw [← Finset.prod_erase_mul s t hx, mul_smul, hts x (hs hx), smul_zero]
  | zero => exact smul_zero _
  | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_comm, hx, smul_zero]

/-- If every element of the kernel of the canonical map is annihilated by some element of the
submonoid `T`, then a single element of `T` annihilates the whole kernel. -/
private theorem exists_mem_forall_smul_ker_eq_zero {R : Type*} [CommRing R] [IsNoetherianRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] {c : ℕ} (f : Fin c → R)
    (T : Submonoid R)
    (h : ∀ k ∈ LinearMap.ker (quasiRegularCanonicalMap (M := M) f), ∃ t ∈ T, t • k = 0) :
    ∃ t ∈ T, ∀ k ∈ LinearMap.ker (quasiRegularCanonicalMap (M := M) f), t • k = 0 := by
  have : Module.Finite (qrRbar f) (qrMbar M f) := Module.Finite.of_restrictScalars_finite R _ _
  have : Module.Finite (MvPolynomial (Fin c) (qrRbar f)) (Source M f) :=
    Module.Finite.base_change _ _ _
  let Φ : Source M f →ₗ[MvPolynomial (Fin c) (qrRbar f)] Target M f :=
    { toFun := quasiRegularCanonicalMap f
      map_add' := (quasiRegularCanonicalMap f).map_add
      map_smul' := canonicalMap_MvPolynomial_linear f }
  exact exists_mem_forall_smul_eq_zero_of_fg (K := LinearMap.ker Φ) (IsNoetherian.noetherian _) T h

/-- **Stacks 061Q.** Let `R` be a Noetherian ring, `M` a finite `R`-module, `𝔭 ⊂ R` a prime and
`rs = x₁, …, x_c` a sequence of elements of `R` whose image in `R_𝔭` is `M_𝔭`-quasi-regular. Then
there is a `g ∈ R`, `g ∉ 𝔭`, such that the image of `rs` in `R_g` is `M_g`-quasi-regular. -/
@[stacks 061Q]
theorem
    _root_.RingTheory.Sequence.exists_notMem_isQuasiRegular_away_of_isQuasiRegular_atPrime
      {R : Type*} [CommRing R]
    [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (p : Ideal R) [p.IsPrime] (rs : List R) (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ]
    [IsLocalization.AtPrime Rₚ p] (Mₚ : Type*) [AddCommGroup Mₚ] [Module R Mₚ] [Module Rₚ Mₚ]
    [IsScalarTower R Rₚ Mₚ] (fₚ : M →ₗ[R] Mₚ) [IsLocalizedModule p.primeCompl fₚ]
    (hp : IsQuasiRegular Mₚ (rs.map (algebraMap R Rₚ))) :
    ∃ g ∉ p,
      ∀ (Rg : Type*) [CommRing Rg] [Algebra R Rg] [IsLocalization.Away g Rg] (Mg : Type*)
        [AddCommGroup Mg] [Module R Mg] [Module Rg Mg] [IsScalarTower R Rg Mg] (fg : M →ₗ[R] Mg)
        [IsLocalizedModule (Submonoid.powers g) fg],
        IsQuasiRegular Mg (rs.map (algebraMap R Rg)) := by
  obtain ⟨g, hg, hgk⟩ :=
    exists_mem_forall_smul_ker_eq_zero (M := M) (fun i : Fin rs.length ↦ rs[i]) p.primeCompl
      ((bijective_quasiRegularCanonicalMap_localization_iff p.primeCompl _ Rₚ Mₚ fₚ).1
        ((isQuasiRegular_map_iff rs Rₚ Mₚ).1 hp))
  refine ⟨g, hg, ?_⟩
  intro Rg _ _ _ Mg _ _ _ _ fg _
  refine
    (isQuasiRegular_map_iff rs Rg Mg).2
      ((bijective_quasiRegularCanonicalMap_localization_iff (Submonoid.powers g) _ Rg Mg fg).2
        fun k hk ↦ ⟨g, Submonoid.mem_powers g, hgk k hk⟩)

end DCAG.QuasiregularSequence.BasicOpenSpread
