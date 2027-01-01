/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/RegularSequenceOverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionNonNoetherian

/-!
# Regular sequences from the closed fibre

Let `R → S` be a local homomorphism of local rings, essentially of finite presentation, and let `M`
be an `S`-module of finite presentation, flat over `R`.

## Main results

* `Module.Flat.isSMulRegular_and_flat_quotient_smul_of_isSMulRegular_maximalIdeal`: if `f ∈ S` is
  regular on `M/𝔪M`, then it is regular on `M` and `M/fM` is flat over `R`.
* `Module.Flat.isRegular_and_flat_quotient_ofList_smul_of_isRegular_maximalIdeal`: the same for a
  regular sequence.

## References

* [Stacks Project, Tag 046Z](https://stacks.math.columbia.edu/tag/046Z)
* [Stacks Project, Tag 0470](https://stacks.math.columbia.edu/tag/0470)
-/

@[expose] public section

open IsLocalRing
open scoped Pointwise

/-! ### Regular elements -/

/-- The range of multiplication by `f` on an `S`-module `M` is the submodule `fM`. This is
`Ideal.range_mul` with the ring `A` replaced by a module. -/
private lemma range_lsmul {S M : Type*} [CommSemiring S] [AddCommMonoid M] [Module S M] (f : S) :
    LinearMap.range (LinearMap.lsmul S M f) = Ideal.span {f} • (⊤ : Submodule S M) := by
  ext
  simp [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]

/-- Let `R → S` be a local homomorphism of local rings, essentially of finite presentation, and let
`M` be an `S`-module of finite presentation, flat over `R`. If `f ∈ S` is a nonzerodivisor on
`M/𝔪M`, then it is one on `M` and `M/fM` is flat over `R`. See also [EGA, IV 11.3.8]. -/
@[stacks 046Z]
theorem Module.Flat.isSMulRegular_and_flat_quotient_smul_of_isSMulRegular_maximalIdeal
    {R S M : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.FinitePresentation S M] [Module.Flat R M]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation) {f : S}
    (hf :
      IsSMulRegular (M ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S M))) f) :
    IsSMulRegular M f ∧ Module.Flat R (M ⧸ (Ideal.span {f} • (⊤ : Submodule S M))) := by
  have hres :
    (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S M)).restrictScalars R =
      maximalIdeal R • (⊤ : Submodule R M) := by
    rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  -- Hypothesis (3), read on elements: `f • m ∈ 𝔪M` forces `m ∈ 𝔪M`.
  have hcomap :
    Submodule.comap ((LinearMap.lsmul S M f).restrictScalars R)
        (maximalIdeal R • (⊤ : Submodule R M)) ≤
      maximalIdeal R • (⊤ : Submodule R M) := by
    intro m hm
    rw [← hres] at hm ⊢
    exact mem_of_isSMulRegular_quotient_of_smul_mem hf hm
  obtain ⟨h1, h2⟩ :=
    Module.Flat.injective_and_flat_quotient_range_of_injective_mapQ_maximalIdeal hS
      (LinearMap.lsmul S M f) ((DCAG.Flatness.FibreNonZeroDivisor.mapQ_injective_iff _).2 hcomap)
  exact ⟨h1, by rwa [← range_lsmul]⟩

/-! ### Regular sequences -/

/-- Reducing a module modulo two submodules commutes: `(M/p)/q(M/p)` and `(M/q)/p(M/q)` are both
`M/(p + q)`, so Noether's third isomorphism theorem read in the two orders identifies them. -/
private def quotientQuotientEquivComm {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (p q : Submodule S M) : ((M ⧸ p) ⧸ q.map p.mkQ) ≃ₗ[S] (M ⧸ q) ⧸ p.map q.mkQ :=
  Submodule.quotientQuotientEquivQuotientSup p q ≪≫ₗ Submodule.quotEquivOfEq _ _ (sup_comm p q) ≪≫ₗ
    (Submodule.quotientQuotientEquivQuotientSup q p).symm

/-- Reducing a module modulo an element `f` and modulo an ideal `I` commutes: both
`(M/fM)/I(M/fM)` and `(M/IM)/f(M/IM)` are `M/(fM + IM)`. -/
private def quotSMulTopQuotIdealSMulTopEquivComm {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] (I : Ideal S) (f : S) :
    (QuotSMulTop f M ⧸ (I • ⊤ : Submodule S (QuotSMulTop f M))) ≃ₗ[S]
      QuotSMulTop f (M ⧸ (I • (⊤ : Submodule S M))) :=
  Submodule.quotEquivOfEq _ _
      (by rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]) ≪≫ₗ
    quotientQuotientEquivComm (f • ⊤) (I • ⊤) ≪≫ₗ
    Submodule.quotEquivOfEq _ _
      (by rw [Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_mkQ])

/-- The quotient of a module of finite presentation by the submodule `fM` is again of finite
presentation. -/
private lemma finitePresentation_quotSMulTop {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] [Module.FinitePresentation S M] (f : S) :
    Module.FinitePresentation S (QuotSMulTop f M) :=
  Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective (f • (⊤ : Submodule S M)))
    (by
      rw [Submodule.ker_mkQ, ← Submodule.ideal_span_singleton_smul]
      exact Submodule.FG.smul (Submodule.fg_span_singleton f) Module.Finite.fg_top)

/-- A module carrying a regular sequence on one of its quotients is nonzero: the nonvanishing
clause of `RingTheory.Sequence.IsRegular` makes the quotient nonzero, and a quotient of a zero
module is zero. -/
private lemma nontrivial_of_isRegular_quotient {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] {p : Submodule S M} {fs : List S} (h : RingTheory.Sequence.IsRegular (M ⧸ p) fs) :
    Nontrivial M :=
  have := h.nontrivial
  (Submodule.mkQ_surjective p).nontrivial

/-- The flatness half of the inductive step of 0470: every partial quotient of `M` along `f :: l` is
flat over `R` if `M` is and every partial quotient of `M/fM` along `l` is, since
`M/(f, l₁, …, l_i)M` is `(M/fM)/(l₁, …, l_i)(M/fM)`. -/
private lemma flat_quotient_ofList_take_cons_smul_top {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.Flat R M] (f : S) (l : List S)
    (h :
      ∀ i,
        Module.Flat R
          (QuotSMulTop f M ⧸ (Ideal.ofList (l.take i) • (⊤ : Submodule S (QuotSMulTop f M))))) :
    ∀ i, Module.Flat R (M ⧸ (Ideal.ofList ((f :: l).take i) • (⊤ : Submodule S M)))
  | 0 => Module.Flat.quotient_of_eq_bot (by simp)
  | i + 1 =>
    have := h i
    .of_linearEquiv
      ((Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M f (l.take i)).restrictScalars R)

/-- Let `R → S` be a local homomorphism of local rings, essentially of finite presentation, and let
`M` be an `S`-module of finite presentation, flat over `R`. If `f₁, …, f_c ∈ S` is regular on
`M/𝔪M`, then it is regular on `M` and each `M/(f₁, …, f_i)M` is flat over `R`. See also
[EGA, 0 15.1.16], [EGA, 0 15.1.17], [EGA, IV 11.3.8]. -/
@[stacks 0470 "more general, for modules", stacks 0G0N "flat quotient"]
theorem Module.Flat.isRegular_and_flat_quotient_ofList_smul_of_isRegular_maximalIdeal
    {R S M : Type*} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [Algebra R S]
    [IsLocalHom (algebraMap R S)] [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.FinitePresentation S M] [Module.Flat R M]
    (hS : (algebraMap R S).EssentiallyOfFinitePresentation) (fs : List S)
    (hfs :
      RingTheory.Sequence.IsRegular
        (M ⧸ (Ideal.map (algebraMap R S) (maximalIdeal R) • (⊤ : Submodule S M))) fs) :
    RingTheory.Sequence.IsRegular M fs ∧
      ∀ i, Module.Flat R (M ⧸ (Ideal.ofList (fs.take i) • (⊤ : Submodule S M))) := by
  induction fs generalizing M with
  | nil =>
    -- The nonvanishing clause of `IsRegular` on the fibre makes the fibre, hence `M`, nonzero.
    have : Nontrivial M := nontrivial_of_isRegular_quotient hfs
    exact ⟨.nil S M, fun _ ↦ Module.Flat.quotient_of_eq_bot (by simp)⟩
  | cons f l ih =>
    rw [RingTheory.Sequence.isRegular_cons_iff] at hfs
    obtain ⟨hreg, hflat⟩ :=
      Module.Flat.isSMulRegular_and_flat_quotient_smul_of_isSMulRegular_maximalIdeal hS hfs.1
    have : Module.FinitePresentation S (QuotSMulTop f M) := finitePresentation_quotSMulTop f
    have : Module.Flat R (QuotSMulTop f M) :=
      .of_linearEquiv
        ((Submodule.quotEquivOfEq _ _
              (Submodule.ideal_span_singleton_smul f ⊤).symm).restrictScalars
          R)
    obtain ⟨hregl, hflatl⟩ :=
      ih (M := QuotSMulTop f M)
        (((quotSMulTopQuotIdealSMulTopEquivComm _ f).isRegular_congr l).mpr hfs.2)
    exact ⟨.cons hreg hregl, flat_quotient_ofList_take_cons_smul_top f l hflatl⟩
