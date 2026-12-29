/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCompleteIntersection/FiniteTypeCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Defs
public import Preliminaries.CommutativeAlgebra.Flat.SyzygyFreeLocus
public import Preliminaries.MoreOnAlgebra.Localization
public import Mathlib.Algebra.Ring.Shrink
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Away.Basic
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotEquivMapPow
public import Preliminaries.MoreOnAlgebra.Descent
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientCompletionMap
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularQuotient
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.GeneratorIndependence
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Quasiregular
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.CommutativeAlgebra.Sequence.BaseChange
public import Preliminaries.MoreOnAlgebra.Ideal
public import Preliminaries.CommutativeAlgebra.AdicCompletion.SmulTopPow
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Cotangent
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.PrincipalLocalization
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.AdicCompletion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingModuleProperties.MonoidalStructure
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.AdicCompletion.OfTensorProductBijective
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Quotient
public import Preliminaries.CommutativeAlgebra.Sequence.Regular.Basic

/-!
# Local complete intersection maps of finite type

Let `A` be a Noetherian ring and let `A → B` be of finite type.  Then `A → B` is a local complete
intersection exactly when, for every prime `𝔮` of `B` lying over `𝔭`, the induced homomorphism
`(A_𝔭)^ → (B_𝔮)^` between the completions of the local rings is a complete intersection
homomorphism.

Both directions go through a presentation `R = A[x₁, …, x_n] ↠ B` with kernel `I`.  Localizing at
a prime `𝔮` of `B` and its contraction `𝔔` to `R` produces a good factorization
`A_𝔭 → R_𝔔 → B_𝔮`, since `A → R` is flat with regular fibres and localization preserves this, so
the criterion for a good factorization applies at every prime.  Koszul-regularity of `I` is a
local condition on `Spec R`, and over a Noetherian local ring it agrees with generation by a
regular sequence; passing between the local statement and a statement on a basic open
neighbourhood is what turns the pointwise criterion into the presentation-level one.

## Implementation notes

The local homomorphism at a prime `𝔮` is the canonical map `Localization.localRingHom` from the
localization at the contraction of `𝔮` to the localization at `𝔮`, and its completion map is
`adicCompletionMap` at the maximal ideals.

## References

* [Stacks Project, Tag 09QE](https://stacks.math.columbia.edu/tag/09QE)
-/

@[expose] public section

namespace LocalCompleteIntersection

universe u

private theorem exists_away_mul_mem_of_atPrime_map_le
    {R : Type u} [CommRing R]
    (I K : Ideal R) (hI : I.FG) (p : Ideal R) [p.IsPrime]
    (hIK : I.map (algebraMap R (Localization.AtPrime p)) ≤
      K.map (algebraMap R (Localization.AtPrime p))) :
    ∃ g : R, g ∉ p ∧ ∀ x ∈ I, g * x ∈ K := by
  classical
  obtain ⟨n, a, ha⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hrep (i : Fin n) : ∃ s : R, s ∈ p.primeCompl ∧ s * a i ∈ K := by
    have hai : a i ∈ I := by rw [← ha]; exact Submodule.subset_span ⟨i, rfl⟩
    exact (IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl
      (Localization.AtPrime p) K (a i)).mp (hIK (Ideal.mem_map_of_mem _ hai))
  choose s hs hsa using hrep
  let gs : p.primeCompl := ∏ i : Fin n, (⟨s i, hs i⟩ : p.primeCompl)
  have hmul (i : Fin n) : (gs : R) * a i ∈ K := by
    let u : p.primeCompl := ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
      (⟨s j, hs j⟩ : p.primeCompl)
    have hg : (gs : R) = s i * (u : R) :=
      congrArg Subtype.val (Finset.mul_prod_erase Finset.univ
        (fun j : Fin n => (⟨s j, hs j⟩ : p.primeCompl)) (Finset.mem_univ i)).symm
    rw [hg]
    convert K.mul_mem_left (u : R) (hsa i) using 1
    ring
  refine ⟨gs, gs.property, fun x hx => ?_⟩
  rw [← ha] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hmul i
  | zero => simp
  | add x y _ _ hx hy => simpa [mul_add] using K.add_mem hx hy
  | smul r x _ hx =>
      convert K.mul_mem_left r hx using 1
      ring

private theorem exists_away_eq_of_atPrime_eq
    {R : Type u} [CommRing R]
    (I K : Ideal R) (hI : I.FG) (hK : K.FG) (p : Ideal R) [p.IsPrime]
    (heq : I.map (algebraMap R (Localization.AtPrime p)) =
      K.map (algebraMap R (Localization.AtPrime p))) :
    ∃ g : R, g ∉ p ∧ (∀ x ∈ I, g * x ∈ K) ∧ (∀ x ∈ K, g * x ∈ I) := by
  obtain ⟨g₁, hg₁, h₁⟩ := exists_away_mul_mem_of_atPrime_map_le I K hI p (le_of_eq heq)
  obtain ⟨g₂, hg₂, h₂⟩ := exists_away_mul_mem_of_atPrime_map_le K I hK p (le_of_eq heq.symm)
  refine ⟨g₁ * g₂, fun hgp => (Ideal.IsPrime.mem_or_mem (I := p) ‹p.IsPrime› hgp).elim hg₁ hg₂,
    fun x hx => ?_, fun x hx => ?_⟩
  · convert K.mul_mem_left g₂ (h₁ x hx) using 1
    ring
  · convert I.mul_mem_left g₁ (h₂ x hx) using 1
    ring

private theorem regular_sequence_localize_away_of_atPrime_mul
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (p : Ideal R) [p.IsPrime] (xs : List R)
    (hp : RingTheory.Sequence.IsRegular (LocalizedModule p.primeCompl R)
      (xs.map (algebraMap R (Localization.AtPrime p))))
    (a : R) (ha : a ∉ p) :
    ∃ g : R, g ∉ p ∧ a ∣ g ∧
      RingTheory.Sequence.IsRegular (LocalizedModule (Submonoid.powers g) R)
        (xs.map (algebraMap R (Localization.Away g))) := by
  obtain ⟨g₀, hg₀, hker₀, _⟩ := L_choose_g p xs hp
  let g := a * g₀
  have hg : g ∈ p.primeCompl := mul_mem ha hg₀
  have hker : ∀ i (hi : i < xs.length),
      Subsingleton (LocalizedModule (Submonoid.powers g)
        (LinearMap.ker (LinearMap.lsmul R
          (R ⧸ (Ideal.ofList (xs.take i) • ⊤ : Submodule R R)) xs[i]))) := by
    intro i hi
    have hsub := hker₀ i hi
    rw [LocalizedModule.subsingleton_iff] at hsub ⊢
    intro m
    obtain ⟨r, ⟨k, rfl⟩, hr⟩ := hsub m
    refine ⟨g ^ k, ⟨k, rfl⟩, ?_⟩
    change g ^ k • m = 0
    rw [show g = g₀ * a by simp [g, mul_comm], mul_pow, mul_smul,
      smul_comm (g₀ ^ k) (a ^ k) m, hr, smul_zero]
  have htop :
      (⊤ : Submodule (Localization.Away g) (LocalizedModule (Submonoid.powers g) R)) ≠
        Ideal.ofList (xs.map (algebraMap R (Localization.Away g))) • ⊤ := by
    rw [ne_comm, ne_eq, ← Submodule.Quotient.subsingleton_iff]
    intro hsubg
    have hQg : Subsingleton
        (LocalizedModule (Submonoid.powers g)
          (R ⧸ (Ideal.ofList xs • ⊤ : Submodule R R))) := by
      obtain ⟨e⟩ := nonempty_localizedModule_quotient_ofList_equiv
        (M := R) xs (Submonoid.powers g)
      exact (Equiv.subsingleton_congr e.toEquiv).mpr hsubg
    have hQp : Subsingleton
        (LocalizedModule p.primeCompl
          (R ⧸ (Ideal.ofList xs • ⊤ : Submodule R R))) := by
      rw [LocalizedModule.subsingleton_iff] at hQg ⊢
      intro m
      obtain ⟨r, hrmem, hr⟩ := hQg m
      exact ⟨r, (Submonoid.powers_le.mpr hg) hrmem, hr⟩
    obtain ⟨e⟩ := nonempty_localizedModule_quotient_ofList_equiv
      (M := R) xs p.primeCompl
    have hp' := hp.top_ne_smul
    rw [ne_comm, ne_eq, ← Submodule.Quotient.subsingleton_iff] at hp'
    exact hp' ((Equiv.subsingleton_congr e.toEquiv).mp hQp)
  refine ⟨g, hg, ⟨g₀, rfl⟩, ?_, htop⟩
  rw [RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (Localization.Away g)]
  exact L_weaklyRegular_of_kernels_away g xs hker

private theorem exists_regular_generators_of_koszulRegularIdeal
    {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (hI : Ideal.IsKoszulRegular I) (p : Ideal R) [p.IsPrime] (hp : I ≤ p) :
    ∃ fs : List (Localization.AtPrime p),
      RingTheory.Sequence.IsRegular (Localization.AtPrime p) fs ∧
        Ideal.ofList fs = I.map (algebraMap R (Localization.AtPrime p)) := by
  obtain ⟨g, hgp, r, v, hv, hspan⟩ := hI ⟨p, inferInstance⟩ hp
  let A := Localization.Away g
  let B := Localization.AtPrime p
  have hle : Submonoid.powers g ≤ p.primeCompl := Submonoid.powers_le.mpr hgp
  let : Algebra A B := IsLocalization.localizationAlgebraOfSubmonoidLe A B
    (Submonoid.powers g) p.primeCompl hle
  let : IsScalarTower R A B :=
    IsLocalization.localization_isScalarTower_of_submonoid_le A B
      (Submonoid.powers g) p.primeCompl hle
  let : IsLocalization (p.primeCompl.map (algebraMap R A)) B :=
    IsLocalization.isLocalization_of_submonoid_le A B (Submonoid.powers g) p.primeCompl hle
  have : Module.Flat A B := IsLocalization.flat B (p.primeCompl.map (algebraMap R A))
  let w : Fin r → B := fun i => algebraMap A B (v i)
  have hspan' : Ideal.span (Set.range w) = I.map (algebraMap R B) := by
    calc
      Ideal.span (Set.range w) = (Ideal.span (Set.range v)).map (algebraMap A B) := by
        simp [w, Ideal.map_span, ← Set.range_comp, Function.comp_def]
      _ = (I.map (algebraMap R A)).map (algebraMap A B) := by rw [hspan.symm]
      _ = I.map (algebraMap R B) := by
        rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R A B]
  have hmem (i : Fin r) : w i ∈ IsLocalRing.maximalIdeal B := by
    have hImax := Ideal.map_mono hp (f := algebraMap R B)
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal p B] at hImax
    exact hImax (hspan' ▸ Ideal.subset_span ⟨i, rfl⟩)
  have hwH1 : Koszul.IsH1Regular w := by
    have hon : Koszul.IsH1RegularOn w (TensorProduct A B A) :=
      KoszulC.isH1Regular_baseChange v A
        ((Koszul.isH1RegularOn_self_iff v).2 hv.isH1Regular)
    have hon' : Koszul.IsH1RegularOn w B :=
      Koszul.isH1RegularOn_of_linearEquiv w (TensorProduct.AlgebraTensorModule.rid A B B) hon
    exact (Koszul.isH1RegularOn_self_iff w).1 hon'
  have hreg : RingTheory.Sequence.IsRegular B (List.ofFn w) :=
    ((Koszul.regular_koszulRegular_h1Regular_quasiRegular_tfae
      (M := B) w hmem).2.out 3 1).mp hwH1
  refine ⟨List.ofFn w, hreg, ?_⟩
  have hlist : Ideal.ofList (List.ofFn w) = Ideal.span (Set.range w) := by
    unfold Ideal.ofList
    congr 1
    ext x
    simp [List.mem_ofFn]
  exact hlist.trans hspan'

end LocalCompleteIntersection

end
