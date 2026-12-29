/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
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
import Preliminaries.Tags.EgaSgaAttribute
@[expose] public section

set_option linter.style.show false

/-!
# Flatness and localization

Let `R` be a ring, `S ⊆ R` a multiplicative subset and `M` an `R`-module. The localization
`S⁻¹R` is `R`-flat; an `S⁻¹R`-module is `R`-flat if and only if it is `S⁻¹R`-flat; `M` is flat
if and only if every `M_𝔭` is `R_𝔭`-flat, or every `M_𝔪` is `R_𝔪`-flat. For an `R`-algebra `A`
and an `A`-module `M`, if every `M_𝔮` (`𝔮 ⊆ A` prime, or maximal) is flat over `R_𝔭` with
`𝔭 = R ∩ 𝔮`, then `M` is `R`-flat.

## Main results

* `flat_iff_flat_localization`: for an `S⁻¹R`-module, flatness over `R` is equivalent to
  flatness over `S⁻¹R`.
* `flat_iff_forall_flat_atPrime`: `M` is `R`-flat iff `M_𝔭` is `R_𝔭`-flat for every prime `𝔭`.
* `flat_iff_flat_localizedModule_atMaximal`: `M` is `R`-flat iff `M_𝔪` is `R_𝔪`-flat for every
  maximal ideal `𝔪`.
-/

open Module

/-- For an `S⁻¹R`-module `M`, flatness over `R` is equivalent to flatness over `S⁻¹R`. -/
@[stacks 00HT "part2", sga "1 IV 1.2" "(i) 2nd assertion"]
theorem flat_iff_flat_localization
    {R : Type*} [CommRing R] (S : Submonoid R)
    (Rs : Type*) [CommRing Rs] [Algebra R Rs] [IsLocalization S Rs]
    (M : Type*) [AddCommGroup M] [Module R M] [Module Rs M] [IsScalarTower R Rs M] :
    Module.Flat R M ↔ Module.Flat Rs M :=
  (Module.flat_iff_of_isLocalization Rs S M).symm

/-- If `M_𝔭` is flat over `R_𝔭` for a prime `𝔭`, then `M_𝔭` is flat over `R`. -/
private theorem flat_localizedModule_atPrime_of_flat
    {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    (P : Ideal R) [P.IsPrime]
    (h : Module.Flat (Localization.AtPrime P) (LocalizedModule.AtPrime P M)) :
    Module.Flat R (LocalizedModule.AtPrime P M) :=
  (Module.flat_iff_of_isLocalization (S := Localization.AtPrime P)
    P.primeCompl (LocalizedModule.AtPrime P M)).mp h

/-- `M` is flat over `R` iff `M_𝔭` is flat over `R_𝔭` for every prime `𝔭` of `R`. -/
@[stacks 00HT "part3", sga "1 IV 1.2" "B = A, primes"]
theorem flat_iff_forall_flat_atPrime
    {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔
      ∀ (P : Ideal R) (_ : P.IsPrime),
        Module.Flat (Localization.AtPrime P) (LocalizedModule.AtPrime P M) := by
  refine ⟨fun _ P _ ↦ Module.Flat.localizedModule (S := P.primeCompl), fun h ↦ ?_⟩
  refine Module.flat_of_localized_maximal M fun P hP ↦ ?_
  have : P.IsPrime := hP.isPrime
  exact flat_localizedModule_atPrime_of_flat M P (h P this)

/-- `M` is flat over `R` iff `M_𝔪` is flat over `R_𝔪` for every maximal ideal `𝔪` of `R`. -/
@[stacks 00HT "part4", sga "1 IV 1.2" "B = A"]
theorem flat_iff_flat_localizedModule_atMaximal
    {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔
      ∀ (m : Ideal R) (_ : m.IsMaximal),
        haveI : m.IsPrime := Ideal.IsMaximal.isPrime ‹_›
        Module.Flat (Localization.AtPrime m) (LocalizedModule.AtPrime m M) := by
  refine ⟨fun _ m hm ↦ ?_, fun h ↦ Module.flat_of_localized_maximal M ?_⟩
  · have : m.IsPrime := hm.isPrime
    exact Module.Flat.localizedModule (S := m.primeCompl)
  · intro m hm
    have : m.IsPrime := hm.isPrime
    exact flat_localizedModule_atPrime_of_flat M m (h m hm)
