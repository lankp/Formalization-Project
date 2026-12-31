/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/GeometricComponents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
import Preliminaries.CommutativeAlgebra.Etale.ResidueFieldExtension
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Étaleness of monogenic algebras

Let `R` be a ring and `f : R[X]` a monic polynomial. The algebra `R[x]/(f)` is étale over `R` at
every prime that does not contain the image of `f'`. A finite algebra of finite presentation that is
étale at every prime over a prime `p` of `R` is étale after inverting an element outside `p`.

## Main results

* `DCAG.GeometricComponents.etale_localizationAway_mk_derivative`: the localization of `R[x]/(f)` at
  the image of `f'` is étale over `R`.
* `DCAG.GeometricComponents.isEtaleAt_of_derivative_notMem`: étaleness of `R[x]/(f)` at a prime.
* `DCAG.GeometricComponents.exists_notMem_etale_localizationAway`: étaleness after inverting an
  element outside `p`.

## References

* [Stacks Project, Tag 00UD](https://stacks.math.columbia.edu/tag/00UD)
* [Stacks Project, Tag 0551](https://stacks.math.columbia.edu/tag/0551)
-/

@[expose] public section

open Polynomial

universe u v

namespace DCAG.GeometricComponents

/-- For a monic `f : R[X]`, the standard étale pair `(f, f')`. -/
private noncomputable def standardEtalePairDerivative {R : Type u} [CommRing R] {f : R[X]}
    (hf : f.Monic) : StandardEtalePair R :=
  ⟨f, hf, derivative f, ⟨1, 0, 1, by ring⟩⟩

/-- For a monic `f : R[X]`, the localization of `R[x]/(f)` at the image of the derivative `f'` is
étale over `R`. -/
@[ega "IV 18.4.2" "(i), special case, (ii)"]
public theorem etale_localizationAway_mk_derivative {R : Type u} [CommRing R] {f : R[X]}
    (hf : f.Monic) : Algebra.Etale R (Localization.Away (AdjoinRoot.mk f (derivative f))) :=
  Algebra.Etale.of_equiv (standardEtalePairDerivative hf).equivAwayAdjoinRoot

/-- For a monic `f : R[X]`, the algebra `R[x]/(f)` is étale over `R` at every prime that does not
contain the image of `f'`. -/
public theorem isEtaleAt_of_derivative_notMem {R : Type u} [CommRing R] {f : R[X]} (hf : f.Monic)
    (q : Ideal (AdjoinRoot f)) [q.IsPrime] (hq : AdjoinRoot.mk f (derivative f) ∉ q) :
    Algebra.IsEtaleAt R q :=
  have := etale_localizationAway_mk_derivative hf
  (Algebra.basicOpen_subset_etaleLocus_iff.mpr inferInstance)
    (show (⟨q, ‹_›⟩ : PrimeSpectrum (AdjoinRoot f)) ∈ PrimeSpectrum.basicOpen _ from hq)

/-- A finite `R`-algebra of finite presentation that is étale over `R` at every prime over a prime
`p` of `R` is étale over `R` after inverting an element outside `p` (compare the proof of Stacks
0551). -/
public theorem exists_notMem_etale_localizationAway {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [Module.Finite R A] [Algebra.FinitePresentation R A] (p : Ideal R) [p.IsPrime]
    (hetale : ∀ (q : Ideal A) [q.IsPrime], q.LiesOver p → Algebra.IsEtaleAt R q) :
    ∃ h ∉ p, Algebra.Etale R (Localization.Away (algebraMap R A h)) := by
  have : Algebra.IsIntegral R A := Algebra.IsIntegral.of_finite R _
  set Z : Set (PrimeSpectrum A) := (Algebra.etaleLocus R A)ᶜ
  have hWclosed : IsClosed (PrimeSpectrum.comap (algebraMap R A) '' Z) :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral _ (fun x => Algebra.IsIntegral.isIntegral x) _
      Algebra.isOpen_etaleLocus.isClosed_compl
  have hpW : (⟨p, ‹_›⟩ : PrimeSpectrum R) ∉ PrimeSpectrum.comap (algebraMap R A) '' Z := by
    rintro ⟨Q, hQZ, hQ⟩
    exact hQZ (hetale Q.asIdeal ⟨congrArg PrimeSpectrum.asIdeal hQ.symm⟩)
  obtain ⟨_, ⟨h, rfl⟩, hph, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpW
      hWclosed.isOpen_compl
  refine ⟨h, hph, ?_⟩
  rw [← Algebra.basicOpen_subset_etaleLocus_iff_etale]
  intro Q hQ
  by_contra hQn
  exact hsub (show PrimeSpectrum.comap (algebraMap R A) Q ∈ _ by
    simpa [PrimeSpectrum.mem_basicOpen] using hQ) ⟨Q, hQn, rfl⟩

end DCAG.GeometricComponents

end
