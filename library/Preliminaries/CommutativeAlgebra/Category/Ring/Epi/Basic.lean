/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/Ring/Epi/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.Algebra.Category.Ring.Instances
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.LocalProperties.Submodule
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.StacksAttribute

/-!
# Epimorphisms of rings

An epimorphism of commutative rings is an epimorphism of the category `CommRingCat`.

## Main results

* `Algebra.IsEpi.surjective_algebraMap_of_field`: an epimorphism of rings `k → S` from a field is
  surjective.

## References

* [Stacks Project, Tag 04VV](https://stacks.math.columbia.edu/tag/04VV)
-/

@[expose] public section

universe u v

open TensorProduct

namespace Algebra.IsEpi

/-- An epimorphism of rings `k → S` out of a field `k` is surjective; equivalently, `S = k` or
`S = 0`.

Over a field the line `k · 1 ⊆ S` is split off by a linear functional `φ : S →ₗ[k] k` with
`φ 1 = 1`; applying `φ` to the left factor of the identity `1 ⊗ s = s ⊗ 1` in `S ⊗[k] S` turns
it into `s = algebraMap k S (φ s)`. -/
@[stacks 04VV "The source's `S = k` or `S = 0` is stated as surjectivity of `algebraMap k S`,
which over a field is equivalent to it; the target need not be commutative."]
theorem surjective_algebraMap_of_field {k S : Type*} [Field k] [Ring S] [Algebra k S]
    [Algebra.IsEpi k S] : Function.Surjective (algebraMap k S) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact fun s ↦ ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap k S).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k S).injective)
  have hφ1 : φ (1 : S) = 1 := by simpa using LinearMap.congr_fun hφ 1
  refine fun s ↦ ⟨φ s, ?_⟩
  simpa [hφ1, Algebra.algebraMap_eq_smul_one] using
    congrArg (fun x ↦ TensorProduct.lid k S (φ.rTensor S x))
      ((Algebra.isEpi_iff_forall_one_tmul_eq k S).mp ‹Algebra.IsEpi k S› s).symm

end Algebra.IsEpi

end

section

add_to_stacks 04VP "The case `C = CommRingCat` of the general categorical fact."
  CategoryTheory.epi_comp
add_to_sga "3 IV 1.4" CategoryTheory.epi_comp

end

@[expose] public section

open CategoryTheory TensorProduct

end

@[expose] public section

open CategoryTheory

universe u

end

add_to_stacks 04VT "a ring map is surjective iff it is a finite epimorphism"
  RingHom.surjective_iff_epi_and_finite

@[expose] public section

end
