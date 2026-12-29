/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Spectral/ProfiniteCharacterization.lean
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
public import Mathlib.Order.CompletePartialOrder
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
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Sheaves.Init

/-!
# Characterization of profinite spectral spaces

For a spectral space `X`, Stacks 0905 lists eight equivalent conditions: `X` is profinite
(quasi-compact, Hausdorff and totally disconnected), `X` is Hausdorff, `X` is totally
disconnected, every quasi-compact open of `X` is closed, there are no nontrivial specializations,
every point of `X` is closed, every point of `X` is the generic point of an irreducible component,
and the constructible topology of `X` equals its given topology. This file proves the
implications among the first seven conditions that need neither the constructible topology nor
Stacks 0903; the remaining implications and the full statement, `spectralSpace_profinite_tfae`,
are in `StacksFrontier.Topology.Spectral.ProfiniteCharacterizationTFAE`.

A Hausdorff spectral space is profinite: `T₂` makes every quasi-compact open closed, hence
clopen, and the quasi-compact opens form a topological basis, so `T₀` forces total separation.

## Main results

* `totallySeparatedSpace_of_qcOpen_isClosed`: a spectral space whose quasi-compact opens are
  closed is totally separated.
-/

@[expose] public section

open Topology

variable {X : Type*} [TopologicalSpace X]

/-- A spectral space in which every quasi-compact open is closed (equivalently,
clopen, since it is already open) is totally separated.

The proof uses the fact that the quasi-compact opens form a topological basis on
a (pre)spectral space; combined with `T₀` (automatic from `SpectralSpace`) and
the hypothesis that quasi-compact opens are closed, the space has a clopen
basis, and `T₀` then forces total separation. -/
theorem totallySeparatedSpace_of_qcOpen_isClosed [SpectralSpace X]
    (h : ∀ U : Set X, IsOpen U → IsCompact U → IsClosed U) :
    TotallySeparatedSpace X := by
  refine ⟨?_⟩
  intro x _ y _ hxy
  -- Quasi-compact opens form a topological basis on a prespectral space.
  have hBasis : TopologicalSpace.IsTopologicalBasis {U : Set X | IsOpen U ∧ IsCompact U} :=
    PrespectralSpace.isTopologicalBasis
  -- Use T₀ to separate `x` and `y` by a basis element.
  have hnIns : ¬ Inseparable x y := fun h => hxy (T0Space.t0 h)
  rw [hBasis.inseparable_iff] at hnIns
  push Not at hnIns
  obtain ⟨U, ⟨hUopen, hUcomp⟩, hxy'⟩ := hnIns
  have hU : IsClopen U := ⟨h U hUopen hUcomp, hUopen⟩
  rcases hxy' with ⟨hxU, hyU⟩ | ⟨hxU, hyU⟩
  · exact ⟨U, Uᶜ, hU.isOpen, hU.compl.isOpen, hxU, hyU, fun z _ => em (z ∈ U),
      disjoint_compl_right⟩
  · exact ⟨Uᶜ, U, hU.compl.isOpen, hU.isOpen, hxU, hyU, fun z _ => (em (z ∈ U)).symm,
      disjoint_compl_left⟩

/-- A spectral space in which every quasi-compact open is closed is totally
disconnected. -/
theorem totallyDisconnectedSpace_of_qcOpen_isClosed [SpectralSpace X]
    (h : ∀ U : Set X, IsOpen U → IsCompact U → IsClosed U) :
    TotallyDisconnectedSpace X :=
  have : TotallySeparatedSpace X := totallySeparatedSpace_of_qcOpen_isClosed h
  TotallySeparatedSpace.totallyDisconnectedSpace X

/-- A spectral space in which every quasi-compact open is closed is Hausdorff,
since it is totally separated. -/
theorem t2Space_of_qcOpen_isClosed [SpectralSpace X]
    (h : ∀ U : Set X, IsOpen U → IsCompact U → IsClosed U) :
    T2Space X :=
  have : TotallySeparatedSpace X := totallySeparatedSpace_of_qcOpen_isClosed h
  inferInstance

/-- A Hausdorff spectral space is totally disconnected.

Since a spectral space is quasi-compact, `T2` implies that every quasi-compact open is closed
(`IsCompact.isClosed`), hence clopen. The quasi-compact opens form a topological basis on a
spectral space, so the space has a clopen basis, which together with `T₀` yields total separation
and hence total disconnectedness. -/
theorem totallyDisconnectedSpace_of_t2 [SpectralSpace X] [T2Space X] :
    TotallyDisconnectedSpace X :=
  totallyDisconnectedSpace_of_qcOpen_isClosed (fun _ _ hKc => hKc.isClosed)
