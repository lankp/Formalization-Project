/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/Affine/StandardRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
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
public import Mathlib.Tactic.ENatToNat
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
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Zariski.StandardOpenCover

/-!
# Standard refinements of affine open covers

## Main results

* `AlgebraicGeometry.Scheme.exists_isStandardOpenCover_basicOpen_eq_of_iSup_eq_top`: for an affine
  open cover of a scheme, every affine open has a finite cover by standard opens each of which is a
  standard open of a member of the cover.

## References

* [Stacks Project, Tag 01IX](https://stacks.math.columbia.edu/tag/01IX)
-/

@[expose] public section

open TopologicalSpace

namespace AlgebraicGeometry.Scheme

universe u v

/-- Every affine open has a finite standard open cover each of whose members is also a standard
open in a member of a given affine open cover of the ambient scheme. -/
@[stacks 01IX]
theorem exists_isStandardOpenCover_basicOpen_eq_of_iSup_eq_top
    (X : Scheme.{u}) {ι : Type v} (U : ι → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hUcover : ⨆ i, U i = ⊤)
    (V : X.Opens) (hV : IsAffineOpen V) :
    ∃ (n : ℕ) (f : Fin n → Γ(X, V)) (i : Fin n → ι)
      (g : ∀ j, Γ(X, U (i j))),
      PrimeSpectrum.IsStandardOpenCoverOfSpectrum f ∧
        (⨆ j, X.basicOpen (f j)) = V ∧
        ∀ j, X.basicOpen (f j) = X.basicOpen (g j) := by
  classical
  have hlocal : ∀ x : V, ∃ (i : ι) (f : Γ(X, V)) (g : Γ(X, U i)),
      X.basicOpen f = X.basicOpen g ∧ x.1 ∈ X.basicOpen f := by
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hUcover.ge (Set.mem_univ x.1))
    obtain ⟨f, g, hfg, hx⟩ :=
      exists_basicOpen_le_affine_inter hV (hU i) x.1 ⟨x.2, hi⟩
    exact ⟨i, f, g, hfg, hfg ▸ hx⟩
  choose i₀ f₀ g₀ hfg₀ hx₀ using hlocal
  obtain ⟨t, ht⟩ := hV.isCompact.elim_finite_subcover
    (fun x : V ↦ (X.basicOpen (f₀ x) : Set X))
    (fun x ↦ (X.basicOpen (f₀ x)).2)
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx₀ ⟨x, hx⟩⟩
  let e := t.equivFin
  have hcover : ⨆ j, X.basicOpen (f₀ (e.symm j)) = V := by
    refine le_antisymm (iSup_le fun j ↦ X.basicOpen_le _) fun x hx ↦ ?_
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Opens.mem_iSup.mpr ⟨e ⟨y, hy⟩, by simpa using hxy⟩
  refine ⟨t.card, fun j ↦ f₀ (e.symm j), fun j ↦ i₀ (e.symm j), fun j ↦ g₀ (e.symm j), ?_, hcover,
    fun j ↦ hfg₀ (e.symm j)⟩
  change ⨆ j, PrimeSpectrum.basicOpen (f₀ (e.symm j)) = PrimeSpectrum.basicOpen (1 : Γ(X, V))
  rw [PrimeSpectrum.basicOpen_one, PrimeSpectrum.iSup_basicOpen_eq_top_iff]
  exact (hV.iSup_basicOpen_eq_self_iff (s := Set.range fun j ↦ f₀ (e.symm j))).mp
    (by simpa only [iSup_range'] using hcover)

end AlgebraicGeometry.Scheme
