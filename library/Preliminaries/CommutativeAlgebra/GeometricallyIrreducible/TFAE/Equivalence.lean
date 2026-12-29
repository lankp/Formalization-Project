/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyIrreducible/TFAE/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Fields.MvRatFunc.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.Algebra.Module.StablyFree.Basic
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
public import Mathlib.FieldTheory.SeparablyGenerated
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.EgaSgaAttribute

/-! # Geometric irreducibility: the field main lemma and the equivalence

This file completes the field main lemma (the irreducibility kernel of Stacks 04KQ over an
algebraically closed base), proves the arrow `(4) ⇒ (1)` via a common overfield and descent of
irreducibility along injective flat base change, and states the equivalence of the four
conditions (`geometrically_irreducible_tfae`, Stacks Tag 037K). It is part of
`StacksFrontier.RingTheory.GeometricallyIrreducible.TFAE`.
-/

@[expose] public section

open TensorProduct

universe u

/-- **Residue-field reduction kernel bound (Lemma 1).** If `g : A →ₐ[L] E` has
`RingHom.ker g ≤ nilradical A`, then the `F`-base change `Algebra.TensorProduct.map g (id_F)` has
`RingHom.ker ≤ nilradical (A ⊗[L] F)`. (Equivalently its `PrimeSpectrum.comap` has dense range.)

Proof: `F` is free, hence flat, over the field `L`, so `· ⊗[L] F` is exact and
`ker (g ⊗ id_F) = (ker g) ⊗[L] F` (the image of `ker g ⊗ F` under `includeLeft`); since every
generator `x ⊗ f` with `x ∈ ker g ≤ nilradical A` is nilpotent in `A ⊗[L] F`, the kernel lands in
the nilradical. Mathlib bricks: `Module.Flat.lTensor_preserves_injective_linearMap` / exactness of
`lTensor`, `Algebra.TensorProduct.map`, `nilradical`/`IsNilpotent` of pure tensors with a
nilpotent left factor, `TensorProduct.induction_on`. ROUTINE/MODERATE. -/
theorem geomIrred_kernel_residue_denseRange
    (L : Type u) [Field L]
    (A : Type u) [CommRing A] [Algebra L A]
    (E : Type u) [CommRing E] [Algebra L E]
    (g : A →ₐ[L] E) (hgker : RingHom.ker g.toRingHom ≤ nilradical A)
    (F : Type u) [Field F] [Algebra L F] :
    RingHom.ker (Algebra.TensorProduct.map g (AlgHom.id L F)).toRingHom
      ≤ nilradical (A ⊗[L] F) := by
  -- ψ and rTensor agree as functions
  have heq : ∀ z : A ⊗[L] F, (Algebra.TensorProduct.map g (AlgHom.id L F)) z
      = (LinearMap.rTensor F g.toLinearMap) z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a f => simp [Algebra.TensorProduct.map_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  -- exact sequence ker g → A → E, tensored with flat F
  have hexA : Function.Exact (LinearMap.ker g.toLinearMap).subtype g.toLinearMap :=
    LinearMap.exact_subtype_ker_map g.toLinearMap
  have hexF : Function.Exact (LinearMap.rTensor F (LinearMap.ker g.toLinearMap).subtype)
      (LinearMap.rTensor F g.toLinearMap) :=
    Module.Flat.rTensor_exact F hexA
  -- the range of rTensor F (ker g).subtype lands in nilradical
  have hrange : ∀ y : (LinearMap.ker g.toLinearMap) ⊗[L] F,
      (LinearMap.rTensor F (LinearMap.ker g.toLinearMap).subtype) y ∈ nilradical (A ⊗[L] F) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul w f =>
        rw [LinearMap.rTensor_tmul]
        -- (w : A) is in ker g ≤ nilradical, so nilpotent
        have hw : IsNilpotent ((w : A)) := by
          apply hgker
          rw [RingHom.mem_ker]
          exact w.property
        obtain ⟨n, hn⟩ := hw
        refine ⟨n, ?_⟩
        simp only [Submodule.coe_subtype]
        rw [Algebra.TensorProduct.tmul_pow, hn]
        simp
    | add a b ha hb =>
        rw [map_add]
        exact Ideal.add_mem _ ha hb
  intro z hz
  rw [RingHom.mem_ker] at hz
  have hz' : (LinearMap.rTensor F g.toLinearMap) z = 0 := by rw [← heq]; exact hz
  obtain ⟨y, hy⟩ := (hexF z).mp hz'
  rw [← hy]
  exact hrange y
