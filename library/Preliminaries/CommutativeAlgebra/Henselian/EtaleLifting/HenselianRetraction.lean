/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/EtaleLifting/HenselianRetraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Preliminaries.Tags.StacksAttribute

/-!
# Étale maps into a henselian local ring (Stacks tag 08HQ)

Let `R → S` be a ring map with `S` henselian local, `p = R ∩ m_S`, `R → A` étale, `q` a prime
of `A` over `p` and `τ : κ(q) → κ(m_S)` a `κ(p)`-algebra map. There is a unique `R`-algebra map
`f : A → S` with `q = f⁻¹(m_S)` inducing `τ` on residue fields. The proof goes through
`S`-algebra retractions of the étale `S`-algebra `S ⊗[R] A`.
-/

@[expose] public section

open IsLocalRing in
/-- Uniqueness of the Hensel root: in a local ring, a root `a` of `f` at which the
derivative of `f` is a unit is the only root of `f` in its residue class modulo the
maximal ideal. -/
@[sga "3 VIIB 1.6" "partial"]
lemma hensel_root_unique
    {R : Type*} [CommRing R] [IsLocalRing R]
    (f : Polynomial R) (a b : R)
    (ha : Polynomial.eval a f = 0) (hb : Polynomial.eval b f = 0)
    (hua : IsUnit (Polynomial.eval a (Polynomial.derivative f)))
    (hab : b - a ∈ maximalIdeal R) : a = b := by
  obtain ⟨k, hk⟩ := f.binomExpansion a (b - a)
  rw [add_sub_cancel] at hk
  rw [hb, ha, zero_add] at hk
  have hk2 : 0 = (b - a) * (Polynomial.eval a (Polynomial.derivative f) + k * (b - a)) := by
    rw [hk]; ring
  set y := b - a with hy
  have hunit : IsUnit (Polynomial.eval a (Polynomial.derivative f) + k * y) := by
    have hky : k * y ∈ maximalIdeal R := Ideal.mul_mem_left _ _ hab
    rw [← notMem_maximalIdeal] at hua ⊢
    intro hmem
    exact hua (by simpa using Ideal.sub_mem _ hmem hky)
  have hy0 : y = 0 := hunit.mul_left_eq_zero.mp hk2.symm
  rw [hy, sub_eq_zero] at hy0
  exact hy0.symm

end
