/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometrically/IrreducibleSeparablyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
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
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.FieldTheory.IsSepClosed
public import Preliminaries.CommutativeAlgebra.GeometricallyIrreducible.Criteria
public import Preliminaries.Tags.StacksAttribute

/-!
# Irreducibility over a separably closed field

Let `X` be a scheme over a separably closed field `k`. The projection to `X` of the base change of
`X` along a field extension is a bijection on irreducible components. If `X` is irreducible, then it
is geometrically irreducible.

## Main results

* `AlgebraicGeometry.geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed`: an irreducible
  scheme over a separably closed field is geometrically irreducible.
* `AlgebraicGeometry.bijOn_irreducibleComponents_baseChange_of_isSepClosed`: the bijection on
  irreducible components.

## References

* [Stacks Project, Tag 020J](https://stacks.math.columbia.edu/tag/020J)
* [Stacks Project, Tag 038H](https://stacks.math.columbia.edu/tag/038H)
-/

@[expose] public section

open CategoryTheory Limits CommRingCat

namespace AlgebraicGeometry

universe u

/-- A field extension of a separably closed field is a geometrically irreducible algebra. -/
private theorem isGeometricallyIrreducible_of_isSepClosed
    (k K : Type u) [Field k] [IsSepClosed k] [Field K] [Algebra k K] :
    Algebra.IsGeometricallyIrreducible k K :=
  (Algebra.isGeometricallyIrreducible_iff_irreducibleSpace_primeSpectrum k K).mpr inferInstance

/-- An irreducible scheme over a separably closed field is geometrically irreducible. -/
@[stacks 020J, ega "IV 4.4.4" "more general", ega "IV 4.5.9" "(b) ⇒ (a), special case"]
theorem geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed
    (k : Type u) [Field k] [IsSepClosed k] (X : Scheme.{u})
    (f : X ⟶ Spec (.of k)) [IrreducibleSpace X] : GeometricallyIrreducible f := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ g ↦ ?_⟩
  let : Algebra k K := (Spec.fullyFaithful.preimage g).unop.hom.toAlgebra
  have := isGeometricallyIrreducible_of_isSepClosed k K
  have hg : Spec.map (ofHom (algebraMap k K)) = g := by simp [RingHom.algebraMap_toAlgebra]
  rw [← hg]
  infer_instance

/-- Let `X` be a scheme over a separably closed field `k` and `k' / k` a field extension. Taking
images under the projection `X ×ₖ Spec k' ⟶ X` is a bijection on irreducible components. -/
@[stacks 038H,
  sga "3 VIA 2.6.0" "k sep. alg. closed",
  ega "IV 4.5.19" "partial, special case",
  ega "IV 4.5.21" "more general",
  ega "IV 4.5.6" "(i), special case"]
theorem bijOn_irreducibleComponents_baseChange_of_isSepClosed
    (k k' : Type u) [Field k] [IsSepClosed k] [Field k'] [Algebra k k']
    (X : Scheme.{u}) (f : X ⟶ Spec (of k)) :
    Set.BijOn
      (fun Z ↦
        (pullback.fst (C := Scheme.{u}) f (Spec.map (ofHom (algebraMap k k')))).base '' Z)
      (irreducibleComponents
        (pullback (C := Scheme.{u}) f (Spec.map (ofHom (algebraMap k k')))))
      (irreducibleComponents X) := by
  have := isGeometricallyIrreducible_of_isSepClosed k k'
  let p := pullback.fst (C := Scheme.{u}) f (Spec.map (ofHom (algebraMap k k')))
  let e := Scheme.Hom.irreducibleComponentsEquiv p p.isOpenMap
  exact Set.InvOn.bijOn (f' := (p.base ⁻¹' ·))
    ⟨fun _ hZ ↦ congrArg Subtype.val (e.symm_apply_apply ⟨_, hZ⟩),
      fun _ _ ↦ Set.image_preimage_eq _ p.surjective⟩
    (fun _ hZ ↦ (e ⟨_, hZ⟩).2) fun _ hT ↦ (e.symm ⟨_, hT⟩).2

end AlgebraicGeometry
