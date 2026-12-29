/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Tactic.NormNum.Parity
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.Data.NNRat.Floor
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Topology.Sheaves.Init

public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.TowerLTensor
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Flatness and base change

## Main results

* `Module.Flat.baseChange_and_of_flat_baseChange_of_isPushout_of_isLocalization`: for an `S`-module
  `M` flat over `R`, its base change to a localization `S'` of `S ⊗[R] R'` is flat over `R'`; the
  converse holds if `R → R'` is flat and `S → S'` is a local homomorphism of local rings.

## References

* [Stacks Project, Tag 00MQ](https://stacks.math.columbia.edu/tag/00MQ)
-/

@[expose] public section

@[expose] public section

open TensorProduct

namespace Module.Flat

/-- If `B` and `S'` are both `T`-compatible `R`-algebras over a tower `R → B → T` and
`R → T → S'`, then `R → B → S'` is a tower. -/
private theorem isScalarTower_of_tower_through {R B S' : Type*} (T : Type*) [CommRing R]
    [CommRing B] [CommRing T] [CommRing S'] [Algebra R B] [Algebra R T] [Algebra B T]
    [Algebra R S'] [Algebra B S'] [Algebra T S'] [IsScalarTower R B T] [IsScalarTower R T S']
    [IsScalarTower B T S'] : IsScalarTower R B S' :=
  .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R T S', IsScalarTower.algebraMap_apply R B T,
      ← IsScalarTower.algebraMap_apply B T S']

/-- **Stacks 00MQ**, parts (1) and (2). Let `S ← R → R'` be ring maps, let `T` be the pushout
`S ⊗_R R'`, let `S'` be a localization of `T` at a submonoid `W`, and let `f : M →ₗ[S] M'` realize
`M'` as the base change `S' ⊗_S M` of an `S`-module `M`. Then (1) if `M` is flat over `R` then
`M'` is flat over `R'`, and (2) if moreover `S` and `S'` are local with `S → S'` a local
homomorphism, then `M'` flat over `R'` and `R → R'` flat imply `M` flat over `R`.

Part (1) holds for an arbitrary such square: the source's local rings and local homomorphisms are
used only in part (2), and only for `S`, `S'` and `S → S'`, so they are bound inside the second
conjunct instead of in the signature.

Parts (3) and (4) of the source, that `S` flat over `R` implies `S'` flat over `R'` and that
`R' → S'` and `R → R'` flat imply `S` flat over `R`, are the instance `M := S`, `M' := S'`,
`f := Algebra.linearMap S S'`. -/
@[stacks 00MQ "Parts (1) and (2). Of the source's eight locality assumptions only `IsLocalRing S`,
`IsLocalRing S'` and `IsLocalHom (algebraMap S S')` are used, by part (2) alone, and they are bound
inside the second conjunct together with `Module.Flat R R'`, so that part (1) is stated for an
arbitrary commutative square; the rest are dropped. \"`S'` is a localization of `S ⊗_R R'`\" is
`IsLocalization W S'` over an abstract pushout `Algebra.IsPushout R S R' T`, as in the siblings
00P4 and 00RJ, and `M' = S' ⊗_S M` is `IsBaseChange S' f`, as in 00MO. Parts (3) and (4) are the
instance `M := S`, `M' := S'` and are not separate declarations."]
public theorem baseChange_and_of_flat_baseChange_of_isPushout_of_isLocalization
    (R : Type*) {S R' T S' M M' : Type*}
    [CommRing R] [CommRing S] [CommRing R'] [CommRing T] [CommRing S']
    [Algebra R S] [Algebra R R'] [Algebra R T] [Algebra S T] [Algebra R' T]
    [IsScalarTower R S T] [IsScalarTower R R' T] [Algebra.IsPushout R S R' T]
    [Algebra S S'] [Algebra R' S'] [Algebra T S']
    [IsScalarTower S T S'] [IsScalarTower R' T S']
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup M'] [Module S M'] [Module R' M'] [Module S' M']
    [IsScalarTower S S' M'] [IsScalarTower R' S' M']
    (W : Submonoid T) [IsLocalization W S'] (f : M →ₗ[S] M') (hf : IsBaseChange S' f) :
    (Module.Flat R M → Module.Flat R' M') ∧
      (∀ [IsLocalRing S] [IsLocalRing S'] [IsLocalHom (algebraMap S S')],
        Module.Flat R' M' → Module.Flat R R' → Module.Flat R M) := by
  -- `S'` is flat over `T` because it is a localization of it: this is the only use of `W`.
  have hTS' : Module.Flat T S' := IsLocalization.flat S' W
  refine ⟨fun hM => ?_, fun hM' hRR' => ?_⟩
  · -- Part (1). The reflected square exhibits `T ⊗_S M` as the base change `R' ⊗_R M`, which is
    -- flat over `R'` by flat base change, so `S' ⊗_T (T ⊗_S M) ≅ M'` is flat over `R'`.
    have : Algebra.IsPushout R R' S T := Algebra.IsPushout.symm inferInstance
    have : Module.Flat R' (T ⊗[S] M) :=
      Module.Flat.of_linearEquiv (Algebra.IsPushout.cancelBaseChange R R' S T M)
    have : Module.Flat R' (S' ⊗[T] (T ⊗[S] M)) :=
      Module.Flat.tensorProduct_of_flat_left (A := R') (C := T) (D := S') (P := T ⊗[S] M)
    exact Module.Flat.of_linearEquiv
      ((AlgebraTensorModule.cancelBaseChange S T S' S' M ≪≫ₗ hf.equiv).restrictScalars R').symm
  · -- Part (2). `S'` is flat over `S`, hence faithfully flat: this is part (3) for the reflected
    -- square.
    have : Module.Flat S T := Module.Flat.isBaseChange R S R' T Algebra.IsPushout.out
    have : Module.Flat S S' := Module.Flat.trans S T S'
    have : Module.FaithfullyFlat S S' := Module.FaithfullyFlat.of_flat_of_isLocalHom
    -- The two `R`-algebra structures on `S'` through the square agree, so `S'` is an `R`-algebra
    -- through either leg.
    let _ : Algebra R S' := ((algebraMap T S').comp (algebraMap R T)).toAlgebra
    have : IsScalarTower R T S' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower R S S' := isScalarTower_of_tower_through T
    have : IsScalarTower R R' S' := isScalarTower_of_tower_through T
    -- `S' ⊗_S M ≅ M'` is flat over `R`, and flatness descends along the faithfully flat `S → S'`.
    have : Module.Flat R' (S' ⊗[S] M) := Module.Flat.of_linearEquiv (hf.equiv.restrictScalars R')
    have : Module.Flat R (S' ⊗[S] M) := Module.Flat.trans R R' _
    exact Module.Flat.of_tensorProduct_of_faithfullyFlat (A := R) (C := S) (D := S') (P := M)

end Module.Flat

end

@[expose] public section

