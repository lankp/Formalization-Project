/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Coherent/Basic.lean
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
public import Preliminaries.Tags.StacksAttribute

/-!
# Coherent modules and coherent rings

Let `R` be a ring. An `R`-module `M` is *coherent* if it is finitely generated and every finitely
generated submodule of `M` is finitely presented over `R`. A ring `R` is *coherent* if it is
coherent as a module over itself.

## Main definitions

* `Module.IsCoherent`: coherent modules.
* `IsCoherentRing`: coherent rings.

## Main results

* `isCoherentRing_of_isNoetherianRing`: a Noetherian ring is a coherent ring.
-/

@[expose] public section

@[expose] public section

/-- An `R`-module `M` is *coherent* if it is finitely generated and every
finitely generated submodule of `M` is finitely presented over `R`. -/
@[stacks_fixed 05CV "(1) coherent module: finite, every f.g. submodule finitely presented",
  sga "6 I 3.1" "special case", sga "6 IV 2.1" "special case"]
class Module.IsCoherent (R : Type*) (M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Prop where
  /-- A coherent module is finitely generated. -/
  finite : Module.Finite R M
  /-- Every finitely generated submodule of a coherent module is finitely
  presented. -/
  fg_submodule_finitePresentation :
    ∀ (N : Submodule R M), N.FG → Module.FinitePresentation R N

/-- A ring `R` is a *coherent ring* if it is coherent as a module over itself. -/
@[stacks_fixed 05CV "(2) coherent ring: coherent as a module over itself",
  ega "0 5.3.7" "special case"]
class IsCoherentRing (R : Type*) [Ring R] : Prop where
  /-- A coherent ring is coherent as a module over itself. -/
  isCoherent : Module.IsCoherent R R

end
end

@[expose] public section

end

@[expose] public section

variable (R : Type*) [CommRing R]

end

@[expose] public section

/-- Every left Noetherian ring is a coherent ring. -/
@[stacks 05CY, sga "6 I 3.6" "special case"]
theorem isCoherentRing_of_isNoetherianRing (R : Type*) [Ring R] [IsNoetherianRing R] :
    IsCoherentRing R :=
  ⟨⟨inferInstance, fun N hN =>
    have := Module.Finite.iff_fg.mpr hN
    Module.finitePresentation_of_finite R N⟩⟩

end
