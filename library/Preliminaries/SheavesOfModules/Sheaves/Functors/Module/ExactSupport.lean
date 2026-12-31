/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/ExactSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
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
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.HomSheaf
public import Preliminaries.SheavesOnSpaces.Functors.Module.ExactSupportSections
public import Preliminaries.Tags.StacksAttribute

/-!
# Sheaf Hom with exact support

Let `i : Z ⟶ X` be a closed embedding of ringed spaces with `𝒪_X ⟶ i_* 𝒪_Z` surjective.

## Main definitions

In the namespace `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces`:

* `sheafHomExactSupport`: the functor from modules on `X` to modules on `Z` given by
  `SheafHom(i_* 𝒪_Z, -)`.
* `modulePushforwardSheafHomExactSupportAdjunction`: it is right adjoint to `i_*`.

## References

* [Stacks Project, Tag 0A75](https://stacks.math.columbia.edu/tag/0A75)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace RingedSpaceModuleAdjunction

namespace ClosedQuotientMorphismOfRingedSpaces

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- The functor `F ↦ SheafHom(i_* 𝒪_Z, F)` from modules on `X` to modules on `Z`. -/
@[stacks 0A75 "the functor"]
noncomputable def sheafHomExactSupport :
    SheafOfModules.{u} (structureSheafRing S.X) ⥤ SheafOfModules.{u} (structureSheafRing S.Z) :=
  homSheaf (structureSheafHom S.i) ⋙ S.moduleDescend

/-- The functor `i_*` is left adjoint to `F ↦ SheafHom(i_* 𝒪_Z, F)`. -/
@[stacks 0A75 "the adjunction"]
noncomputable def modulePushforwardSheafHomExactSupportAdjunction :
    modulePushforward S.i ⊣ S.sheafHomExactSupport :=
  S.moduleDescendAdjunction.comp (restrictScalarsHomAdjunction (structureSheafHom S.i))

end ClosedQuotientMorphismOfRingedSpaces

end RingedSpaceModuleAdjunction

end
