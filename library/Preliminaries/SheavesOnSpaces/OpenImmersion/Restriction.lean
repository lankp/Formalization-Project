/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/OpenImmersion/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Geometry.RingedSpace.SheafedSpace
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
import Preliminaries.Tags.EgaSgaAttribute
/-!
# Stacks 00A1 — restriction of a (pre)sheaf to an open subspace

Stacks 00A1 defines the restriction `G|_U` of a (pre)sheaf on a space `X` to an open subset
`U ⊆ X`, in four settings. All four constructions are given here:

* (1) `restrictPresheaf`, for a presheaf `G` of objects of a category `C`: precomposition with
  the opposite of the open-embedding functor `Opens U ⥤ Opens X`, so `V ↦ G(V)` for `V ⊆ U`;
* (2) `local_restrictSheaf`, for a sheaf: the sheaf pullback
  `Topology.IsOpenEmbedding.sheafPullback` along the inclusion of `U`;
* (3) `openSubspace`, for a ringed space `(X, 𝒪)`: the open subspace with underlying space `U`
  and structure sheaf `𝒪|_U`, obtained from `SheafedSpace.restrict`;
* (4) `restrictPresheafOfModules`, for a presheaf of `𝒪`-modules: the functor
  `PresheafOfModules.pushforward` along the open-embedding functor, landing in presheaves of
  modules over `𝒪|_U`.

Both the sheaf pullback along an open embedding and `PresheafOfModules.pushforward` have
underlying presheaves that are definitionally `restrictPresheaf`, so the comparisons of (2)
and (4) with (1) recorded here are reflexivities.
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry Opposite

/-- Open subspace of a ringed space `(X, 𝒪)` associated to an open `U ⊆ X`. -/
@[stacks 00A1 "(3)",
  ega "0 4.1.2" "special case",
  sga "2 I 1.7" "special case",
  sga "4 IV 14.1" "special case"]
noncomputable def openSubspace
    (X : SheafedSpace CommRingCat) (U : Opens X) :
    SheafedSpace CommRingCat :=
  X.restrict U.isOpenEmbedding
