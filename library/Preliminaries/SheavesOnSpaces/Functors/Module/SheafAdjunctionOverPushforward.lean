/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/SheafAdjunctionOverPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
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
# The abstract left adjoint of the pushforward over `f_*𝒪`

Let `f : X ⟶ Y` be a continuous map and `𝒪` a sheaf of rings on `X`, so that `f_*𝒪` is a
sheaf of rings on `Y`. This file records the pushforward `ℱ ↦ f_*ℱ` from sheaves of
`𝒪`-modules to sheaves of `f_*𝒪`-modules (`pushforwardModule`) and Mathlib's left adjoint of it
(`tensorPullbackModule`), together with the adjunction between them
(`pullbackPushforwardAdjunction008Z`).

`tensorPullbackModule` is `SheafOfModules.forget ⋙ PresheafOfModules.pullback ⋙ sheafification`,
where `PresheafOfModules.pullback` is Mathlib's *abstract* left adjoint of the presheaf
pushforward: it is not the tensor product `𝒪 ⊗_{f^{-1}f_*𝒪} f^{-1}𝒢` of Stacks 008Z, and nothing
here identifies it with that tensor product. Stacks 008Z, with its explicit tensor product along
the canonical map `f^{-1}f_*𝒪 ⟶ 𝒪`, is `TensorInverseImagePushforward.adjunction` in
`StacksFrontier.Topology.Sheaves.Functors.Module.TensorInverseImagePushforward`, where
`TensorInverseImagePushforward.tensorFunctorIsoTensorPullbackModule` identifies the explicit
functor with `tensorPullbackModule`.

Both functors here are taken along `canonicalRingHom`, the identity `𝟙 (f_*𝒪)`, which is the
transpose of the counit `f^{-1}f_*𝒪 ⟶ 𝒪` under the `(f^{-1}, f_*)` adjunction.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/-- The functor `V ↦ f^{-1}V` on opens induced by a continuous map `f : X ⟶ Y`. -/
@[sga "4 III 1.9.1", sga "4 IV 4.1.1" "the functor f^{-1}"]
abbrev opensMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Functor (Opens Y) (Opens X) :=
  Opens.map f

/-- The pushforward functor `f_*` on sheaves of rings, `(f_*𝒪)(V) = 𝒪(f^{-1}V)`. -/
noncomputable def pushforwardSheafRing {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Sheaf (Opens.grothendieckTopology X) RingCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology Y) RingCat.{u} :=
  (opensMap f).sheafPushforwardContinuous RingCat _ _

/-- The sheaf of rings `f_*𝒪` on `Y` obtained by pushing forward `𝒪`. -/
noncomputable def pushOfRing {X Y : TopCat.{u}} (f : X ⟶ Y)
    (𝒪 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    Sheaf (Opens.grothendieckTopology Y) RingCat.{u} :=
  (pushforwardSheafRing f).obj 𝒪
