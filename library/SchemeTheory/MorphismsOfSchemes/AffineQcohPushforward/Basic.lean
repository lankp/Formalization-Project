/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineQcohPushforward/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import Preliminaries.SheavesOfModules.CoherentOfFiniteType.Basis

/-!
# Direct image along an affine morphism as a module over the direct image of the structure sheaf

Let `f : X ⟶ S` be a morphism of schemes. The direct image of an `𝒪_X`-module is a module over the
sheaf of rings `f_* 𝒪_X`, and its restriction of scalars along `𝒪_S ⟶ f_* 𝒪_X` is the usual direct
image. If `f` is affine, the direct image of a quasi-coherent module is quasi-coherent over `𝒪_S`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineQcohPushforward.pushforwardRing`: the direct image `f_* R` of a
  sheaf of rings along a continuous map.
* `DCAG.AlgebraicGeometry.AffineQcohPushforward.pushforwardModules`: the direct image of sheaves of
  modules, as a functor to modules over `f_* R`.

## Main results

* `DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_restrictScalars_pushforward`: for
  `f` affine and `M` quasi-coherent, `f_* M` is a quasi-coherent `𝒪_S`-module.
* `DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_restrictScalars_pushforwardRing`:
  for `f` affine, `f_* 𝒪_X` is a quasi-coherent `𝒪_S`-algebra.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe v u

namespace DCAG.AlgebraicGeometry.AffineQcohPushforward

/-! ### The pushed-forward sheaf of rings and the direct image over it -/

section Topological

variable {X Y : TopCat.{u}} (f : X ⟶ Y)
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- The pushforward `f_* R` of a sheaf of rings along a continuous map. -/
noncomputable def pushforwardRing :
    Sheaf (Opens.grothendieckTopology Y) RingCat.{u} :=
  ((Opens.map f).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R

/-- The direct image of sheaves of modules along a continuous map `f`, regarded as a functor to
the sheaves of modules over `f_* R`. -/
noncomputable def pushforwardModules :
    SheafOfModules.{v} R ⥤ SheafOfModules.{v} (pushforwardRing f R) :=
  SheafOfModules.pushforward.{v} (𝟙 (pushforwardRing f R))

end Topological

/-! ### The structure sheaf is quasi-coherent -/

/-- The structure sheaf of a scheme is quasi-coherent as a module over itself. -/
instance isQuasicoherent_unit (X : Scheme.{u}) :
    (SheafOfModules.unit X.ringCatSheaf).IsQuasicoherent :=
  CoherentOfFiniteType.isQuasicoherent_unit

/-! ### Comparison with the direct image of modules over the structure sheaves -/

section Scheme

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The direct image of a quasi-coherent module along an affine morphism is quasi-coherent as a
module over the structure sheaf of the target (Stacks 02KG). -/
theorem isQuasicoherent_restrictScalars_pushforward [IsAffineHom f] (M : X.Modules)
    [M.IsQuasicoherent] :
    ((SheafOfModules.restrictScalars f.toRingCatSheafHom).obj
      ((pushforwardModules.{u} f.base X.ringCatSheaf).obj M)).IsQuasicoherent :=
  AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom f M

/-- For an affine morphism `f : X ⟶ S`, the sheaf of rings `f_* 𝒪_X` is quasi-coherent as an
`𝒪_S`-module: it is a quasi-coherent `𝒪_S`-algebra. -/
theorem isQuasicoherent_restrictScalars_pushforwardRing [IsAffineHom f] :
    ((SheafOfModules.restrictScalars f.toRingCatSheafHom).obj
      (SheafOfModules.unit (pushforwardRing f.base X.ringCatSheaf))).IsQuasicoherent :=
  AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom f
    (SheafOfModules.unit X.ringCatSheaf)

end Scheme

end DCAG.AlgebraicGeometry.AffineQcohPushforward

end
