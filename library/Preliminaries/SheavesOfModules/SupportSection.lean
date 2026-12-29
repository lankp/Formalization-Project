/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/SupportSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Basis.ModuleFMap
public import Mathlib.Algebra.Category.ModuleCat.Stalk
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

@[expose] public section

universe u

set_option backward.isDefEq.respectTransparency false

/-!
# Supports of sections of a sheaf of modules

Let `X` be a ringed space and `F` a sheaf of `O_X`-modules. The support of a section `s : F(U)`
over an open `U` is the set of points `x ∈ U` at which the germ `s_x` is nonzero in the stalk
`F_x`, and the support of `F` is the set of points at which the stalk `F_x` is nonzero.

Stalks and germs of `F` are taken on its underlying `Ab`-valued presheaf `F.toPresheaf.presheaf`,
and those of `O_X` on the `RingCat`-valued presheaf `X.presheafRing`.

## Main definitions

* `AlgebraicGeometry.RingedSpace.ModuleSheaf.suppSection`: the support of a section of `F`.
* `AlgebraicGeometry.RingedSpace.ModuleSheaf.supp`: the support of `F`.

## Main results

* `AlgebraicGeometry.RingedSpace.ModuleSheaf.mem_supp_iff`: `Supp(F)` is the union of the supports
  of all sections of `F`.

## References

* [Stacks Project, Tag 01AT](https://stacks.math.columbia.edu/tag/01AT)
* [Stacks Project, Tag 01AU](https://stacks.math.columbia.edu/tag/01AU)
-/

open TopCat CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.RingedSpace.ModuleSheaf

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- The underlying `Ab`-valued presheaf of a sheaf of `O_X`-modules. -/
noncomputable abbrev abPresheaf (F : ModuleSheaf X) : TopCat.Presheaf Ab X.carrier :=
  F.toPresheaf.presheaf

/-- The germ at `x ∈ U` of a section `s : F(U)`, as an element of the stalk `F_x`. -/
noncomputable def sectionGerm (F : ModuleSheaf X) (U : Opens X.carrier) (x : X.carrier)
    (hx : x ∈ U) (s : F.toPresheaf.obj (Opposite.op U)) : F.abPresheaf.stalk x :=
  (F.abPresheaf.germ U x hx) s

/-- The support of a section `s : F(U)`: the set of points `x ∈ U` at which the germ `s_x` is
nonzero in the stalk `F_x`. -/
noncomputable def suppSection (F : ModuleSheaf X) (U : Opens X.carrier)
    (s : F.toPresheaf.obj (Opposite.op U)) : Set X.carrier :=
  {x | ∃ hx : x ∈ U, F.sectionGerm U x hx s ≠ 0}

/-- The support of `F`: the set of points `x` at which the stalk `F_x` has a nonzero element. -/
@[ega "0 3.1.6" "Supp(F)"]
noncomputable def supp (F : ModuleSheaf X) : Set X.carrier :=
  {x | ∃ a : F.abPresheaf.stalk x, a ≠ 0}

end AlgebraicGeometry.RingedSpace.ModuleSheaf

namespace AlgebraicGeometry.RingedSpace.ModuleSheaf

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}

/-- A point `x` lies in `Supp(F)` if and only if there exist an open set `U` with `x ∈ U` and a
section `s : F(U)` with `x ∈ Supp(s)`. Equivalently, `Supp(F)` is the union over all `(U, s)` of
`Supp(s)`. -/
@[stacks 01AU "(4)"]
theorem mem_supp_iff (F : ModuleSheaf X) (x : X.carrier) :
    x ∈ F.supp ↔ ∃ (U : Opens X.carrier) (s : F.toPresheaf.obj (Opposite.op U)),
      x ∈ F.suppSection U s := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨U, hx, s, hs⟩ := F.abPresheaf.exists_germ_eq a
    refine ⟨U, s, hx, ?_⟩
    rwa [sectionGerm, hs]
  · rintro ⟨U, s, hx, hne⟩
    exact ⟨F.sectionGerm U x hx s, hne⟩

end AlgebraicGeometry.RingedSpace.ModuleSheaf
