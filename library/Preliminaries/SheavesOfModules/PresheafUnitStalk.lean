/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AlgebraPullbackQcoh/UnitStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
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
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Basic

/-!
# The stalk of a presheaf of rings as an abelian group

The stalk of a presheaf of rings, as an abelian group, is the stalk of the presheaf of abelian
groups that underlies it as a module over itself.

## Main definitions

* `TopCat.Presheaf.unitStalkIso`: the isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace TopCat.Presheaf

variable {X : TopCat.{u}} (R : TopCat.Presheaf RingCat.{u} X) (x : X)

/-- The abelian group of the stalk of a presheaf of rings is the stalk of its presheaf of abelian
groups. -/
def unitStalkIso : (forget₂ RingCat.{u} AddCommGrpCat.{u}).obj (R.stalk x) ≅
    TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (PresheafOfModules.unit R).presheaf x :=
  preservesColimitIso (forget₂ RingCat.{u} AddCommGrpCat.{u}) ((OpenNhds.inclusion x).op ⋙ R)

/-- The isomorphism `unitStalkIso` sends the germ of a section to its germ. -/
lemma unitStalkIso_hom_germ (U : Opens X) (h : x ∈ U) (r : R.obj (op U)) :
    (unitStalkIso R x).hom.hom (TopCat.Presheaf.germ (C := RingCat.{u}) R U x h r) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u}) (PresheafOfModules.unit R).presheaf U x h r :=
  ConcreteCategory.congr_hom
    (ι_preservesColimitIso_hom (forget₂ RingCat.{u} AddCommGrpCat.{u})
      ((OpenNhds.inclusion x).op ⋙ R) (op ⟨U, h⟩)) r

end TopCat.Presheaf
