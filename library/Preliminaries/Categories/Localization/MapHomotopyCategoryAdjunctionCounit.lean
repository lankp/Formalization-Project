/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Localization/MapHomotopyCategoryAdjunctionCounit.lean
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
public import Mathlib.Combinatorics.Quiver.ReflQuiver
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
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints

/-!
# The induced adjunction on homotopy categories at the class of a complex

Let `adj : G ⊣ F` be an adjunction of additive functors between preadditive categories and let
`c` be a complex shape. At the class of a complex, the unit and counit of the induced adjunction
`CategoryTheory.Adjunction.mapHomotopyCategoryAdjunction` on homotopy categories are the classes
of the unit and counit of the degreewise adjunction
`CategoryTheory.Adjunction.mapHomologicalComplexAdjunction`.

## Main results

* `CategoryTheory.Adjunction.mapHomotopyCategoryAdjunction_unit_app_quotient` and
  `CategoryTheory.Adjunction.mapHomotopyCategoryAdjunction_counit_app_quotient`: the unit and the
  counit of the induced adjunction, at the class of a complex, are the classes of the degreewise
  unit and counit.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

variable {ι : Type*} {A : Type u₁} [Category.{v₁} A] [Preadditive A]
  {B : Type u₂} [Category.{v₂} B] [Preadditive B]
  {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]

/-- The unit of the adjunction induced on homotopy categories is, at the class of a complex, the
class of the degreewise unit. -/
lemma mapHomotopyCategoryAdjunction_unit_app_quotient (adj : G ⊣ F) (c : ComplexShape ι)
    (J : HomologicalComplex B c) :
    (mapHomotopyCategoryAdjunction adj c).unit.app ((HomotopyCategory.quotient B c).obj J) =
      (HomotopyCategory.quotient B c).map ((mapHomologicalComplexAdjunction adj c).unit.app J) :=
  rfl

end CategoryTheory.Adjunction

end
