/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/MeromorphicSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Differentials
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
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient

/-!
# Meromorphic sections of a sheaf of modules

## Main definitions

* `AlgebraicGeometry.meromorphicSectionSheaf`: the sheaf `K_X(F)` of meromorphic sections of `F`,
  the extension of scalars to the sheaf of meromorphic functions.
* `AlgebraicGeometry.MeromorphicSection`: a global section of `K_X(F)`.
* `AlgebraicGeometry.IsRegularMeromorphicSection`: a meromorphic section by which multiplication is
  injective.

## References

* [Stacks Project, Tag 01X4](https://stacks.math.columbia.edu/tag/01X4)
* [Stacks Project, Tag 02OX](https://stacks.math.columbia.edu/tag/02OX)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u z

namespace AlgebraicGeometry

variable {X : TopCat.{u}}

/-- The sheaf `K_X(F)` of meromorphic sections of `F`, obtained by extension of scalars from
`O` to its sheaf of total quotient rings. -/
@[stacks 01X4 "part (1)", ega "IV 20.1.3" "M_X(F)"]
noncomputable abbrev meromorphicSectionSheaf (O : TopCat.Sheaf CommRingCat.{u} X)
    (F : SheafOfModules.{max u z} (DCAG.Sheaves.Differentials.ringSheaf (C := Opens X)
      (J := Opens.grothendieckTopology X) O)) :
    SheafOfModules.{max u z} (DCAG.Sheaves.Differentials.ringSheaf (C := Opens X)
      (J := Opens.grothendieckTopology X) (totalQuotientSheaf (X := X) O)) := by
  letI : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u z} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, max u z} _ _
  letI : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{max u z} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, max u z} _
  exact (DCAG.Sheaves.ChangeOfRings.changeOfRings.{z, u, u}
    (Opens.grothendieckTopology X) (toTotalQuotientSheaf O)).obj F

/-- A meromorphic section of `F` is a global section of `K_X(F)`. -/
@[stacks 01X4 "part (2)", ega "IV 20.1.3" "M(X,F)"]
abbrev MeromorphicSection (O : TopCat.Sheaf CommRingCat.{u} X)
    (F : SheafOfModules.{max u z} (DCAG.Sheaves.Differentials.ringSheaf (C := Opens X)
      (J := Opens.grothendieckTopology X) O)) :=
  (meromorphicSectionSheaf O F).sections

/-- A meromorphic section is regular if its induced map from the total quotient sheaf
to the meromorphic section sheaf is injective. -/
@[stacks 02OX, ega "IV 20.1.8" "regular section defn"]
noncomputable abbrev IsRegularMeromorphicSection (O : TopCat.Sheaf CommRingCat.{u} X)
    (L : SheafOfModules.{u} (DCAG.Sheaves.Differentials.ringSheaf (C := Opens X)
      (J := Opens.grothendieckTopology X) O))
    (s : MeromorphicSection O L) : Prop :=
  IsRegularSection (totalQuotientSheaf O).presheaf
    (DCAG.Sheaves.Differentials.ringSheaf (totalQuotientSheaf O)).property s

end AlgebraicGeometry
