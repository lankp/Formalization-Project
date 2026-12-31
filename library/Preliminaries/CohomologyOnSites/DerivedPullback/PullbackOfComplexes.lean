/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackAlongRingedTopoi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the functor on
complexes; docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# The pull-back of complexes along a morphism of ringed sites

## Main definitions

* `DCAG.Sheaves.DerivedPullback.KFlatPullback.pullbackComplex`: the functor `f^*` on complexes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace DCAG.Sheaves.DerivedPullback.KFlatPullback

variable {X Y : AlgebraicGeometry.RingedTopos.{u, u, u}} [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}] (f : AlgebraicGeometry.RingedToposSiteHom X Y)

/-- The functor `f^*` on modules preserves zero morphisms. -/
@[stacks 0G7E "degreewise pullback"]
instance pullbackTopos_preservesZeroMorphisms :
    (show SheafOfModules.{u} (ringSheaf Y.O) ⥤ SheafOfModules.{u} (ringSheaf X.O) from
      f.pullbackTopos).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_additive f.pullbackTopos

/-- The functor `f^*` on complexes of modules, term by term. -/
abbrev pullbackComplex : CochainComplex (SheafOfModules.{u} (ringSheaf Y.O)) ℤ ⥤
    CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ :=
  (show SheafOfModules.{u} (ringSheaf Y.O) ⥤ SheafOfModules.{u} (ringSheaf X.O) from
    f.pullbackTopos).mapHomologicalComplex (ComplexShape.up ℤ)

end DCAG.Sheaves.DerivedPullback.KFlatPullback

end
