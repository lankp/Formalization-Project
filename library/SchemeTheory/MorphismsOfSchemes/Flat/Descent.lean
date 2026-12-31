/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.BaseChangeSquare
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Polynomial.Basic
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
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterion
public import Preliminaries.Tags.StacksAttribute

/-!
# Descent of flatness along a surjective flat morphism

* `AlgebraicGeometry.flat_of_comp_of_surjective_flat`: if `f : X ⟶ Y` is surjective and flat and
  `f ≫ q` is flat, then `q : Y ⟶ S` is flat.

## References

* [Stacks Project, Tag 02JZ](https://stacks.math.columbia.edu/tag/02JZ)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Stacks 02JZ.** If `f : X ⟶ Y` is surjective and flat and `X` is flat over `S`, then `Y` is
flat over `S`. -/
@[stacks 02JZ "descent of scheme flatness"]
public theorem flat_of_comp_of_surjective_flat
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (q : Y ⟶ S)
    [Surjective f] [Flat f] [Flat (f ≫ q)] : Flat q := by
  refine (Flat.iff_flat_stalkMap q).2 fun y => ?_
  obtain ⟨x, rfl⟩ := f.surjective y
  let A := S.presheaf.stalk (q (f x))
  let B := Y.presheaf.stalk (f x)
  let C := X.presheaf.stalk x
  let h : A →+* B := (q.stalkMap (f x)).hom
  let g : B →+* C := (f.stalkMap x).hom
  have hcomp : ((f ≫ q).stalkMap x).hom = g.comp h := by
    simpa [h, g, RingHom.comp_apply] using
      congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp f q x)
  let : Algebra A B := h.toAlgebra
  let : Algebra B C := g.toAlgebra
  let : Algebra A C := (g.comp h).toAlgebra
  let : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Flat B C := Flat.stalkMap f x
  have : IsLocalHom (algebraMap B C) := by
    rw [RingHom.algebraMap_toAlgebra]
    infer_instance
  have : Module.FaithfullyFlat B C := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Module.Flat A C := RingHom.flat_algebraMap_iff.mp <| by
    rw [RingHom.algebraMap_toAlgebra (g.comp h), ← hcomp]
    exact Flat.stalkMap (f ≫ q) x
  exact RingHom.flat_algebraMap_iff.mpr
    (DCAG.Flatness.NilpotentFibreCriterion.flat_of_flat_of_faithfullyFlat C)

end AlgebraicGeometry
