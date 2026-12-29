/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/BoxProductFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Differentials.BoxProductRightSections
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.BoxProductSections
public import Preliminaries.CommutativeAlgebra.TensorProduct.BaseChangeCancellation
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.Functors
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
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
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# The box-product bifunctor of differential operators

Let `a : X ⟶ S` and `b : Y ⟶ S` be morphisms of schemes. The external tensor product
`F ⊠ G = pr₁^*F ⊗ pr₂^*G` of two quasi-coherent modules and the box product `D ⊠ E` of two
finite-order differential operators together form a functor
`(F, G) ↦ F ⊠ G` from the product of the categories of finite-order differential operators on
`X/S` and on `Y/S` to the category on `X ×_S Y / S`. Both functor laws are read off from the
action of `D ⊠ E` on the sections of `F ⊠ G` attached to a pair of local sections: such an
operator carries the section attached to `s` and `t` to the section attached to `D s` and `E t`,
and a differential operator of finite order relative to `S` out of a quasi-coherent module is
determined by its action on the sections over the affine charts of `X ×_S Y`. The same
computation makes the box product additive in each of its two arguments separately.

## Main results

* `DCAG.ExternalTensorPullback.externalTensorSection_add_left` and
  `DCAG.ExternalTensorPullback.externalTensorSection_add_right`: the section of `F ⊠ G` attached
  to a pair of local sections is additive in each of the two sections.
* `AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory.boxHom_add_left` and
  `AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory.boxHom_add_right`: the box product
  is additive in each of its two arguments.

## Implementation notes

The extensionality used is the `S`-relative one,
`AlgebraicGeometry.globalDiffOp_ext_of_chart_sections_overBase`: the two factors `D ⊠ 1` and
`1 ⊠ E` of `D ⊠ E` have finite order relative to the two projections separately, so their
composite has finite order only relative to `S`.

Several steps are written in term mode rather than by `rewrite`, because the goals involve the
coincidence of `AlgebraicGeometry.Scheme.Modules` with the sheaves of modules on the underlying
ringed space, which is not available at the transparency at which `rewrite` checks its motive.

## References

* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open DCAG.FibreProductAffineChart
open DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.ExternalTensorPullback

universe u

namespace DCAG.ExternalTensorPullback

/-- **The section of `F ⊠ G` attached to a pair of local sections is additive in the section of
`F`.** -/
theorem externalTensorSection_add_left {S P Q : Scheme.{u}} (p : P ⟶ S) (q : Q ⟶ S)
    (F : P.Modules) (G : Q.Modules) {U : P.Opens} {V : Q.Opens} (x x' : Γ(F, U)) (y : Γ(G, V))
    (W : (pullback p q).Opens) (hW₁ : W ≤ pullback.fst p q ⁻¹ᵁ U)
    (hW₂ : W ≤ pullback.snd p q ⁻¹ᵁ V) :
    externalTensorSection p q F G (x + x') y W hW₁ hW₂ =
      externalTensorSection p q F G x y W hW₁ hW₂ +
        externalTensorSection p q F G x' y W hW₁ hW₂ := by
  unfold externalTensorSection
  exact (congrArg _ ((congrArg (· ⊗ₜ _) ((congrArg _ (map_add _ x x')).trans (map_add _ _ _))).trans
    (TensorProduct.add_tmul _ _ _))).trans (toTensorSheafSection_add _ _ _ _ _ _)

/-- **The section of `F ⊠ G` attached to a pair of local sections is additive in the section of
`G`.** -/
theorem externalTensorSection_add_right {S P Q : Scheme.{u}} (p : P ⟶ S) (q : Q ⟶ S)
    (F : P.Modules) (G : Q.Modules) {U : P.Opens} {V : Q.Opens} (x : Γ(F, U)) (y y' : Γ(G, V))
    (W : (pullback p q).Opens) (hW₁ : W ≤ pullback.fst p q ⁻¹ᵁ U)
    (hW₂ : W ≤ pullback.snd p q ⁻¹ᵁ V) :
    externalTensorSection p q F G x (y + y') W hW₁ hW₂ =
      externalTensorSection p q F G x y W hW₁ hW₂ +
        externalTensorSection p q F G x y' W hW₁ hW₂ := by
  unfold externalTensorSection
  exact (congrArg _ ((congrArg (_ ⊗ₜ ·) ((congrArg _ (map_add _ y y')).trans (map_add _ _ _))).trans
    (TensorProduct.tmul_add _ _ _))).trans (toTensorSheafSection_add _ _ _ _ _ _)

end DCAG.ExternalTensorPullback

end
