/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/BoxProductRightSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorPresentations
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSectionGeneration
public import SchemeTheory.ConstructionsOfSchemes.FibreProductAffineChart.Basic
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections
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
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# The box product of the identity with a differential operator, on external tensor sections

Let `a : X ⟶ S` and `b : Y ⟶ S` be morphisms of schemes, let `F` be a quasi-coherent
`𝒪_X`-module and let `E : G ⟶ G'` be a differential operator of order at most `l` between
quasi-coherent `𝒪_Y`-modules. The operator `1 ⊠ E` of
`AlgebraicGeometry.boxOpRight` is `E ⊠ 1` on `Y ×_S X`, read through the symmetry of the fibre
product, so its value on the section of `F ⊠ G` attached to a pair of local sections is computed
from `AlgebraicGeometry.boxOpLeft_externalTensorSection` on `Y ×_S X`: it carries the section
attached to `s` and `t` to the section attached to `s` and `E t`. As on the left, the resulting
operator does not depend on the order bound used to build it, so the morphism
`AlgebraicGeometry.FiniteOrderDifferentialOperatorCategory.boxHomRight` of the category of
finite-order differential operators is canonical.

## Implementation notes

The order bound enters `AlgebraicGeometry.boxOpRight` only through
`AlgebraicGeometry.boxOpLeft`: the three conjugations transporting the operator across the
symmetry are subtype equivalences whose underlying maps are independent of the order, so
independence of the bound is `AlgebraicGeometry.boxOpLeft_eq_of_order` transported, and no second
gluing argument is needed.

The transport across the symmetry `σ : X ×_S Y ⟶ Y ×_S X` is read on sections with
`AlgebraicGeometry.Scheme.Modules.pullbackSection` rather than with the unit of `σ^* ⊣ σ_*` alone:
`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback_inv_pullbackSection` is stated over an
arbitrary open of the source, so the equality `σ⁻¹(σ(W)) = W` is absorbed into a chain of
inclusions of opens, which `Subsingleton (U ⟶ V)` collapses, and no transport along an equality of
opens appears.

## References

* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.ExternalTensorPullback

universe u

namespace AlgebraicGeometry

/-- An isomorphism of sheaves of modules followed by its inverse is the identity on sections. -/
theorem modulesHomApp_inv_hom {Z : Scheme.{u}} {M N : Z.Modules} (e : M ≅ N) (U : Z.Opens)
    (x : Γ(M, U)) :
    Scheme.Modules.Hom.app e.inv U (Scheme.Modules.Hom.app e.hom U x) = x := by
  have h : Scheme.Modules.Hom.app e.hom U ≫ Scheme.Modules.Hom.app e.inv U = 𝟙 _ := by
    rw [← Scheme.Modules.Hom.comp_app, e.hom_inv_id, Scheme.Modules.Hom.id_app]
  exact ConcreteCategory.congr_hom h x

end AlgebraicGeometry

end
