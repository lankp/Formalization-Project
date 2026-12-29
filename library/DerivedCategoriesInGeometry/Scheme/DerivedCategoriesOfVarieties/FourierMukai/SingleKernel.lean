/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/SingleKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.BoundedCoherentConditions
public import Preliminaries.CohomologyOnSites.DerivedTensor.DegreeZero
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleAcyclic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardQuasiCoherence
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.CanonicalSheafCertificate
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaStrictlyPerfect
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.AlgebraicFlatness
public import SchemeTheory.MoreOnMorphisms.FlatLocus
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Equivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentPushforward
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.PropertiesOfSchemes.GabberResult.Abelian
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Grothendieck
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.LinearAlgebra.Matrix.Dual
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.MoreOnAlgebra.Matrix.MinorIdeal
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.Exactness
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderKernels
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderCokernels
public import Preliminaries.SheavesOfModules.Quasicoherent

/-!
# The Fourier-Mukai functor of a module flat over the source, on modules

Let `S` be a scheme, let `X` and `Y` be schemes over `S` with `Y ⟶ S` flat, and let `𝒦` be an
`𝒪_{X ×_S Y}`-module flat over `X`. For an `𝒪_X`-module `ℱ` placed in degree zero, the
Fourier-Mukai functor with kernel `𝒦` is computed by the underived formula:

* `L pr_1^*(ℱ[0]) = (pr_1^*ℱ)[0]`, since `pr₁` is flat;
* `(pr_1^*ℱ)[0] ⊗^𝐋 𝒦[0] = (pr_1^*ℱ ⊗ 𝒦)[0]`: the left side is bounded below by `0` because
  `𝒦` has Tor amplitude `[0, 0]` over `pr_1^{-1}𝒪_X`, bounded above by `0` by right
  t-exactness, and in degree `0` the canonical map to the ordinary tensor product is an
  isomorphism;
* `R pr_{2,*}(𝒢[0]) = (pr_{2,*}𝒢)[0]` whenever `R^q pr_{2,*}𝒢 = 0` for `q > 0`.

## Main definitions

* `AlgebraicGeometry.fourierMukaiPullbackSingleIso`: `L pr_1^*(-[0]) ≅ (pr_1^* -)[0]`.
* `AlgebraicGeometry.fourierMukaiPushforwardSingleUnit`: the canonical map
  `(pr_{2,*} 𝒢)[0] ⟶ R pr_{2,*}(𝒢[0])`.

## References

* [Stacks Project, Tag 0FYQ](https://stacks.math.columbia.edu/tag/0FYQ)
* [Stacks Project, Tag 0G00](https://stacks.math.columbia.edu/tag/0G00)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-! ### The derived pullback of a module along a flat first projection -/

/-- **`L pr_1^*(ℱ[0]) ≅ (pr_1^*ℱ)[0]` for a flat first projection**, naturally in `ℱ`. -/
def fourierMukaiPullbackSingleIso (hflat : AlgebraicGeometry.IsFlat (fourierMukaiFst f g)) :
    DerivedCategory.singleFunctor X.Modules 0 ⋙ fourierMukaiPullback f g ≅
      modulePullback (fourierMukaiFst f g) ⋙
        DerivedCategory.singleFunctor (Limits.pullback f g).Modules 0 :=
  Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQh _ 0) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (HomotopyCategory.singleFunctor _ 0)
      (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackComparisonIsoOfIsFlat _ hflat) ≪≫
    DCAG.DerivedFunctor.mapSingleQhIso (modulePullback (fourierMukaiFst f g)) 0

/-! ### The derived direct image of a module without higher direct images

This section is stated in the spelling of the derived direct image of ringed spaces. -/

section Pushforward

variable {Z W : RingedSpace.{u, u}} (p : Z ⟶ W)

/-- `R p_*` commutes with the shift. -/
local instance commShift_singleKernelPushforward : (derivedPushforward p).CommShift ℤ :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardCommShift p

/-- `R p_*` is exact. -/
local instance isTriangulated_singleKernelPushforward : (derivedPushforward p).IsTriangulated :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward_isTriangulated p

end Pushforward

end AlgebraicGeometry

end
