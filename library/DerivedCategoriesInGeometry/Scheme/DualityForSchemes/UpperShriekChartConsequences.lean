/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekChartConsequences.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Tor.IndependenceFlatModule
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinMorphisms.UpperShriekCriterion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.SeparatedFiniteTypeProper
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.TorIndependentBaseChange
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExtensionByZeroDerivedAdjunction
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Witnesses
public import Preliminaries.CommutativeAlgebra.DimensionFormula.Basic
public import Preliminaries.CommutativeAlgebra.NoetherNormalization.Basic
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.MvPolynomialFiber
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Defs
public import Preliminaries.CommutativeAlgebra.Sequence.RegularLocus
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Preliminaries.MoreOnAlgebra.Homology.ProjectiveDimension.Amplitude
public import Preliminaries.MoreOnAlgebra.Perfect.FibreDescent
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.CochainBaseChange
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeModules
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Composite
public import SchemeTheory.Varieties.Varieties.FunctionFieldEquivalence.Basic

/-!
# Gorenstein points and `f^!𝒪_Y`

## Main results

* `DCAG.Duality.isGorensteinAt_iff_exists_isInvertible_upperShriek`: a flat morphism `f` is
  Gorenstein at `x` if and only if `f^!𝒪_Y` is invertible near `x`; the Gorenstein locus is open.

## References

* [Stacks Project, Tag 0C08](https://stacks.math.columbia.edu/tag/0C08)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

variable {S : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S] {X Y : AlgebraicGeometry.FTS S}
  (f : X ⟶ Y) (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left))

/-- **[Stacks, Tag 0C08].** Let `S` be Noetherian, `f : X ⟶ Y` a flat morphism of `FTS S` and `x ∈
X`. Then `f` is Gorenstein at `x` if and only if `f^!𝒪_Y` is invertible on a neighbourhood of `x`.
In particular the set of points where `f` is Gorenstein is open in `X`. Here `f^!` is computed at
any compactification `j`. -/
@[stacks 0C08]
theorem isGorensteinAt_iff_exists_isInvertible_upperShriek [Flat f.left] :
    (∀ x : X.left, f.left.IsGorensteinAt (isLocallyNoetherian_fiber_left f) x ↔
      ∃ W : X.left.Opens, x ∈ W ∧
        letI := Scheme.Modules.derivedMonoidal W.toScheme
        MonoidalCategory.IsInvertible
          ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj
            (relativeDualizingComplexObj f j))) ∧
      IsOpen {x : X.left | f.left.IsGorensteinAt (isLocallyNoetherian_fiber_left f) x} :=
  ⟨isGorensteinAt_iff_exists_isInvertible f j,
    Scheme.Hom.isOpen_setOf_isGorensteinAt f.left⟩

end DCAG.Duality
