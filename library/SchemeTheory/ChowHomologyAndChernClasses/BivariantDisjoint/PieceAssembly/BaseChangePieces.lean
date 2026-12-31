/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/BivariantDisjoint/PieceAssembly/BaseChangePieces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.Bivariant.Basic
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.Divisors.Chow.UniversalPrincipalDivisor.InfinityCartier
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import Preliminaries.CommutativeAlgebra.Length.RingEquiv
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Mathlib.Data.ENat.BigOperators
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericResidueField
public import SchemeTheory.PropertiesOfSchemes.Regular
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.IdealSheafStalk
public import Preliminaries.CommutativeAlgebra.Blowup.Affine
public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation

/-!
# Base changes along an open immersion of test schemes

## Main results

* `DCAG.Chow.isOpenImmersion_bivariantBaseChangeMap`: the map `T' ×_Y X ⟶ T ×_Y X` induced by an
  open immersion `T' ⟶ T` is an open immersion.

## References

* [Stacks Project, Tag 0B76](https://stacks.math.columbia.edu/tag/0B76)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### The pieces of a base change -/

/-- The canonical map between two base changes of `f` along a morphism of test schemes is an open
immersion as soon as that morphism is: it is a base change of it. -/
instance isOpenImmersion_bivariantBaseChangeMap {X Y T T' : Scheme.{u}} (f : X ⟶ Y) (g : T ⟶ Y)
    (q : T' ⟶ T) [IsOpenImmersion q] : IsOpenImmersion (bivariantBaseChangeMap f g q) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_bivariantBaseChangeMap f g q) inferInstance

end DCAG.Chow

end
