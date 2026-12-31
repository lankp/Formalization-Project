/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/NormalizedOnOpensOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedOnOpens
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingModelSliceSite
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Formalism
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.NagataFormalism
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.OpenImmersionComposition
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDualizingComplexOfCharts
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Complexes.TensorInvertible
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.GorensteinFibres
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedHomTriangle
public import Preliminaries.MoreOnAlgebra.Homology.ExtIso
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective

/-!
# The upper shriek functor of an open immersion

For an open immersion `j : X ⟶ Y`, the object `j^! K` of the formalism of a choice of
compactifications is the derived restriction `K|_X`, as objects of `D(𝒪_X)`.

## Main definitions

* `DCAG.Duality.UpperShriek.shriekObjIsoDerivedRestrict`: the isomorphism.
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u v v'

namespace DCAG.Duality

namespace UpperShriek

variable (c : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsShriekable f → CompactificationOf (Over.mk f))

/-- For an open immersion `j : X ⟶ Y`, `j^! K` of the formalism of compactifications is the
derived restriction `K|_X` of `K`, as objects of `D(𝒪_X)` ([Stacks, Tag 0AU0]). -/
def shriekObjIsoDerivedRestrict {X Y : Scheme.{u}} (j : X ⟶ Y) (hj : IsShriekable j)
    [IsOpenImmersion j] (K : quasiCoherentDerivedCategoryPlusOfModel Y) :
    (((ofCompactifications c).shriek j hj).obj K).obj.obj ≅
      (Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj K.obj.obj :=
  (ObjectProperty.ι _).mapIso ((shriekOfIsoOfIsOpenImmersion c j hj).app K) ≪≫
    (OpenImmersion.restrictedDerivedRestrictCompιIso j).app K.obj

end UpperShriek

end DCAG.Duality
