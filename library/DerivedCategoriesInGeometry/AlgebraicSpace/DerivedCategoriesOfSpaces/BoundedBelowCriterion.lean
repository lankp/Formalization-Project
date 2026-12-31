/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/BoundedBelowCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedGlobalSectionsAtModel
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DetectingBoundedBelow
import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffinePerfectSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSetBaseChangeMate
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SmallEtaleBaseChangeMate
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Equivalence
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.CohomologyOnSites.DerivedTensor.InterfaceUnitNaturality
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.Flat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedGlobalSectionsCohomology

/-!
# Extensions of a perfect complex and cohomology

## Main results

* `AlgebraicGeometry.Space.subsingleton_hom_shift_iff_isZero_homology_tensorDual`: for `P` perfect,
  `Ext^i(P, E)` vanishes if and only if `H^i(X, P^∨ ⊗ E)` does.
* `AlgebraicGeometry.Space.isZero_homology_globalDerivedHom_iff`: the cohomology of `RHom(P, E)` in
  degree `i` vanishes if and only if `Ext^i(P, E)` does.

## References

* [Stacks Project, Tag 0GFI](https://stacks.math.columbia.edu/tag/0GFI)
* [Stacks Project, Tag 0B6E](https://stacks.math.columbia.edu/tag/0B6E)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] ModuleCat.hasDerivedCategory

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For `P` perfect, `Ext^i(P, E) = 0` if and only if `H^i(X, P^∨ ⊗ E) = 0`. -/
theorem subsingleton_hom_shift_iff_isZero_homology_tensorDual (X : AlgebraicSpaces B S hS)
    (P : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hP : (smallEtaleRingedSite B S hS X.1 X.2).IsPerfect P)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (i : ℤ) :
    Subsingleton (P ⟶ E⟦i⟧) ↔
      IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{u + 1} (globalSectionRingSmallEtale B S hS X.1 X.2)) i).obj
          ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj
            (((smallEtaleDerivedTensor B S hS X).obj
              (smallEtaleDerivedDual B S hS X P)).obj E))) := by
  refine Iff.trans ?_ (isZero_homology_derivedModuleGlobalSectionsSmallEtale_iff X _ i).symm
  let φ := (shiftFunctor (DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) i).mapIso
    (smallEtaleDerivedSheafHomIsoTensorDual B S hS X P E hP)
  refine ((homUnitShiftSmallEtaleDerivedSheafHomEquiv X P E i).subsingleton_congr.symm.trans
    (Iso.homCongr (Iso.refl _) φ).subsingleton_congr).trans ?_
  exact subsingleton_iff_forall_eq _

/-- The cohomology of `RHom(P, E)` in degree `i` vanishes if and only if `Ext^i(P, E) = 0`. -/
theorem isZero_homology_globalDerivedHom_iff (X : AlgebraicSpaces B S hS)
    (P E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2).obj
        (((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj E))) ↔
      Subsingleton (P ⟶ E⟦i⟧) := by
  refine (isZero_homology_derivedModuleGlobalSectionsSmallEtale_iff X _ i).trans ?_
  refine Iff.trans ?_ (homUnitShiftSmallEtaleDerivedSheafHomEquiv X P E i).subsingleton_congr
  exact (subsingleton_iff_forall_eq _).symm

end AlgebraicGeometry.Space

end
