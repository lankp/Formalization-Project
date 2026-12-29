/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/BoundedBelowCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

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

/-!
# Detecting boundedness below with a perfect generator on an algebraic space

Let `X` be a quasi-compact and quasi-separated algebraic space, `G` a perfect object of `D(𝒪_X)`
generating `D_QCoh(𝒪_X)` and `E` an object of `D_QCoh(𝒪_X)`. Then `E` is bounded below if and
only if `Hom(G[-i], E) = 0` for `i ≪ 0`, if and only if `Ext^i(G, E) = 0` for `i ≪ 0`, if and only
if `RHom_X(G, E)` is bounded below, if and only if `H^i(X, G^∨ ⊗^L E) = 0` for `i ≪ 0`, if and only
if `RΓ(X, G^∨ ⊗^L E)` is bounded below, if and only if these hold for every perfect `P` in place of
`G` together with the vanishing of `H^i(X, P ⊗^L E)` for `i ≪ 0` (Stacks 0GFI).

## Main results

* `AlgebraicGeometry.Space.subsingleton_hom_shift_iff_isZero_homology_tensorDual`:
  `Ext^i(P, E) = H^i(X, P^∨ ⊗^L E)` for perfect `P`, as a vanishing statement.

## Implementation notes

`Ext^i_X(G, E)` is `Hom_{D(𝒪_X)}(G, E[i])`. `RΓ(X, -)` and `RHom_X(G, -) = RΓ(X, R𝓗om(G, -))`
are read in `D(Γ(X, 𝒪_X))`; their membership in `D⁺(ℤ)` is the vanishing of their cohomology in
all sufficiently negative degrees, which does not depend on the ring of scalars. Generation of
`D_QCoh(𝒪_X)` by `G` is the condition that an object of `D_QCoh(𝒪_X)` receiving only zero morphisms
from the shifts of `G` is zero.

## References

* [Stacks Project, Tag 0GFI](https://stacks.math.columbia.edu/tag/0GFI)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] ModuleCat.hasDerivedCategory

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`Ext^i(P, E) = H^i(X, P^∨ ⊗^L E)` for a perfect `P`, as a vanishing statement.** -/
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

/-- `H^i(RHom_X(P, E)) = 0` exactly when `Ext^i(P, E) = 0` (Stacks 0B6E). -/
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
