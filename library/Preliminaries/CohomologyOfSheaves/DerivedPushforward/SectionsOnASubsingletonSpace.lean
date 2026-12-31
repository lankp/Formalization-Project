/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/SectionsOnASubsingletonSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.Topology.Sheaves.PUnit
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.LerayForDerivedSections
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.HomologicalFiltration
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.Tor.CohomologyProduct
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SheavesOfModules.Duality.AffineProjectionFormula
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections on a ringed space with at most one point

Let `(Z, O_Z)` be a ringed space with at most one point. A presheaf of `O_Z`-modules is a sheaf.
Hence the sections over an open subset form an exact functor on sheaves of `O_Z`-modules.

## Main definitions

* `DCAG.Cohomology.SubsingletonSections.subsingletonForgetEquivalence`: sheaves and presheaves of
  `O_Z`-modules are equivalent.

## Main results

* `DCAG.Cohomology.SubsingletonSections.isSheaf_of_presheafOfModules_of_subsingleton`: a presheaf of
  modules is a sheaf.
* `DCAG.Cohomology.SubsingletonSections.preservesFiniteColimits_sectionsOverOpen`: the sections form
  a right exact functor.

## Implementation notes

The exactness of restriction of scalars has names here, since the statement of [Lan26l, Lemma 5.2]
gives them a priority.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open DCAG.AssociatedSheaf
open DCAG.Cohomology.DerivedSectionsLeray

universe v u

namespace DCAG.Cohomology.SubsingletonSections

attribute [local instance] HasDerivedCategory.standard

/-! ### Restriction of scalars -/

/-- Restriction of scalars along a homomorphism of rings preserves finite limits. This is an
instance of Mathlib. -/
@[sga "4 IV 11.1.6" "special case"]
public instance preservesFiniteLimits_restrictScalars {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) : PreservesFiniteLimits (ModuleCat.restrictScalars.{v} f) := inferInstance

/-- Restriction of scalars along a homomorphism of rings preserves finite colimits. This is an
instance of Mathlib. -/
@[sga "4 IV 11.1.6" "special case"]
public instance preservesFiniteColimits_restrictScalars {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) : PreservesFiniteColimits (ModuleCat.restrictScalars.{v} f) := inferInstance

/-! ### Presheaves of modules on a space with at most one point -/

section Sheafhood

variable (Z : RingedSpace.{u, u}) [Subsingleton Z.carrier]

omit [Subsingleton Z.carrier] in
/-- The ring of sections of `O_Z` over the empty set is zero. -/
public theorem subsingleton_structureSheafRing_bot :
    Subsingleton ((structureSheafRing Z).obj.obj (op (⊥ : Opens Z.carrier))) :=
  CommRingCat.subsingleton_of_isTerminal (TopCat.Sheaf.isTerminalOfEmpty Z.sheaf)

/-- A presheaf of modules on a ringed space with at most one point is a sheaf. -/
public theorem isSheaf_of_presheafOfModules_of_subsingleton
    (N : PresheafOfModules.{u} (structureSheafRing Z).obj) :
    Presheaf.IsSheaf (Opens.grothendieckTopology Z.carrier) N.presheaf := by
  have hring := subsingleton_structureSheafRing_bot Z
  have h : Subsingleton (N.obj (op (⊥ : Opens Z.carrier))) :=
    Module.subsingleton ((structureSheafRing Z).obj.obj (op (⊥ : Opens Z.carrier))) _
  exact TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete (Subsingleton.elim _ _) N.presheaf
    (@AddCommGrpCat.isZero_of_subsingleton (N.presheaf.obj (op ⊥)) h).isTerminal

/-- A presheaf of modules on a ringed space with at most one point, regarded as a sheaf. -/
public def subsingletonSheafOfModules :
    PresheafOfModules.{u} (structureSheafRing Z).obj ⥤
      SheafOfModules.{u} (structureSheafRing Z) where
  obj N := ⟨N, isSheaf_of_presheafOfModules_of_subsingleton Z N⟩
  map f := ⟨f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- On a ringed space with at most one point, the equivalence of the categories of sheaves and of
presheaves of `O_Z`-modules. -/
public def subsingletonForgetEquivalence :
    SheafOfModules.{u} (structureSheafRing Z) ≌
      PresheafOfModules.{u} (structureSheafRing Z).obj where
  functor := SheafOfModules.forget _
  inverse := subsingletonSheafOfModules Z
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- On a ringed space with at most one point, the functor of sections over an open subset preserves
finite colimits. -/
public instance preservesFiniteColimits_sectionsOverOpen (U : Opens Z.carrier) :
    PreservesFiniteColimits (sectionsOverOpen Z U) := by
  have _ : (subsingletonForgetEquivalence Z).functor.IsEquivalence :=
    (subsingletonForgetEquivalence Z).isEquivalence_functor
  change PreservesFiniteColimits
    ((subsingletonForgetEquivalence Z).functor ⋙ PresheafOfModules.evaluation _ (op U))
  infer_instance

end Sheafhood

end DCAG.Cohomology.SubsingletonSections

end
