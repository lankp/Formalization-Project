/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GlueingSquishing/GlueingPicardSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Forget
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.Categories.Abelian.DeltaFunctor.FilteredColimit
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.InjectiveVanishing
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOfSheaves.SectionsExact.RightDerivedSections
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Preliminaries.CommutativeAlgebra.Category.Ring.UnitsFunctor
public import Preliminaries.CommutativeAlgebra.ProperGeomConnected.Local
public import Preliminaries.CommutativeAlgebra.ProperGeomConnected.Sections
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Preliminaries.ModulesOnSites.Sheaf.Picard
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.InvertibleRankOneIff.Basic
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SheavesOfModules.TensorProductSections
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Bases.QuasiCompactOpens
public import Preliminaries.Topology.Dimension.DimensionFunctionDifference
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Two models of the Picard group of a ringed space

The Picard group of a ringed space is defined on the isomorphism classes of invertible modules, and
also on a set in the universe of the sections in bijection with them.  The two groups are
isomorphic, by the map that sends the class of an invertible module to the class of the same module.

## Main definitions

* `DCAG.GluePicard.picardModelAddEquiv`: the isomorphism of the two groups.

## Main results

* `DCAG.GluePicard.picardModelAddEquiv_classOf`: it sends the class of an invertible module to the
  class of the same module.

## References

* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.GluePicard

open DCAG.RingedSpace (structureIsSheaf)
open DCAG.SheafOfModules (IsInvertible tensorProduct_isInvertible)
open DCAG.SheafOfModules.TensorSheafification (structureSheaf)

/-- The isomorphism class of an invertible module `L` underlies the class of `L` in the Picard
group. -/
private theorem picardClassEquiv_symm_picardClass (R : RingedSpace.{u, u})
    (L : SheafOfModules.{u} (structureSheaf R.presheaf (structureIsSheaf R)))
    (hL : IsInvertible R.presheaf (structureIsSheaf R) L) :
    (DCAG.SheafOfModules.picardClassEquiv R.presheaf (structureIsSheaf R)).symm
        (DCAG.SheafOfModules.picardClass R.presheaf (structureIsSheaf R) L hL) =
      toSkeleton (C := DCAG.SheafOfModules.InvertibleModules R.presheaf (structureIsSheaf R))
        ⟨L, hL⟩ :=
  Equiv.symm_apply_apply (DCAG.SheafOfModules.picardClassEquiv R.presheaf (structureIsSheaf R)) _

/-- The isomorphism between the Picard group of a ringed space, as the group of isomorphism classes
of invertible modules, and its model in the universe of the sections. -/
def picardModelAddEquiv (R : RingedSpace.{u, u}) :
    DCAG.Picard.ofRingedSpace R ≃+
      DCAG.SheafOfModules.Picard.PicardGroup R.presheaf (structureIsSheaf R) :=
  AddEquiv.mk' ((DCAG.SheafOfModules.picardClassEquiv R.presheaf (structureIsSheaf R)).symm.trans
    (DCAG.SheafOfModules.Picard.picardGroupData R.presheaf (structureIsSheaf R)).classEquiv) (by
    intro x y
    obtain ⟨L, hL, rfl⟩ := DCAG.SheafOfModules.exists_picardClass_eq _ _ x
    obtain ⟨N, hN, rfl⟩ := DCAG.SheafOfModules.exists_picardClass_eq _ _ y
    have hLN := @tensorProduct_isInvertible _ _ _ R.presheaf (structureIsSheaf R) _ _ _ _ hL hN
    have h (M : SheafOfModules.{u} (structureSheaf R.presheaf (structureIsSheaf R)))
        (hM : IsInvertible R.presheaf (structureIsSheaf R) M) :
        ((DCAG.SheafOfModules.picardClassEquiv R.presheaf (structureIsSheaf R)).symm.trans
          (DCAG.SheafOfModules.Picard.picardGroupData R.presheaf (structureIsSheaf R)).classEquiv)
            (DCAG.SheafOfModules.picardClass R.presheaf (structureIsSheaf R) M hM) =
          DCAG.SheafOfModules.Picard.classOf R.presheaf (structureIsSheaf R) M hM :=
      congrArg (DCAG.SheafOfModules.Picard.picardGroupData R.presheaf
        (structureIsSheaf R)).classEquiv (picardClassEquiv_symm_picardClass R M hM)
    exact (congrArg _ (DCAG.SheafOfModules.picardClass_tensorSheaf _ _ L N hL hN hLN)).trans
      ((h _ hLN).trans ((DCAG.SheafOfModules.Picard.classOf_tensor _ _ L N hL hN hLN).symm.trans
        (congrArg₂ (fun p q : DCAG.SheafOfModules.Picard.PicardGroup _ _ ↦ p + q)
          (h L hL) (h N hN)).symm)))

/-- The isomorphism `picardModelAddEquiv` sends the class of an invertible module to the class of
the same module. -/
theorem picardModelAddEquiv_classOf (R : RingedSpace.{u, u})
    (L : SheafOfModules.{u} (structureSheaf R.presheaf (structureIsSheaf R)))
    (hL : IsInvertible R.presheaf (structureIsSheaf R) L) :
    picardModelAddEquiv R (DCAG.SheafOfModules.picardClass R.presheaf (structureIsSheaf R) L hL) =
      DCAG.SheafOfModules.Picard.classOf R.presheaf (structureIsSheaf R) L hL :=
  congrArg (DCAG.SheafOfModules.Picard.picardGroupData R.presheaf (structureIsSheaf R)).classEquiv
    (picardClassEquiv_symm_picardClass R L hL)

end DCAG.GluePicard

end
