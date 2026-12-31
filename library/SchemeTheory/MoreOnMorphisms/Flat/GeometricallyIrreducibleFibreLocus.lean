/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/GeometricallyIrreducibleFibreLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.IrreducibleFibres
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
public import SchemeTheory.LimitsOfSchemes.FlatImageSystem
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
public import SchemeTheory.LimitsOfSchemes.IntegralFamily
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.FiniteNeighborhood
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.EtaleLocalStructure
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Comp
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.MorphismsOfSchemes.GeometricComponents
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet
public import SchemeTheory.Schemes.IdealSheafEqToHom
public import SchemeTheory.MoreOnMorphisms.AffineApproximationFibre
public import SchemeTheory.MoreOnMorphisms.FibreLocusSchemeBridge

/-!
# Constructibility of the geometrically irreducible fibre locus

## Main results

* `Algebra.isConstructible_geometricallyIrreducibleFibreLocus_of_finiteType`: the geometrically
  irreducible fibre locus of an algebra of finite type over a Noetherian ring is constructible.

## References

* [Stacks Project, Tag 055B](https://stacks.math.columbia.edu/tag/055B)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat Topology

open scoped TensorProduct

universe u

namespace Algebra

/-- Let `C` be an algebra of finite type over a Noetherian ring `A`.  Then the geometrically
irreducible fibre locus of `C` is constructible ([Stacks, Tag 055B] for one component).  See also
[EGA IV, 9.7.7]. -/
public theorem isConstructible_geometricallyIrreducibleFibreLocus_of_finiteType
    (A C : Type u) [CommRing A] [IsNoetherianRing A] [CommRing C] [Algebra A C]
    [Algebra.FiniteType A C] :
    IsConstructible (geometricallyIrreducibleFibreLocus A C) := by
  have : Algebra.FinitePresentation A C := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  have hlfp : LocallyOfFinitePresentation (Spec.map (ofHom (algebraMap A C))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2 ‹_›)
  have hloc : IsLocallyConstructible (geometricallyIrreducibleFibreLocus A C) := by
    have hset : geometricallyIrreducibleFibreLocus A C =
        {y : ↥(Spec (.of A)) |
          GeometricallyIrreducible
            ((Spec.map (ofHom (algebraMap A C))).fiberToSpecResidueField y)} :=
      Set.ext fun p ↦ mem_geometricallyIrreducibleFibreLocus_iff_fiberToSpecResidueField A C p
    rw [hset]
    exact isLocallyConstructible_geometricallyIrreducible_fiber _
      ⟨hlfp, inferInstance, inferInstance⟩
  exact hloc.isConstructible_of_subset_of_isCompact (Set.subset_univ _) isCompact_univ

end Algebra
