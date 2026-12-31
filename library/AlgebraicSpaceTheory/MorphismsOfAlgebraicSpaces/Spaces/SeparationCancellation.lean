/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SeparationCancellation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import SchemeTheory.Schemes.ModuleSpecGammaAdditive
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MoreOnFlatness.Morphisms.FlatMorphisms.EtaleBase
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import Preliminaries.Tags.StacksAttribute

/-!
# Quasi-separatedness and properness of the first factor

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic spaces. If `f ≫ g` is quasi-separated,
then so is `f`. If `f ≫ g` is proper and `g` is separated, then `f` is proper.

## References

* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
* [Stacks Project, Tag 03KK](https://stacks.math.columbia.edu/tag/03KK)
* [Stacks Project, Tag 03KR](https://stacks.math.columbia.edu/tag/03KR)
* [Stacks Project, Tag 03KS](https://stacks.math.columbia.edu/tag/03KS)
* [Stacks Project, Tag 03XF](https://stacks.math.columbia.edu/tag/03XF)
* [Stacks Project, Tag 03ZM](https://stacks.math.columbia.edu/tag/03ZM)
* [Stacks Project, Tag 0462](https://stacks.math.columbia.edu/tag/0462)
* [Stacks Project, Tag 04NX](https://stacks.math.columbia.edu/tag/04NX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If `f ≫ g` is quasi-separated, then so is `f`. -/
theorem isQuasiSeparated_of_comp {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (g : Y ⟶ Z) (hfg : IsQuasiSeparated B S hS (f ≫ g)) :
    IsQuasiSeparated B S hS f :=
  isQuasiCompact_of_isPullback B S hS (Limits.pullback.diagonal_comp_isPullback f g) hfg

/-- If `f ≫ g` is proper and `g` is separated, then `f` is proper. -/
@[stacks 04NX "part (2): properness"]
theorem isProper_of_comp_of_isSeparated {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hfg : IsProper B S hS (f ≫ g)) (hg : IsSeparated B S hS g) :
    IsProper B S hS f :=
  ⟨isSeparated_of_comp B S hS f g hfg.1,
    ⟨isLocallyOfFiniteType_of_comp B S hS hX hY hZ f g hfg.2.1.1,
      isQuasiCompact_of_comp_of_isQuasiSeparated B S hS f g hX hZ hfg.2.1.2
        (isQuasiSeparated_of_isSeparated B S hS hg)⟩,
    universallyClosed_of_comp_of_isSeparated B S hS hX hY hZ f g hfg.2.2 hg⟩

end AlgebraicGeometry.Space

end
