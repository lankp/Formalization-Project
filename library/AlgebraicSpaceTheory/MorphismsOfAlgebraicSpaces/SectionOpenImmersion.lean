/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/SectionOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive

/-!
# Sections of unramified morphisms

A section of an unramified morphism of algebraic spaces is an open immersion. In particular this
holds for étale morphisms.

## References

* [Stacks Project, Tag 03KN](https://stacks.math.columbia.edu/tag/03KN)
* [Stacks Project, Tag 03KP](https://stacks.math.columbia.edu/tag/03KP)
* [Stacks Project, Tag 05W1](https://stacks.math.columbia.edu/tag/05W1)
* [Stacks Project, Tag 06CR](https://stacks.math.columbia.edu/tag/06CR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {P V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A section of an unramified morphism of algebraic spaces is an open immersion. -/
theorem isOpenImmersion_of_isUnramified_of_section
    (hP : IsAlgebraicSpace B S hS P) (hV : IsAlgebraicSpace B S hS V) (p : P ⟶ V)
    (hp : IsUnramified B S hS p) (s : V ⟶ P) (hs : s ≫ p = 𝟙 V) :
    IsOpenImmersion B S hS s :=
  (MorphismProperty.arrow_mk_iso_iff _ (arrowIsoMapDescSection B S hS p s hs)).1
    (presheaf_of_isPullback B S hS (pullback_map_diagonal_isPullback s (𝟙 P) p)
      (isOpenImmersion_diagonal_of_isUnramified B S hS hP hV p hp))

/-- A section of an étale morphism of algebraic spaces is an open immersion. See also [EGA, IV
17.9.3]. -/
theorem isOpenImmersion_of_isEtale_of_section
    (hP : IsAlgebraicSpace B S hS P) (hV : IsAlgebraicSpace B S hS V) (p : P ⟶ V)
    (hp : IsEtale B S hS p) (s : V ⟶ P) (hs : s ≫ p = 𝟙 V) :
    IsOpenImmersion B S hS s :=
  isOpenImmersion_of_isUnramified_of_section B S hS hP hV p
    (isUnramified_of_isEtale B S hS hp) s hs

end AlgebraicGeometry.Space

end
