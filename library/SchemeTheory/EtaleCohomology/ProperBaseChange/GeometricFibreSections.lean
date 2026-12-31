/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ProperBaseChange/GeometricFibreSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.IrreducibleFibres
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Variety.CompleteLocal.StrictlyHenselian
public import Preliminaries.MoreOnAlgebra.ZariskiPair
public import Preliminaries.SitesAndSheaves.LocallyBijective
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.LocalProperties.Reduced
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import SchemeTheory.EtaleCohomology.DerivedEtale
public import SchemeTheory.EtaleCohomology.ExtensionByZero.Basic
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationComponentLift
public import SchemeTheory.EtaleCohomology.LocalAcyclicity.VanishingCyclesFibre
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Etale
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Monomorphism
public import SchemeTheory.LimitsOfSchemes.IntegralFamily
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.EtaleLocalStructure
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricComponentCountConstructible
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.Proper
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Comp
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.MorphismsOfSchemes.GeometricComponents
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet
public import SchemeTheory.Schemes.IdealSheafEqToHom
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
import SchemeTheory.MorphismsOfSchemes.Unramified.Properties

/-!
# Sections of étale morphisms

## Main results

* `DCAG.EtaleCohomology.isOpenImmersion_of_etale_section`: a section of an étale morphism is an open
  immersion.
* `DCAG.EtaleCohomology.eq_of_etale_section_of_comp_eq`: sections over the spectrum of a local ring
  are equal if they agree at the closed point.

## References

* [Stacks Project, Tag 024T](https://stacks.math.columbia.edu/tag/024T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace DCAG.EtaleCohomology

section StrictlyHenselianBase

/-- A section of an étale morphism is an open immersion. -/
@[ega "IV 17.9.3"]
theorem isOpenImmersion_of_etale_section {T S : Scheme.{u}} (g : T ⟶ S) [Etale g] (t : S ⟶ T)
    (ht : t ≫ g = 𝟙 S) : IsOpenImmersion t := by
  have : Etale (t ≫ g) := ht ▸ inferInstance
  have : Etale t := Etale.of_comp t g
  have : IsSplitMono t := IsSplitMono.mk' ⟨g, ht⟩
  exact IsOpenImmersion.of_flat_of_mono t

variable {R : Type u} [CommRing R] [StrictlyHenselianLocalRing R]

/-- Two sections of an étale morphism to the spectrum of a local ring are equal if they agree at a
point over the closed point. -/
theorem eq_of_etale_section_of_comp_eq {T : Scheme.{u}} (g : T ⟶ Spec (.of R)) [Etale g]
    {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ Spec (.of R))
    (hx : x (default : Spec (.of Ω)) = IsLocalRing.closedPoint R)
    (t t' : Spec (.of R) ⟶ T) (ht : t ≫ g = 𝟙 _) (ht' : t' ≫ g = 𝟙 _)
    (hcomp : x ≫ t = x ≫ t') : t = t' := by
  have hpt : t (IsLocalRing.closedPoint R) = t' (IsLocalRing.closedPoint R) := by
    simpa only [Scheme.Hom.comp_apply, hx] using
      congrArg (fun k : Spec (.of Ω) ⟶ T ↦ k (default : Spec (.of Ω))) hcomp
  have hoi : IsOpenImmersion t' := isOpenImmersion_of_etale_section g t' ht'
  have hclosed : IsLocalRing.closedPoint R ∈ t ⁻¹ᵁ t'.opensRange := by
    change t (IsLocalRing.closedPoint R) ∈ t'.opensRange
    rw [Scheme.Hom.mem_opensRange]
    exact ⟨IsLocalRing.closedPoint R, hpt.symm⟩
  have htop : t ⁻¹ᵁ t'.opensRange = ⊤ := IsLocalRing.closed_point_mem_iff.mp hclosed
  have hrange : Set.range t ⊆ Set.range t' := by
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ t ⁻¹ᵁ t'.opensRange := by rw [htop]; trivial
    exact Scheme.Hom.mem_opensRange.mp hz
  have hl : IsOpenImmersion.lift t' t hrange ≫ t' = t := IsOpenImmersion.lift_fac t' t hrange
  have hid : IsOpenImmersion.lift t' t hrange = 𝟙 _ := by
    have h : IsOpenImmersion.lift t' t hrange ≫ t' ≫ g = t ≫ g := by
      rw [← Category.assoc, hl]
    rwa [ht', Category.comp_id, ht] at h
  rw [← hl, hid, Category.id_comp]

end StrictlyHenselianBase

end DCAG.EtaleCohomology
