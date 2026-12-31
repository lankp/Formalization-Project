/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ExtensionZeroCoherent/
DeligneSystemTriangleExtensionCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCoherent.Modules
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.CohomologyOnSites.FilteredColimits.EquivalentSites
public import Preliminaries.CommutativeAlgebra.Noetherian.ArtinRees
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedSerreInducedTStructure
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegreeExtNaturality
public import Preliminaries.Hypercoverings.Sites.FreeAbelianSheaf
public import Preliminaries.ModulesOnSites.Sheaf.TensorHomAdjunction
public import Preliminaries.SitesAndSheaves.QuasiCompact.ObjectsAndColimits
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.RestrictOpen
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionCriteria.BaseAdicCompletion
public import SchemeTheory.CohomologyOfSchemes.Coherent.ArtinRees
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.FirstDisplaySurjectivity
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Abelian
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom
public import SchemeTheory.CohomologyOfSchemes.Duality.IdealPowerDegreeFiltration
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
public import SchemeTheory.Schemes.Duality.SheafSubquotient
public import SchemeTheory.Varieties.EulerCharDirectSum.Basic

/-!
# Restriction of `D^b_{Coh}(𝒪_X)` to an open subscheme

Restriction along an open immersion `j : U ⟶ X` is exact and carries coherent modules to coherent
modules.  Hence it carries `D^b_{Coh}(𝒪_X)` into `D^b_{Coh}(𝒪_U)`.

## Main results

* `AlgebraicGeometry.mem_boundedCoherentDerived_restrict`: the restriction of an object of
  `D^b_{Coh}(𝒪_X)` lies in `D^b_{Coh}(𝒪_U)`.

## Implementation notes

The derived categories are the models `HasDerivedCategory.standard`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open DCAG.AlgebraicGeometry.IdealPower

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry

variable {U X : Scheme.{u}}

/-- **Restriction along an open immersion `j : U ⟶ X` carries `D^b_{Coh}(𝒪_X)` into
`D^b_{Coh}(𝒪_U)`.** -/
lemma mem_boundedCoherentDerived_restrict (j : U ⟶ X) [IsOpenImmersion j]
    [IsLocallyNoetherian X] (L : DerivedCategory X.Modules) (hL : boundedCoherentDerived X L) :
    boundedCoherentDerived U ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj L) := by
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hc⟩ := hL
  refine ⟨⟨⟨a, fun i hi ↦ ?_⟩, ⟨b, fun i hi ↦ ?_⟩⟩, fun i ↦ ?_⟩
  · exact ((Scheme.Modules.restrictFunctor j).map_isZero (ha i hi)).of_iso
      (((Scheme.Modules.restrictFunctor j).mapDerivedCategoryHomologyIso i).app L)
  · exact ((Scheme.Modules.restrictFunctor j).map_isZero (hb i hi)).of_iso
      (((Scheme.Modules.restrictFunctor j).mapDerivedCategoryHomologyIso i).app L)
  · have : ((DerivedCategory.homologyFunctor X.Modules i).obj L).IsCoherent := hc i
    exact (coherentInModules U).prop_of_iso
      (((Scheme.Modules.restrictFunctor j).mapDerivedCategoryHomologyIso i).app L).symm
      (DCAG.Algebraization.isCoherent_restrict_of_isOpenImmersion j _)

end AlgebraicGeometry

end
