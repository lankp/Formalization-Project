/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineSiteQuasiCoherentObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BaseChange
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianObjectsLocalizing
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.QuasiCoherentCohomologyUnderFlatRestrictions
public import Preliminaries.Injectives.DerivedCategory.LocallySmall
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.QuasiCoherentModulesAndAffines
public import SchemeTheory.Descent.SmallAffineRingedTopos
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSite
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsite
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Support.SyntomicSiteRepresentatives
public import SchemeTheory.TopologiesOnSchemes.Syntomic.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.SyntomicTopology.Coverings
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering

/-!
# Quasi-coherent objects on a ringed site with the chaotic topology

On a ringed site with the chaotic topology whose restriction homomorphisms are flat, the
subcategories `D_QCoh(𝒪)`, of the complexes with quasi-coherent cohomology, and `QC(𝒪)`, of the
objects `K` with `RΓ(U, K) ⊗^L_{𝒪(U)} 𝒪(V) ≅ RΓ(V, K)` for all `V ⟶ U`, of `D(𝒪)` are equal
([Stacks, Tag 0GZR]). The affine opens of a scheme are an example.

## Main definitions

* `DCAG.ModulesOnACategory.QuasiCoherentCohomology.derivedQuasiCoherentEquivQC`: the
  equivalence `D_QCoh(𝒪) ≌ QC(𝒪)` on a ringed site with the chaotic topology and flat
  restriction homomorphisms.

## Main results

* `DCAG.ModulesOnACategory.QuasiCoherentCohomology.isQC_eq_hasQuasicoherentCohomology`: the equality
  of the two subcategories.

## References

* [Stacks, Tag 0GZZ](https://stacks.math.columbia.edu/tag/0GZZ)
* [Stacks, Tag 0GZR](https://stacks.math.columbia.edu/tag/0GZR)
* [Stacks, Tag 0GYV](https://stacks.math.columbia.edu/tag/0GYV)
* [Stacks, Tag 0GYW](https://stacks.math.columbia.edu/tag/0GYW)
* [Stacks, Tag 0GZW](https://stacks.math.columbia.edu/tag/0GZW)
* [Stacks, Tag 020T](https://stacks.math.columbia.edu/tag/020T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.ModulesOnACategory.QuasiCoherentEquivalence

universe w u v r

namespace DCAG.ModulesOnACategory.QuasiCoherentCohomology

open _root_.AlgebraicGeometry

/-- The objects of `D(𝒪)` whose cohomology sheaves are quasi-coherent. -/
abbrev qcohCohomologyProperty (X : RingedSite.{u, v, r}) :
    ObjectProperty (DMod.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :=
  hasQuasicoherentCohomology.{w} X

/-- The objects of `D(𝒪)` that belong to `QC(𝒪)` ([Stacks, Tag 0GYV]). -/
abbrev isQCProperty {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{r}}
    (bc : BaseChangeData.{w} O) : ObjectProperty (DMod.{w} O) :=
  fun K ↦ IsQC.{w} bc K

/-- [Stacks, Tag 0GZR] as an equality of subcategories. On a ringed site with the chaotic topology
whose restriction homomorphisms are flat, the object property cutting out `QC(𝒪) ⊆ D(𝒪)` and the
object property cutting out `D_QCoh(𝒪) ⊆ D(𝒪)` are the same property. -/
theorem isQC_eq_hasQuasicoherentCohomology (X : RingedSite.{u, v, r}) (hX : X.J = ⊥)
    (hflat : ∀ {U V : X.Cᵒᵖ} (a : V ⟶ U), RingHom.Flat (X.O.obj.map a).hom)
    (bc : BaseChangeData.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :
    isQCProperty.{w} bc = qcohCohomologyProperty.{w} X :=
  funext fun K ↦ propext (isQC_iff_hasQuasicoherentCohomology.{w} X hX hflat bc K)

/-- The comparison `D_QCoh(𝒪) ≌ QC(𝒪)`. On a ringed site with the chaotic topology whose restriction
homomorphisms are flat, the derived category with quasi-coherent cohomology is equivalent to the
category of the objects `K` with `RΓ(U, K) ⊗^L_{𝒪(U)} 𝒪(V) ≅ RΓ(V, K)` for all `V ⟶ U`. -/
def derivedQuasiCoherentEquivQC (X : RingedSite.{u, v, r}) (hX : X.J = ⊥)
    (hflat : ∀ {U V : X.Cᵒᵖ} (a : V ⟶ U), RingHom.Flat (X.O.obj.map a).hom)
    (bc : BaseChangeData.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :
    (qcohCohomologyProperty.{w} X).FullSubcategory ≌ QC.{w} bc :=
  ObjectProperty.fullSubcategoryCongr (isQC_eq_hasQuasicoherentCohomology.{w} X hX hflat bc).symm

end DCAG.ModulesOnACategory.QuasiCoherentCohomology
