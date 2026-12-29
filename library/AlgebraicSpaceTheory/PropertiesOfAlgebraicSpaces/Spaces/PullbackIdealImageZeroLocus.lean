/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PullbackIdealImageZeroLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianRelations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.DefiningIdealFiniteTypeOfQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealCoproductGenericIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFiniteTypeQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackSupportEquality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelAffineSurjectivityFromCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSectionGenerators
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoherentAdicSystem
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionIdealCorrespondence
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModuleNatIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardCompIsoAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType

/-!
# The inverse-image ideal: finiteness, its quotient and its zero locus

Let `g : X ⟶ X'` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf
site `B`, and let `𝓘 ⊆ 𝒪_{X'}` be a sheaf of ideals on the small étale site of `X'`.  The
inverse-image ideal `g⁻¹𝓘 · 𝒪_X` is `AlgebraicGeometry.Space.pullbackIdealImage`, the image of
`g^*𝓘 ⟶ g^*𝒪_{X'} ⟶ 𝒪_X`.  **This file proves, for an arbitrary morphism `g`, that the
inverse-image ideal of a finite type quasi-coherent sheaf of ideals is again one, that the
quotient `𝒪_X / g⁻¹𝓘 · 𝒪_X` is the pullback `g^*(𝒪_{X'} / 𝓘)`, and that the zero locus of
`g⁻¹𝓘 · 𝒪_X` is the inverse image of the zero locus of `𝓘`.**  No hypothesis on `g` is used:
in particular `g` need not be representable.

## Main results

* `AlgebraicGeometry.Space.supportOfSheaf_cokernel_ι_eq_idealZeroLocus` — for an arbitrary sheaf
  of ideals `ℐ ⊆ 𝒪_X`, the support of `𝒪_X / ℐ` is the zero locus `|V(ℐ)|`.

## Implementation notes

The corestriction `AlgebraicGeometry.Space.toPullbackIdealImage` of `g^*𝓘 ⟶ 𝒪_X` to the
inverse-image ideal is an epimorphism (`AlgebraicGeometry.Space.epi_toPullbackIdealImage`), the
ideal being the sheaf of sections lying locally in the pointwise image.  So finite type is
inherited from `g^*𝓘`, which is of finite type by Stacks 03DO, and the cokernel of the inclusion
of the ideal is the cokernel of `g^*𝓘 ⟶ 𝒪_X`.

The zero locus is computed through supports.  The support of `𝒪_X / ℐ` is `|V(ℐ)|` for every
sheaf of ideals: over a chart on which `ℐ` is the unit ideal every section of the quotient is
locally the image of a section of `ℐ`, hence zero; conversely, at a point off the support the
quotient vanishes on an étale neighbourhood
(`AlgebraicGeometry.Space.exists_zero_neighborhood_of_isFiniteTypeOnSite`, the quotient being a
quotient of `𝒪_X`), so the unit section dies in the quotient there and lies in `ℐ`
(`AlgebraicGeometry.Space.cokernel_π_app_eq_zero_iff`).  The zero locus of the inverse-image
ideal is then the support of `g^*(𝒪_{X'} / 𝓘)`, which is the inverse image of the support of
`𝒪_{X'} / 𝓘` by Stacks 07TZ (`AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq`); that
needs `𝒪_{X'} / 𝓘` quasi-coherent and of finite type, which is why `𝓘` is assumed
quasi-coherent (finite type of the quotient is automatic).

The second `CategoryTheory.Abelian` instance
`DCAG.Cohomology.SiteModules.moduleSheavesAbelian` on sheaves of modules is switched off in
this file: with it in scope the cokernels below are stuck at an undetermined universe.

## References

* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
* [Stacks Project, Tag 0GV2](https://stacks.math.columbia.edu/tag/0GV2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The zero locus of a sheaf of ideals is the support of the quotient -/

/-- **The support of `𝒪_X / ℐ` is the zero locus of `ℐ`**, for an arbitrary sheaf of ideals
`ℐ ⊆ 𝒪_X` on an algebraic space.

Off the zero locus the quotient vanishes over a chart on which `ℐ` is the unit ideal, the
inclusion `ℐ ⊆ 𝒪_X` being surjective there
(`AlgebraicGeometry.Space.supportOfSheaf_cokernel_subset_idealZeroLocus_of_surjective`).  Off the
support, the
quotient — a quotient of `𝒪_X`, hence of finite type — vanishes over an étale neighbourhood of a
geometric point over the given point, so the unit section of `𝒪_X` dies in the quotient there,
that is, lies in `ℐ`, and `ℐ` is the unit ideal on that neighbourhood. -/
theorem supportOfSheaf_cokernel_ι_eq_idealZeroLocus (X : AlgebraicSpaces B S hS)
    (I : (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O))).Submodule) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj
          (cokernel I.ι)) =
      idealZeroLocus B S hS X I := by
  refine Set.Subset.antisymm
    (supportOfSheaf_cokernel_subset_idealZeroLocus_of_surjective B S hS X I I.ι fun W hW s =>
      ⟨⟨s, hW.ge Submodule.mem_top⟩, rfl⟩) fun x hx => ?_
  by_contra hxs
  obtain ⟨p, hpx⟩ := exists_geometricRepresentative B S hS X.1 x
  have hpzero : Subsingleton (stalkSet p
      (((SheafOfModules.toSheaf _).obj (cokernel I.ι)).obj ⋙ forget AddCommGrpCat)) := by
    by_contra h
    exact hxs ⟨p, hpx, h⟩
  obtain ⟨U, hU⟩ := @exists_zero_neighborhood_of_isFiniteTypeOnSite B S hS X.1 X.2 _ _
    (isFiniteTypeOnSite_unit_structureRingSheaf B S hS X) (cokernel.π I.ι)
    (DCAG.SheafOfModules.EpiMono.isLocallySurjective_of_epi (cokernel.π I.ι)) p hpzero
  have hsub := hU U.chart (𝟙 _)
  have h1 : SheafOfModules.unitOf (1 : ToType ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj (op U.chart))) ∈ I.obj (op U.chart) :=
    (cokernel_π_app_eq_zero_iff B S hS X.1 X.2 I (op U.chart) _).1 (@Subsingleton.elim _ hsub _ _)
  have htop : I.obj (op U.chart) = ⊤ := by
    refine eq_top_iff.2 fun s _ ↦ ?_
    have h3 := Submodule.smul_mem (I.obj (op U.chart)) (SheafOfModules.unitVal s) h1
    rwa [show SheafOfModules.unitVal s • SheafOfModules.unitOf
        (1 : ToType ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj (op U.chart))) = s from
      mul_one (SheafOfModules.unitVal s)] at h3
  exact (mem_idealZeroLocus_iff B S hS X I x).1 hx U.chart htop
    ⟨(neighborhoodPoint B S hS X.1 U).image, (neighborhoodPoint_image B S hS X.1 U).trans hpx⟩

end AlgebraicGeometry.Space

end
