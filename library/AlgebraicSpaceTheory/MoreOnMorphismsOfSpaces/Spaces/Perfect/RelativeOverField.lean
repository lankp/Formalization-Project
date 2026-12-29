/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RelativeOverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkTensorComparison
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.ModulesOnSites.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingFieldSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.Relative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalkRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import Preliminaries.CohomologyOnSites.TorAmplitude.Restriction
public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.SitesAndSheaves.Point.LocalizedPoint
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget

/-!
# Relative perfectness over a field, for algebraic spaces

Let `k` be a field, let `X` be an algebraic space locally of finite presentation over `k`, and
let `f : X ⟶ Spec k`. A bounded pseudo-coherent object of `D(𝒪_X)` is perfect relative to
`Spec k`. Every fibre of `f⁻¹𝒪_{Spec k}` on the small étale site of `X` is a field, and every
sheaf of modules on the inverse-image ringed site and on each of its slices is flat.

## Main results

* `AlgebraicGeometry.Space.isConservativeFamilyOfPoints_etaleSitePointOver`: the localizations of
  the geometric points are a conservative family of points of a slice of the small étale site.

## References

* [Stacks Project, Tag 0DKP](https://stacks.math.columbia.edu/tag/0DKP)
* [Stacks Project, Tag 0DKN](https://stacks.math.columbia.edu/tag/0DKN)
* [Stacks Project, Tag 05VC](https://stacks.math.columbia.edu/tag/05VC)
* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 04H2](https://stacks.math.columbia.edu/tag/04H2)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Tag 08G1](https://stacks.math.columbia.edu/tag/08G1)
-/

@[expose] public noncomputable section

open CategoryTheory

universe w v u d e

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **The localizations of the geometric points are a conservative family of points of a slice
of the small étale site.** -/
theorem isConservativeFamilyOfPoints_etaleSitePointOver
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (V : SmallEtale B S hS F) :
    ObjectProperty.IsConservativeFamilyOfPoints
      (ObjectProperty.ofObj
        (fun ψ : Σ x : GeometricPoint B S hS F,
            (etaleSitePoint B S hS F x hF).fiber.obj V =>
          (etaleSitePoint B S hS F ψ.1 hF).over ψ.2)) := by
  apply ObjectProperty.IsConservativeFamilyOfPoints.mk'
  intro Y T hT
  obtain ⟨Y, g, rfl⟩ := Over.mk_surjective Y
  obtain ⟨T, rfl⟩ := (Sieve.overEquiv (Over.mk g)).symm.surjective T
  rw [GrothendieckTopology.mem_over_iff, OrderIso.apply_symm_apply]
  refine smallEtale_sieve_of_pointwise_covering B S hS F Y T (fun z => ?_)
  obtain ⟨x, p, z', hz⟩ := exists_geo_lift_at_chart_point B S hS F Y z
  have hmem := ObjectProperty.ofObj_apply
    (fun ψ : Σ y : GeometricPoint B S hS F, (etaleSitePoint B S hS F y hF).fiber.obj V =>
      (etaleSitePoint B S hS F ψ.1 hF).over ψ.2)
    ⟨x, (etaleSitePoint B S hS F x hF).fiber.map g p⟩
  obtain ⟨W, h, hh, w, hw⟩ := hT ⟨_, hmem⟩
    ⟨p, (FunctorToTypes.mem_fromOverSubfunctor_iff _ _ _).mpr rfl⟩
  refine ⟨W.left, h.left, (Sieve.overEquiv_symm_iff T h).1 hh,
    (BigFppfOver.toScheme B S hS).map w.val.val z', ?_⟩
  have hm : w.val.val ≫ (SmallEtale.toOver B S hS F).map h.left = p.val :=
    congrArg Subtype.val (congrArg Subtype.val hw)
  rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, hm]
  exact hz

end AlgebraicGeometry.Space

end
