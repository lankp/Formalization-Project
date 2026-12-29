/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PseudoCoherent/AmplitudeFieldPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineChartModelBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedFibreBettiNumbers
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativelyPerfectClosedFibre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PrimeResidueFieldSite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageUniformBound
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentialsSchemeComparison
public import Mathlib.RingTheory.LocalRing.Module
public import Preliminaries.DerivedCategories.PseudoCoherentNakayama
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.DerivedCategories.DerivedCategory.StandardModelScoped
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality

/-!
# The cohomological amplitude of a pseudo-coherent complex is detected at field points

Let `Y` be a quasi-compact algebraic space and `E ∈ D(𝒪_Y)` pseudo-coherent. If the derived
fibre `Ly^*E` lies in `D^{≤ a}` at every field-valued point `y : Spec k ⟶ Y`, then `E` lies in
`D^{≤ a}`. This is the derived Nakayama lemma (Stacks 068V) for algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.isZero_homology_of_isZero_homology_chartModel`: `ε^*((-)~)` reflects
  vanishing of cohomology.

## References

* [Stacks Project, Tag 068V](https://stacks.math.columbia.edu/tag/068V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

open scoped DCAG.StandardDerivedModel

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section ChartModel

private theorem isQuasicoherent_tilde_functor_obj (R : CommRingCat.{u}) (M : ModuleCat.{u} R) :
    ((tilde.functor R).obj M).IsQuasicoherent :=
  inferInstance

private theorem isZero_tilde_functor_obj_iff (R : CommRingCat.{u}) (M : ModuleCat.{u} R) :
    IsZero ((tilde.functor R).obj M) ↔ IsZero M :=
  ⟨fun h => IsZero.of_full_of_faithful_of_isZero (tilde.functor R) _ h,
    fun h => Functor.map_isZero _ h⟩

variable {A : Type u} [CommRing A] (hA : B.Contains (Spec (CommRingCat.of A)))
  (g : B.obj hA ⟶ B.obj hS)

/-- The cohomology of the chart model `ε^*(P~)` is `ε^*` of the sheaf associated with the
cohomology of `P`. -/
def homologyChartModelIso (P : CochainComplex (ModuleCat.{u} A) ℤ) (i : ℤ) :
    (DerivedCategory.homologyFunctor _ i).obj
      ((representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
        ((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
          (Iso.refl ((BigFppfOver.toScheme B S hS).obj
            (specFppfOver B S hS hA g))).hom).mapDerivedCategory.obj (DerivedCategory.Q.obj P))) ≅
      (representedAssociatedModule B S hS (specFppfOver B S hS hA g)
        (isAlgebraicSpace_yoneda B S hS _)).obj
        ((tilde.functor (CommRingCat.of A)).obj (P.homology i)) :=
  haveI := AlgebraicGeometry.tilde.preservesFiniteLimits (CommRingCat.of A)
  let G := representedAssociatedModule B S hS (specFppfOver B S hS hA g)
    (isAlgebraicSpace_yoneda B S hS _)
  let eX := chartModelTildeIso B S hS hA g P ≪≫
    ((tilde.functor (CommRingCat.of A)).mapDerivedCategoryFactors.app P).symm
  (DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso G i).app _ ≪≫
    G.mapIso ((DerivedCategory.homologyFunctor _ i).mapIso eX ≪≫
      (DCAG.DerivedCategoryHomology.mapDerivedCategoryHomologyIso
        (tilde.functor (CommRingCat.of A)) i).app _ ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso
        ((DerivedCategory.homologyFunctorFactors _ i).app P))

/-- **`ε^*((-)~)` reflects vanishing of cohomology.** If the `i`-th cohomology sheaf of the chart
model `ε^*(P~)` on `h_{Spec A}` vanishes, then `H^i(P) = 0`. -/
theorem isZero_homology_of_isZero_homology_chartModel (P : CochainComplex (ModuleCat.{u} A) ℤ)
    (i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
        ((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
          (Iso.refl ((BigFppfOver.toScheme B S hS).obj
            (specFppfOver B S hS hA g))).hom).mapDerivedCategory.obj (DerivedCategory.Q.obj P))))) :
    IsZero (P.homology i) :=
  (isZero_tilde_functor_obj_iff _ _).1 <|
    isZero_of_isZero_representedAssociatedModule B S hS (specFppfOver B S hS hA g)
      (isAlgebraicSpace_yoneda B S hS _) _ (isQuasicoherent_tilde_functor_obj _ _)
      (h.of_iso (homologyChartModelIso hA g P i).symm)

end ChartModel

end AlgebraicGeometry.Space

end
