/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/WeaklyAssociatedLocallyFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.PullbackOpen
public import SchemeTheory.MoreOnFlatness.FiniteTypeII.WeaklyAssociatedPointsFinite
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# Weakly associated points of an open subscheme

## Main results

* `AlgebraicGeometry.schemeWeaklyAssociatedPoints_map_of_isOpenImmersion`: the weakly associated
  points of an open subscheme are weakly associated points of the scheme.
* `AlgebraicGeometry.exists_finite_schemeWeaklyAssociatedPoints_inter_of_isOpenImmersion`: if the
  weakly associated points of a scheme are locally finite, so are those of an open subscheme.

## References

* [Stacks Project, Tag 056L](https://stacks.math.columbia.edu/tag/056L)
-/

@[expose] public section

open CategoryTheory DCAG.Divisors

universe u

namespace AlgebraicGeometry

/-- A weakly associated point of an open subscheme is a weakly associated point of the scheme. -/
theorem schemeWeaklyAssociatedPoints_map_of_isOpenImmersion {X S : Scheme.{u}} (j : X ⟶ S)
    [IsOpenImmersion j] {x : X} (hx : x ∈ schemeWeaklyAssociatedPoints X) :
    j.base x ∈ schemeWeaklyAssociatedPoints S := by
  let e : (Scheme.Modules.pullback j).obj (SheafOfModules.unit S.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf :=
    ((Scheme.Modules.restrictFunctorIsoPullback j).symm.app
      (SheafOfModules.unit S.ringCatSheaf)) ≪≫ Scheme.Modules.restrictUnitIso j
  exact (isWeaklyAssociatedPoint_pullback_iff_of_isOpenImmersion j
    (SheafOfModules.unit S.ringCatSheaf) x).mp ((isWeaklyAssociatedPoint_iff_of_iso e x).mpr hx)

/-- If every point of `S` has an open neighbourhood with finitely many weakly associated points of
`S`, the same holds for every open subscheme of `S`. -/
theorem exists_finite_schemeWeaklyAssociatedPoints_inter_of_isOpenImmersion {X S : Scheme.{u}}
    (j : X ⟶ S) [IsOpenImmersion j]
    (hS : ∀ s : S, ∃ V : S.Opens, s ∈ V ∧
      (schemeWeaklyAssociatedPoints S ∩ (V : Set S)).Finite) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ (schemeWeaklyAssociatedPoints X ∩ (U : Set X)).Finite := by
  obtain ⟨V, hxV, hfin⟩ := hS (j.base x)
  refine ⟨j ⁻¹ᵁ V, hxV, ?_⟩
  exact (hfin.preimage j.isOpenEmbedding.injective.injOn).subset fun y hy =>
    ⟨schemeWeaklyAssociatedPoints_map_of_isOpenImmersion j hy.1, hy.2⟩

end AlgebraicGeometry
