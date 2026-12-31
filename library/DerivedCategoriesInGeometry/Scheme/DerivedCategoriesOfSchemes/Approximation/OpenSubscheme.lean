/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/Approximation/OpenSubscheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Defs
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# Exact functors preserve isomorphisms and epimorphisms on cohomology

Let `F : C ⥤ D` be an exact functor of abelian categories and `f` a morphism of `D(C)`. If `H^n(f)`
is an isomorphism or an epimorphism, then so is `H^n(F(f))`.

## Main results

* `CategoryTheory.Functor.epi_homologyFunctor_map_mapDerivedCategory_map_iff`: `H^n(F(f))` is an
  epimorphism if and only if `F(H^n(f))` is.
* `CategoryTheory.Functor.isIso_homologyFunctor_map_mapDerivedCategory_map`,
  `CategoryTheory.Functor.epi_homologyFunctor_map_mapDerivedCategory_map`: `F` preserves
  isomorphisms and epimorphisms on `H^n`.
-/

@[expose] public section

open CategoryTheory.Limits

namespace CategoryTheory

universe v₁ v₂ u₁ u₂ w₁ w₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- For an exact functor `F` the map `H^n(F(f))` is an epimorphism if and only if `F(H^n(f))` is. -/
theorem Functor.epi_homologyFunctor_map_mapDerivedCategory_map_iff
    [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : DerivedCategory C} (f : K ⟶ L) (n : ℤ) :
    Epi ((DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategory.map f)) ↔
      Epi (F.map ((DerivedCategory.homologyFunctor C n).map f)) :=
  NatIso.epi_map_iff (F.mapDerivedCategoryHomologyIso n) f

/-- If `H^n(f)` is an isomorphism, then so is `H^n(F(f))` for an exact functor `F`. -/
theorem Functor.isIso_homologyFunctor_map_mapDerivedCategory_map
    [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : DerivedCategory C} (f : K ⟶ L) (n : ℤ)
    (hf : IsIso ((DerivedCategory.homologyFunctor C n).map f)) :
    IsIso ((DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategory.map f)) :=
  (F.isIso_homologyFunctor_map_mapDerivedCategory_map_iff f n).mpr inferInstance

/-- If `H^n(f)` is an epimorphism, then so is `H^n(F(f))` for an exact functor `F`. -/
theorem Functor.epi_homologyFunctor_map_mapDerivedCategory_map
    [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : DerivedCategory C} (f : K ⟶ L) (n : ℤ)
    (hf : Epi ((DerivedCategory.homologyFunctor C n).map f)) :
    Epi ((DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategory.map f)) :=
  (F.epi_homologyFunctor_map_mapDerivedCategory_map_iff f n).mpr inferInstance

end CategoryTheory

end
