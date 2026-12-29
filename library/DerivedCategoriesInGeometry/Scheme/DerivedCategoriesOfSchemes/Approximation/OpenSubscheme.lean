/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/Approximation/OpenSubscheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Defs
public import Preliminaries.CohomologyOfSheaves.DerivedRestrict
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.Tags.StacksAttribute

/-!
# Approximation by perfect complexes extends from an open subscheme

Let `X` be a scheme, `T ⊆ X` a closed subset contained in an open subscheme `U`, and `E` an
object of the derived category of `𝒪_X`-modules whose cohomology vanishes off `T` in every
degree at least `m`. If approximation by perfect complexes holds for the restriction of `E` to
`U`, relative to the preimage of `T` and the same degree `m`, then it holds for `E` itself.

The approximating object is the extension by zero `j_! P` of an approximation `P ⟶ E|_U` on the
open subscheme, and the map to `E` is the extension by zero of that approximation followed by
the derived counit of `j_! ⊣ j^*`.

## Main results

* `CategoryTheory.Functor.epi_homologyFunctor_map_mapDerivedCategory_map_iff`: an exact functor
  preserves cohomology epimorphisms of derived objects.

## Implementation notes

The open subscheme is the scheme associated to an open subset of `X`, and the closed subset it
carries is the preimage of `T`. Only closedness of `T` is needed from the source's triple;
quasi-compactness of its complement and quasi-coherence of `E` play no role in this extension
step. Support is expressed, as in `AlgebraicGeometry.CohomologySupportedOn`, by vanishing of
the cohomology stalks off `T`.

Two functors between the module categories of `X` and of `U` occur under a second spelling,
and both spellings are definitionally equal to the ones already in the library:
`AlgebraicGeometry.RingedSpace.restrictModules X.toRingedSpace U` is
`ExtensionByZeroModules.jStar U X.ringCatSheaf`, and
`ExtensionByZeroModules.jPush U X.ringCatSheaf` is
`RingedSpaceModuleAdjunction.modulePushforward (X.toRingedSpace.ofRestrict U.isOpenEmbedding)`.
Exactness and additivity of `j_!` and `j^*` are global instances, so the proof takes them from
instance search rather than from the existential form of Stacks 08BT.

The derived pushforward `Rj` and its comparison `αj` are the total right derived functor of
`j_*` on the homotopy category; the K-injective resolutions that make it exist come from
Stacks 079P. Both Stacks 08DP and Stacks 08DF take `Rj` and `αj` as arguments together with
the right-derived-functor datum, and that datum is passed explicitly rather than left to
instance search, because its statement mentions the structure sheaf of the open subscheme under
a second spelling which instance search does not see through.

The section "Derived functors of natural transformations" is abstract category theory, stated
over arbitrary abelian categories with derived categories. That is not only tidier: elaborated
against the module categories of a scheme the same terms cost many times the default heartbeat
budget, because every unification unfolds the scheme vocabulary.

## References

* [Stacks Project, Tag 08EP](https://stacks.math.columbia.edu/tag/08EP)
* [Stacks Project, Tag 08EM](https://stacks.math.columbia.edu/tag/08EM)
* [Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
* [Stacks Project, Tag 08DP](https://stacks.math.columbia.edu/tag/08DP)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology DCAG.Cohomology.ClosedSupportPerfect

/-! ### Derived functors of natural transformations -/

namespace CategoryTheory

universe v₁ v₂ u₁ u₂ w₁ w₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- **An exact functor preserves cohomology epimorphisms of derived objects.** The companion of
`CategoryTheory.Functor.isIso_homologyFunctor_map_mapDerivedCategory_map_iff` for epimorphisms,
and proved the same way, by transporting along
`CategoryTheory.Functor.mapDerivedCategoryHomologyIso`. -/
theorem Functor.epi_homologyFunctor_map_mapDerivedCategory_map_iff
    [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : DerivedCategory C} (f : K ⟶ L) (n : ℤ) :
    Epi ((DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategory.map f)) ↔
      Epi (F.map ((DerivedCategory.homologyFunctor C n).map f)) :=
  DCAG.PseudoCoherence.DerivedCharacterization.epi_map_iff_of_natIso
    (F.mapDerivedCategoryHomologyIso n) f

/-- An exact functor carries a cohomology isomorphism of derived objects to one: the direction
of `CategoryTheory.Functor.isIso_homologyFunctor_map_mapDerivedCategory_map_iff` that is used
as a transport, stated so that a caller need not supply the hypothesis as an instance. -/
theorem Functor.isIso_homologyFunctor_map_mapDerivedCategory_map
    [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : DerivedCategory C} (f : K ⟶ L) (n : ℤ)
    (hf : IsIso ((DerivedCategory.homologyFunctor C n).map f)) :
    IsIso ((DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategory.map f)) :=
  (F.isIso_homologyFunctor_map_mapDerivedCategory_map_iff f n).mpr inferInstance

/-- An exact functor carries a cohomology epimorphism of derived objects to one: the transport
direction of `CategoryTheory.Functor.epi_homologyFunctor_map_mapDerivedCategory_map_iff`. -/
theorem Functor.epi_homologyFunctor_map_mapDerivedCategory_map
    [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K L : DerivedCategory C} (f : K ⟶ L) (n : ℤ)
    (hf : Epi ((DerivedCategory.homologyFunctor C n).map f)) :
    Epi ((DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategory.map f)) :=
  (F.epi_homologyFunctor_map_mapDerivedCategory_map_iff f n).mpr inferInstance

end CategoryTheory

end
