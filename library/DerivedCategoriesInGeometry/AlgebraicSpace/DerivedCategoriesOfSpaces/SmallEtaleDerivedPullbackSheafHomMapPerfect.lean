/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SmallEtaleDerivedPullbackSheafHomMapPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleDerivedPullbackSheafHomMapComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleDerivedPullbackSheafHomMapEtale
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOnSites.DerivedTensor.Associativity
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison

/-!
# The map of Stacks 08I3 on algebraic spaces out of a perfect object

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `K ∈ D(𝒪_Y)` perfect and `L ∈ D(𝒪_Y)`. Then
the canonical map of Stacks 08I3,

`Lf^*R𝓗om(K, L) ⟶ R𝓗om(Lf^*K, Lf^*L)`,

is an isomorphism (compare Stacks 08JP).

## Main results

* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_congr`: the map only
  depends on the morphism through its value.
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect`: **the map
  of Stacks 08I3 on algebraic spaces is invertible out of a perfect object.**

## References

* [Stacks Project, Tag 08I3](https://stacks.math.columbia.edu/tag/08I3)
* [Stacks Project, Tag 08JP](https://stacks.math.columbia.edu/tag/08JP)
* [Stacks Project, Tag 08H6](https://stacks.math.columbia.edu/tag/08H6)
* [Stacks Project, Tag 0DKY](https://stacks.math.columbia.edu/tag/0DKY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] hasMapBifunctor_sheafTensor_smallEtaleModel
attribute [local instance 2000] SheafOfModules.instAbelian
attribute [local instance 3000] Abelian.toPreadditive

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- **The map of Stacks 08I3 only depends on the morphism through its value**: for `f = f'`,
the map for `f` at `(K, L)` is invertible exactly when the map for `f'` is. -/
theorem isIso_smallEtaleDerivedPullbackSheafHomMap_congr {f f' : X ⟶ Y} (h : f = f')
    (K L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) :
    IsIso (smallEtaleDerivedPullbackSheafHomMap f K L) ↔
      IsIso (smallEtaleDerivedPullbackSheafHomMap f' K L) := by
  subst h
  rfl

/-- **The map of Stacks 08I3 on algebraic spaces is invertible out of a perfect object.** For a
morphism `f : X ⟶ Y` of algebraic spaces, `K ∈ D(𝒪_Y)` perfect and `L ∈ D(𝒪_Y)`, the canonical
map `Lf^*R𝓗om(K, L) ⟶ R𝓗om(Lf^*K, Lf^*L)` is an isomorphism. -/
theorem isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect (f : X ⟶ Y)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (hK : RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2) K)
    (L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) :
    IsIso (smallEtaleDerivedPullbackSheafHomMap f K L) := by
  refine isIso_of_forall_covering_isIso_smallEtaleDerivedModulePullback_chartToSpace _
    fun U ↦ ?_
  refine ⟨_, generate_exists_chart_over_mem_topology f (fun W ↦ HasStrictlyPerfectModel B S hS
      ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS Y W)).obj K))
    (fun k h ↦ h.chartRestriction k) (exists_hasStrictlyPerfectModel_chart_of_isPerfect K hK) U,
    fun V g ⟨W, q, hq, hW⟩ ↦ ?_⟩
  -- the chart `v : V ⟶ X`, the chart `w : W ⟶ Y` and `q : V ⟶ W` over `f`
  have hv := isEtale_chartToSpace B S hS X V
  have hw := isEtale_chartToSpace B S hS Y W
  have hcomm := chartSpaceMapOver_comp_chartToSpace B S hS f q hq
  -- `c^{v ≫ f}` is invertible: it is `c^{g ≫ w}`
  have hvf : IsIso (smallEtaleDerivedPullbackSheafHomMap (chartToSpace B S hS X V ≫ f) K L) := by
    rw [← isIso_smallEtaleDerivedPullbackSheafHomMap_congr hcomm,
      isIso_smallEtaleDerivedPullbackSheafHomMap_comp_iff]
    have := isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale_of_isPerfect _ hw K hK L
    have := isIso_smallEtaleDerivedPullbackSheafHomMap_of_hasStrictlyPerfectModel
      (chartSpaceMapOver B S hS q) hW
      ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS Y W)).obj L)
    infer_instance
  -- so is `Lv^*(c^f) ≫ c^v`, with `c^v` invertible
  rw [isIso_smallEtaleDerivedPullbackSheafHomMap_comp_iff] at hvf
  have := isIso_smallEtaleDerivedPullbackSheafHomMap_of_isEtale_of_isPerfect _ hv
    ((smallEtaleDerivedModulePullback B S hS f).obj K)
    (isPerfect_smallEtaleDerivedModulePullback f K hK)
    ((smallEtaleDerivedModulePullback B S hS f).obj L)
  exact IsIso.of_isIso_comp_right _
    (smallEtaleDerivedPullbackSheafHomMap (chartToSpace B S hS X V)
      ((smallEtaleDerivedModulePullback B S hS f).obj K)
      ((smallEtaleDerivedModulePullback B S hS f).obj L))

end AlgebraicGeometry.Space

end
