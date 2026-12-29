/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedModulePullbackKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.BottomRankStratum
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PullbackInvertsQuasiIsoOfToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import Preliminaries.CohomologyOnSites.DerivedPullback.KFlatPullbackOfToposHom
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived pullback of modules on algebraic spaces exists and is computed by K-flat complexes

For a morphism `f : X ⟶ Y` of algebraic spaces, `Lf^* : D(𝒪_Y) ⥤ D(𝒪_X)` of Stacks 06YY exists
with no hypothesis on `f`, is triangulated, and is computed by degreewise pullback on K-flat
complexes with flat terms.

## Main results

* `AlgebraicGeometry.Space.hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy_mk`: `Lf^*`
  exists for every morphism of algebraic spaces written as pairs `⟨F, hF⟩`; the general instance
  is `AlgebraicGeometry.Space.hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy`.
* `Lf^*` is a triangulated functor: the base's
  `AlgebraicGeometry.Space.isTriangulated_smallEtaleDerivedModulePullback`, imported here.
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedModulePullbackComparison_app`: the computation
  clause of Stacks 06YY, `Lf^*K = f^*K` for `K` K-flat with flat terms.
* `AlgebraicGeometry.Space.smallEtaleModuleKFlat_of_isStrictlyLE`: a bounded above complex of flat
  modules is in that class.

## Implementation notes

The derived pullback along a morphism of ringed topoi exists with no hypothesis,
`DCAG.Cohomology.DerivedPullbackOfToposHom.hasLeftDerivedFunctor_pullbackOnHomotopy`: the
resolving half is Stacks 06YS at a site whose objects lie above the module universe,
`DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution_ofSize`, which resolves by flat
modules and so needs no smallness of the site; the exactness half is
`DCAG.Cohomology.DerivedPullbackOfToposHom.pullbackInvertsQuasiIso_isKFlat`.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [Stacks Project, Tag 0G7E](https://stacks.math.columbia.edu/tag/0G7E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction (IsKFlat hasResolutions_isKFlat)

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS}

/-- **The derived pullback exists along every morphism of algebraic spaces**, for spaces written
as pairs `⟨F, hF⟩`.  This is `hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy`; it is
stated again so that instance search finds it at objects such as `⟨yoneda.obj U, _⟩`, where the
reducible unfolding of the goal exposes `F` in place of a projection of the space. -/
instance hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy_mk
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}
    {hG : IsAlgebraicSpace B S hS G} (f : (⟨F, hF⟩ : AlgebraicSpaces B S hS) ⟶ ⟨G, hG⟩) :
    (smallEtaleModulePullbackOnHomotopy B S hS f).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS ⟨G, hG⟩) :=
  hasLeftDerivedFunctor_smallEtaleModulePullbackOnHomotopy B S hS f

variable (Y) in
/-- The K-flat complexes of `𝒪_Y`-modules with flat terms, as a property of objects of the
unbounded homotopy category: the class
`DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat` of the small étale ringed
topos of `Y`, on which the derived pullback is computed by degreewise pullback. -/
abbrev smallEtaleModuleKFlat :
    ObjectProperty (HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
      (ComplexShape.up ℤ)) :=
  IsKFlat (Y := smallEtaleRingedTopos B S hS Y)

/-- **Stacks 06YY, the computation, for a morphism of algebraic spaces.**  The canonical
comparison `Lf^*K ⟶ f^*K` is an isomorphism at a K-flat complex `K` of `𝒪_Y`-modules with flat
terms: such a complex computes the derived pullback. -/
theorem isIso_smallEtaleDerivedModulePullbackComparison_app (f : X ⟶ Y)
    (K : HomotopyCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
      (ComplexShape.up ℤ))
    (hK : smallEtaleModuleKFlat B S hS Y K) :
    IsIso ((smallEtaleDerivedModulePullbackComparison B S hS f).app K) :=
  isIso_derivedPullbackComparison_app (smallEtaleRingedToposHom B S hS f)
    (IsKFlat (Y := smallEtaleRingedTopos B S hS Y))
    (hasResolutions_isKFlat (Y := smallEtaleRingedTopos B S hS Y))
    (pullbackInvertsQuasiIso_isKFlat (smallEtaleRingedToposHom B S hS f)) K hK

attribute [local instance] DCAG.SheafOfModules.KFlatResolution.hasTotal_ofSize in
variable (Y) in
/-- **A bounded above complex of flat `𝒪_Y`-modules is K-flat with flat terms** (Stacks 06YQ):
it lies in the class `smallEtaleModuleKFlat`, so it computes the derived pullback. -/
theorem smallEtaleModuleKFlat_of_isStrictlyLE
    (K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ) (n : ℤ)
    [K.IsStrictlyLE n]
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS Y).O) (K.X i)) :
    smallEtaleModuleKFlat B S hS Y ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) :=
  ⟨CochainComplex.KFlatBifunctor.kFlat_of_isStrictlyLE _ K n
    (DCAG.SheafOfModules.KFlatResolution.hF_sheafTensor_ofSize _)
    (DCAG.SheafOfModules.KFlatResolution.hexact_sheafOfModules_ofSize _) fun q ↦
      DCAG.SheafOfModules.KFlatResolution.kFlat_single_of_isFlat_ofSize _ _ (hflat q) q,
    hflat⟩

end AlgebraicGeometry.Space

end
