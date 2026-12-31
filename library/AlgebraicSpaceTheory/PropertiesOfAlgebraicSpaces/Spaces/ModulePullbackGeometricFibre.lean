/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackGeometricFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionEtaleLocalRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkPullbackEtaleLocalRing

/-!
# The geometric fibre of the pullback of a module

## Main definitions

* `AlgebraicGeometry.Space.modulePullbackFiberIso`: for a morphism `f : X ⟶ Y` and a geometric point
  `x` of `X`, the fibre of `f^* G` at `x` is the base change of the fibre of `G` at `f(x)`,
  naturally in `G`.

## Main results

* `AlgebraicGeometry.Space.surjective_smallEtaleStalkPullbackRingMap_of_isClosedImmersion`: for a
  closed immersion the map of stalks of the structure sheaves is surjective.
* `AlgebraicGeometry.Space.isIso_sheafModuleFiber_map_of_isIso_moduleStalkFunctor_map`: the two
  fibre functors of modules detect the same isomorphisms.

## References

* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.StalkPullback

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (x : GeometricPoint B S hS X.1)

/-- For `f : X ⟶ Y` and a geometric point `x` of `X`, the fibre of `f^* G` at `x` is the extension
of scalars of the fibre of `G` at `f(x)`, naturally in the module `G`. -/
def modulePullbackFiberIso :
    modulePullback B S hS f ⋙
        DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
          (smallEtaleRingedTopos B S hS X).O ≅
      DCAG.sheafModuleFiberOfCommRing
          (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
          (smallEtaleRingedTopos B S hS Y).O ⋙
        ModuleCat.extendScalars (smallEtaleStalkPullbackRingMap B S hS f x) :=
  stalkFunctorIso (smallEtaleRingedToposModulesHom B S hS f)
    (etaleSitePoint B S hS X.1 x X.2)
    (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
    (smallEtaleInverseImageFiberIso B S hS f x)

/-- For a closed immersion `f : X ⟶ Y` and a geometric point `x` of `X`, the map from the stalk of
`𝒪_Y` at `f(x)` to that of `𝒪_X` at `x` is surjective. -/
theorem surjective_smallEtaleStalkPullbackRingMap_of_isClosedImmersion
    (hf : IsClosedImmersion B S hS f.hom) :
    Function.Surjective (smallEtaleStalkPullbackRingMap B S hS f x) := by
  intro b
  obtain ⟨a, ha⟩ := surjective_etaleLocalRingMap_of_isClosedImmersion B S hS f hf x
    (pointStalkRingEquiv B S hS X x b)
  refine ⟨(pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).symm a, ?_⟩
  refine (pointStalkRingEquiv B S hS X x).injective ?_
  exact congr($(smallEtaleStalkPullbackEtaleLocalRingMap_eq B S hS f x) a).trans ha

/-- A morphism of `𝒪_X`-modules that is an isomorphism on the fibres over the commutative stalk ring
is one on the fibres over the stalk of the sheaf of rings. -/
theorem isIso_sheafModuleFiber_map_of_isIso_moduleStalkFunctor_map
    {M N : Modules.{u, u} B S hS X.1 X.2} (g : M ⟶ N)
    (hg : IsIso ((DCAG.sheafModuleFiberOfCommRing (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O).map g)) :
    IsIso ((DCAG.sheafModuleFiber (etaleSitePoint B S hS X.1 x X.2)
      (structureRingSheaf B S hS X)).map g) := by
  rw [ConcreteCategory.isIso_iff_bijective] at hg ⊢
  exact hg

end AlgebraicGeometry.Space
