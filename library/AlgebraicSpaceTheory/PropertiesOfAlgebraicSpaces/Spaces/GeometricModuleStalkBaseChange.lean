/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricModuleStalkBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkPullbackEtaleLocalRing
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Composition

/-!
# The geometric stalk of a pullback of modules

Let $f : X → Y$ be a morphism of algebraic spaces, $\bar x$ a geometric point of $X$ and $G$ an
$𝒪_Y$-module. Then $(f^*G)_{\bar x} ≅ 𝒪_{X, \bar x} ⊗_{𝒪_{Y, f(\bar x)}} G_{f(\bar x)}$.

## Main definitions

* `AlgebraicGeometry.Space.geometricModuleStalkPullbackIso`: this isomorphism.

## Main results

* `AlgebraicGeometry.Space.pointStalkRingEquiv_comp_smallEtaleStalkPullbackRingMap`: the map of
  stalks of the structure sheaves is the map of étale local rings
  `AlgebraicGeometry.Space.etaleLocalRingMap`.

## References

* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
* [Stacks Project, Tag 05V5](https://stacks.math.columbia.edu/tag/05V5)
* [Stacks Project, Tag 04NG](https://stacks.math.columbia.edu/tag/04NG)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.StalkPullback

noncomputable section

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (x : GeometricPoint B S hS X.1)

/-- The identification of the stalks of the structure sheaves with the étale local rings sends the
map of stalks at $f(\bar x)$ and $\bar x$ to the map of étale local rings induced by $f$. -/
theorem pointStalkRingEquiv_comp_smallEtaleStalkPullbackRingMap :
    (pointStalkRingEquiv B S hS X x).toRingHom.comp
        (smallEtaleStalkPullbackRingMap B S hS f x) =
      (etaleLocalRingMap X.2 f.hom x).comp
        (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).toRingHom := by
  rw [← smallEtaleStalkPullbackEtaleLocalRingMap_eq]
  exact RingHom.ext fun z ↦ congrArg (fun w ↦ pointStalkRingEquiv B S hS X x
    (smallEtaleStalkPullbackRingMap B S hS f x w))
    ((pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).symm_apply_apply z).symm

variable (G : Modules.{u, u} B S hS Y.1 Y.2)

/-- The stalk at a geometric point $\bar x$ of the pullback $f^*G$ is isomorphic to $𝒪_{X, \bar x}
⊗_{𝒪_{Y, f(\bar x)}} G_{f(\bar x)}$ (Tag 05VQ). -/
@[stacks 05VQ "the base-change formula `(f^*G)_x̄ ≅ 𝒪_{X, x̄} ⊗_{𝒪_{Y, f ∘ x̄}} G_{f ∘ x̄}` for the
geometric stalk of a pullback of modules"]
def geometricModuleStalkPullbackIso :
    geometricModuleStalk B S hS X x ((modulePullback B S hS f).obj G) ≅
      (ModuleCat.extendScalars (etaleLocalRingMap X.2 f.hom x)).obj
        (geometricModuleStalk B S hS Y (geometricPointMap f.hom x) G) :=
  (ModuleCat.extendScalars (pointStalkRingEquiv B S hS X x).toRingHom).mapIso
      (DCAG.moduleStalkLargeIso (etaleSitePoint B S hS X.1 x X.2)
            (smallEtaleRingedTopos B S hS X).O ((modulePullback B S hS f).obj G) ≪≫
          (stalkFunctorIso (smallEtaleRingedToposModulesHom B S hS f)
              (etaleSitePoint B S hS X.1 x X.2)
              (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
              (smallEtaleInverseImageFiberIso B S hS f x)).app G ≪≫
          (ModuleCat.extendScalars (smallEtaleStalkPullbackRingMap B S hS f x)).mapIso
            (DCAG.moduleStalkLargeIso
              (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
              (smallEtaleRingedTopos B S hS Y).O G).symm) ≪≫
    ModuleCat.extendScalarsCompObjIso.{u, u, u + 1, u}
        (smallEtaleStalkPullbackRingMap B S hS f x)
        (pointStalkRingEquiv B S hS X x).toRingHom
        (DCAG.moduleStalkLarge
          (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
          (smallEtaleRingedTopos B S hS Y).O G) ≪≫
    eqToIso (congrArg (fun φ ↦ (ModuleCat.extendScalars φ).obj
        (DCAG.moduleStalkLarge
          (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
          (smallEtaleRingedTopos B S hS Y).O G))
      (pointStalkRingEquiv_comp_smallEtaleStalkPullbackRingMap B S hS f x)) ≪≫
    (ModuleCat.extendScalarsCompObjIso.{u, u + 1, u + 1, u}
        (pointStalkRingEquiv B S hS Y (geometricPointMap f.hom x)).toRingHom
        (etaleLocalRingMap X.2 f.hom x)
        (DCAG.moduleStalkLarge
          (etaleSitePoint B S hS Y.1 (geometricPointMap f.hom x) Y.2)
          (smallEtaleRingedTopos B S hS Y).O G)).symm

end AlgebraicGeometry.Space

end

end
