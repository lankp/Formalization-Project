/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FlatMorphisms/PushforwardInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Adjunction
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi
public import Preliminaries.SitesAndSheaves.Sheaf.HasSheafComposeForgetRing
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# The direct image of an injective sheaf of modules along a flat morphism

Let `f` be a flat morphism of ringed topoi. Then the direct image along `f` of an injective sheaf of
modules is injective, since the inverse image is exact and left adjoint to it.

## Main results

* `AlgebraicGeometry.RingedToposHom.pushforwardModules_injective`: this statement.

## References

* [Stacks Project, Tag 0730](https://stacks.math.columbia.edu/tag/0730)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Sheaves.RingedToposModules

universe v u v' u' w

namespace AlgebraicGeometry.RingedToposHom

/-- The direct image of an injective sheaf of modules along a flat morphism of ringed topoi is
injective. -/
@[stacks 0730, sga "4 V 4.9" "clause 3"]
theorem pushforwardModules_injective {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w}}
    [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify X.J AddCommGrpCat.{w}]
    (f : RingedToposHom X Y) (hf : f.IsFlat)
    (I : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) [Injective I] :
    Injective (f.pushforwardModules.obj I) := by
  let F := f.toRingedToposModulesHom.pullbackModules
  have hAdj : F ⊣ f.pushforwardModules := f.pullbackAdjPushforwardModulesViaComparison
  have hExact : exactFunctor
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) F :=
    pullbackModules_exact_of_isFlatMap f hf
  have : PreservesFiniteLimits F := ((exactFunctor_iff F).mp hExact).1
  have : f.pushforwardModules.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms hAdj
  exact Functor.injective_obj _ _

end AlgebraicGeometry.RingedToposHom

end
