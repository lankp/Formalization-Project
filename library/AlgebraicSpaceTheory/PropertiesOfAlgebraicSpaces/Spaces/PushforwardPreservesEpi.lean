/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardPreservesEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePushforwardBaseChange
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SitesAndSheaves.Topos.PushforwardEquality

/-!
# Étale descent for direct images that preserve epimorphisms

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf site and
let `g : Y' ⟶ Y` be étale and surjective. If the small étale direct image along the base change of
`f`
along `g` preserves epimorphisms of sheaves of sets, then so does the one along `f`. This reduces
Stacks 04C2, part (1), to the case of a scheme as target.

## Main results

* `AlgebraicGeometry.Space.isCoverDense_spacesEtalePostcomp`: spaces-étale postcomposition along `g`
  is cover dense for the spaces-étale topology of `Y`.
* `AlgebraicGeometry.Space.reflectsEpimorphisms_smallToposMorphism_inverseImage`: restriction along
  `g` reflects epimorphisms of sheaves of sets on the small étale topoi.
* `AlgebraicGeometry.Space.smallEtalePushforward_preservesEpimorphisms_of_etaleCover`: the descent.

## References

* [Stacks Project, Tag 04C2](https://stacks.math.columbia.edu/tag/04C2)
* [Stacks Project, Tag 0A4K](https://stacks.math.columbia.edu/tag/0A4K)
* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G0](https://stacks.math.columbia.edu/tag/03G0)
* [Stacks Project, Tag 03ZQ](https://stacks.math.columbia.edu/tag/03ZQ)
* [Stacks Project, Tag 03FU](https://stacks.math.columbia.edu/tag/03FU)
* [Stacks Project, Tag 03MH](https://stacks.math.columbia.edu/tag/03MH)
* [Stacks Project, Tag 04D9](https://stacks.math.columbia.edu/tag/04D9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Cover density of postcomposition along a surjective étale morphism -/

/-- For a surjective étale morphism `g : Y' ⟶ Y` of algebraic spaces, spaces-étale postcomposition
along `g` is cover dense for the spaces-étale topology of `Y`: `U ×_Y Y'` covers `U`. -/
theorem isCoverDense_spacesEtalePostcomp {Y' Y : AlgebraicSpaces B S hS} (g : Y' ⟶ Y)
    (hg : IsEtale B S hS g.hom) (hgs : IsSurjective B S hS g.hom) :
    (spacesEtalePostcomp B S hS g hg).IsCoverDense (SpacesEtale.topology B S hS Y) := by
  refine Functor.isCoverDense_of_generate_singleton_functor_π_mem _ _ fun U ↦ ?_
  have sq : IsPullback (pullback.fst U.1.hom g) (pullback.snd U.1.hom g) U.1.hom g :=
    IsPullback.of_hasPullback U.1.hom g
  have hsnd : IsEtale B S hS (pullback.snd U.1.hom g).hom :=
    isEtale_of_isPullback B S hS (pullback.fst U.1.hom g) (pullback.snd U.1.hom g)
      U.1.hom g sq U.2
  refine ⟨⟨Over.mk (pullback.snd U.1.hom g), hsnd⟩,
    ObjectProperty.homMk (Over.homMk (pullback.fst U.1.hom g) sq.w), ?_⟩
  have hfst : Function.Surjective
      (pointsMap B S hS (Limits.pullback U.1.hom g).1 (pullback.fst U.1.hom g).hom) :=
    surjective_pointsMap_of_isPullback B S hS
      (AlgebraicSpaces.isPullback_hom B S hS sq).flip hgs
  rw [← PreZeroHypercover.presieve₀_singleton.{u + 1}]
  exact Precoverage.generate_mem_toGrothendieck
    ⟨_, rfl, fun x ↦ ⟨default, (hfst x).choose, (hfst x).choose_spec⟩⟩

/-! ### Restriction along a surjective étale morphism reflects epimorphisms -/

/-- The inverse image of the morphism of small étale topoi of a surjective étale morphism
`g : Y' ⟶ Y` reflects epimorphisms of sheaves of sets. -/
theorem reflectsEpimorphisms_smallToposMorphism_inverseImage
    {Y' Y : AlgebraicSpaces B S hS} (g : Y' ⟶ Y) (hg : IsEtale B S hS g.hom)
    (hgs : IsSurjective B S hS g.hom) :
    (smallToposMorphism B S hS g).inverseImage.ReflectsEpimorphisms := by
  have hdense := isCoverDense_spacesEtalePostcomp B S hS g hg hgs
  have hr := sheafPushforwardContinuous_reflectsEpimorphisms_of_isCoverDense
    (spacesEtalePostcomp B S hS g hg) (SpacesEtale.topology B S hS Y')
    (SpacesEtale.topology B S hS Y) (Type (u + 1))
  have h : ((smallEtaleToposEquiv B S hS Y).inverse ⋙
      ((spacesEtalePostcomp B S hS g hg).sheafPushforwardContinuous (Type (u + 1))
        (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS Y) ⋙
      (smallEtaleToposEquiv B S hS Y').functor)).ReflectsEpimorphisms := inferInstance
  exact Functor.ReflectsEpimorphisms.of_iso
    (smallToposMorphismInverseImageConjIso B S hS g hg).symm

/-! ### Descent along an étale covering of the target -/

/-- Let `X'` be the fibre product of `f : X ⟶ Y` and `g : Y' ⟶ Y`, with projection `f' : X' ⟶ Y'`,
where `g` is étale and surjective. If the small étale direct image along `f'` preserves epimorphisms
of sheaves of sets, then so does the small étale direct image along `f`. -/
theorem smallEtalePushforward_preservesEpimorphisms_of_etaleCover
    {X X' Y Y' : AlgebraicSpaces B S hS} (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
    (sq : IsPullback i f' f g) (hg : IsEtale B S hS g.hom) (hgs : IsSurjective B S hS g.hom)
    (hf' : (smallToposMorphism B S hS f').pushforward.PreservesEpimorphisms) :
    (smallToposMorphism B S hS f).pushforward.PreservesEpimorphisms := by
  have hri := reflectsEpimorphisms_smallToposMorphism_inverseImage B S hS g hg hgs
  have hi : (smallToposMorphism B S hS i).inverseImage.PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (smallToposMorphism B S hS i).adj
  have hcomp : ((smallToposMorphism B S hS i).inverseImage ⋙
      (smallToposMorphism B S hS f').pushforward).PreservesEpimorphisms := inferInstance
  have hrhs : ((smallToposMorphism B S hS f).pushforward ⋙
      (smallToposMorphism B S hS g).inverseImage).PreservesEpimorphisms :=
    Functor.PreservesEpimorphisms.of_iso
      (smallEtalePushforwardBaseChangeIso B S hS i f' f g sq hg)
  exact Functor.preservesEpimorphisms_of_preserves_of_reflects
    (smallToposMorphism B S hS f).pushforward (smallToposMorphism B S hS g).inverseImage

end AlgebraicGeometry.Space
