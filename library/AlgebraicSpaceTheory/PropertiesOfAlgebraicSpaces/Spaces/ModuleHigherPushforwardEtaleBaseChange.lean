/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleHigherPushforwardEtaleBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackChartInjectives
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelianEssentiallySmall
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackInjectives
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.HigherPushforwardBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpBaseChange
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal

/-!
# Étale base change of the higher direct images of modules

Let $X' = X ×_Y Y'$ be the base change of a morphism $f : X → Y$ of algebraic spaces along an étale
morphism $g : Y' → Y$, with projection $f' : X' → Y'$. The higher direct images of modules commute
with restriction along $g$: $R^nf'_*(F|_{X'}) ≅ (R^nf_*F)|_{Y'}$.

## Main definitions

* `AlgebraicGeometry.Space.moduleHigherPushforwardEtaleBaseChangeIso`: the isomorphism
  $R^nf'_*(F|_{X'}) ≅ (R^nf_*F)|_{Y'}$.
* `AlgebraicGeometry.Space.moduleHigherPushforwardChartBaseChangeIso`: the isomorphism for a
  representable morphism $f$ and an étale chart of $Y$.

## Main results

* `AlgebraicGeometry.Space.hasInjectiveResolutions_modules`: the $𝒪_X$-modules have injective
  resolutions.
* `AlgebraicGeometry.Space.isPullback_smallBaseChangeChart`: an étale chart $V$ of $Y$ and the
  chart $V ×_Y X$ of $X$ form a Cartesian square.

## References

* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 071Z](https://stacks.math.columbia.edu/tag/071Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

-- The instances of `DCAG.Cohomology.SiteModules` are tried first; their universes do not fit.
attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The $𝒪_W$-modules on the small étale site of an algebraic space $W$ have injective
resolutions. -/
theorem hasInjectiveResolutions_modules (W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hW : IsAlgebraicSpace B S hS W) :
    HasInjectiveResolutions (Modules.{u, u} B S hS W hW) :=
  have := enoughInjectives_modules B S hS W hW
  inferInstance

/-- Let $X' = X ×_Y Y'$ with $g : Y' → Y$ étale, and let $f' : X' → Y'$ be the projection. Then
$R^nf'_*(F|_{X'}) ≅ (R^nf_*F)|_{Y'}$, naturally in the $𝒪_X$-module $F$. -/
@[stacks 03LX "the higher direct images"]
noncomputable def moduleHigherPushforwardEtaleBaseChangeIso {X X' Y Y' : AlgebraicSpaces B S hS}
    (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y) (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (n : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := hasInjectiveResolutions_modules B S hS X'.1 X'.2
    etaleModulePullback B S hS i (isEtale_of_isPullback B S hS f' i g f sq.flip hg) ⋙
        (modulePushforward B S hS f').rightDerived n ≅
      (modulePushforward B S hS f).rightDerived n ⋙ etaleModulePullback B S hS g hg :=
  have hi := isEtale_of_isPullback B S hS f' i g f sq.flip hg
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := hasInjectiveResolutions_modules B S hS X'.1 X'.2
  have := preservesInjectiveObjects_etaleModulePullback B S hS i hi
  have := etaleModulePullback_additive B S hS i hi
  have := etaleModulePullback_additive B S hS g hg
  have := preservesFiniteLimits_etaleModulePullback B S hS i hi
  have := preservesFiniteColimits_etaleModulePullback B S hS i hi
  have := preservesFiniteLimits_etaleModulePullback B S hS g hg
  have := preservesFiniteColimits_etaleModulePullback B S hS g hg
  DCAG.HigherPushforwardBaseChange.rightDerivedBaseChangeIso _ _ _ _
    (modulePushforwardEtaleBaseChangeIso B S hS i f' f g sq hg) n

/-! ### Étale charts -/

variable {X Y : AlgebraicSpaces B S hS}

/-- The projection $V ×_Y X → V$, for a representable morphism $f : X → Y$ and an étale chart $V$ of
$Y$, as a morphism of algebraic spaces. -/
noncomputable def smallBaseChangeChartMap (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    chartSpace B S hS X ((smallBaseChange B S hS f hf).obj V) ⟶ chartSpace B S hS Y V :=
  ObjectProperty.homMk (yoneda.map (hf.snd V.1.hom))

/-- For a representable morphism $f : X → Y$ and an étale chart $V$ of $Y$, the square of the chart
$V ×_Y X$ of $X$, the chart $V$ and $f$ is Cartesian. -/
theorem isPullback_smallBaseChangeChart (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    IsPullback (chartToSpace B S hS X ((smallBaseChange B S hS f hf).obj V))
      (smallBaseChangeChartMap B S hS f hf V) f (chartToSpace B S hS Y V) :=
  IsPullback.of_map_of_faithful (ObjectProperty.ι _) (hf.isPullback V.1.hom)

/-- For a representable morphism $f : X → Y$ and an étale chart $V$ of $Y$, let $U = V ×_Y X$ and
let $f' : U → V$ be the projection. Then $R^nf'_*(F|_U) ≅ (R^nf_*F)|_V$, naturally in the
$𝒪_X$-module $F$. -/
@[stacks 071Z]
noncomputable def moduleHigherPushforwardChartBaseChangeIso (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) (n : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := hasInjectiveResolutions_modules B S hS
      (chartSpace B S hS X ((smallBaseChange B S hS f hf).obj V)).1
      (chartSpace B S hS X ((smallBaseChange B S hS f hf).obj V)).2
    etaleModulePullback B S hS
          (chartToSpace B S hS X ((smallBaseChange B S hS f hf).obj V))
          (isEtale_chartToSpace B S hS X ((smallBaseChange B S hS f hf).obj V)) ⋙
        (modulePushforward B S hS (smallBaseChangeChartMap B S hS f hf V)).rightDerived n ≅
      (modulePushforward B S hS f).rightDerived n ⋙
        etaleModulePullback B S hS (chartToSpace B S hS Y V)
          (isEtale_chartToSpace B S hS Y V) :=
  moduleHigherPushforwardEtaleBaseChangeIso B S hS _ _ f _
    (isPullback_smallBaseChangeChart B S hS f hf V)
    (isEtale_chartToSpace B S hS Y V) n

end AlgebraicGeometry.Space

end
