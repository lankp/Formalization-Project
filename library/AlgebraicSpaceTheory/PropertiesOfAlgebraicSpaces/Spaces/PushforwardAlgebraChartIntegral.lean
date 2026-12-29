/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardAlgebraChartIntegral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageChartProjectionRepresentable
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import SchemeTheory.EtaleCohomology.Descent.PropertyC
public import Preliminaries.SetTheory.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartCoverDensity
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangePasting
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Sites.LocallyFullyFaithful
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionChartLocalFullness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallEtalePushforwardFullyFaithful

/-!
# The direct-image algebra of an integral morphism is integral

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` whose structure morphism is
representable.  On an étale scheme chart `V` of `Y` the structure-algebra map
`𝒪_Y(V) ⟶ (f_* 𝒪_X)(V)` of the direct-image algebra is, after the identification
`(f_* 𝒪_X)(V) ≅ Γ(X ×_Y V)` of Stacks 03G8, the map on global sections of the cartesian
projection `X ×_Y V ⟶ V` (`AlgebraicGeometry.Space.fSharp_app_comp_pushforwardAlgebraSectionsIso`).
So a property of ring maps which is invariant under composition with an isomorphism holds for the
structure-algebra map on an affine chart as soon as it holds for the global sections of the
projection.  This file draws the two consequences the source's proof of Stacks 0GUM uses; that the
direct image of an integral morphism is integral is
`AlgebraicGeometry.Space.isIntegral_pushforwardAlgebra_of_isIntegralHom`.

## Main results

* `AlgebraicGeometry.Space.pushforwardAlgebra_algebraMap_eq_comp`: the structure-algebra map of
  `f_* 𝒪_X` on a chart is the global-sections map of the cartesian projection followed by the
  inverse of the identification of Stacks 03G8.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 0GUM](https://stacks.math.columbia.edu/tag/0GUM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- **The structure-algebra map of `f_* 𝒪_X` on an étale chart `V` of `Y`** is the map on global
sections of the cartesian projection `X ×_Y V ⟶ V`, followed by the inverse of the
identification `(f_* 𝒪_X)(V) ≅ Γ(X ×_Y V)` of Stacks 03G8. -/
theorem pushforwardAlgebra_algebraMap_eq_comp (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    ((smallEtaleRingedToposHom B S hS (Over.mk f).hom).fSharp.hom.app (op V)).hom =
      (pushforwardAlgebraSectionsIso B S hS (Over.mk f) hf V).inv.hom.comp
        ((BigFppfOver.toScheme B S hS).map (hf.snd V.1.hom)).appTop.hom :=
  (congrArg CommRingCat.Hom.hom ((Iso.eq_comp_inv _).2
    (fSharp_app_comp_pushforwardAlgebraSectionsIso B S hS (Over.mk f) hf V))).trans
    (CommRingCat.hom_comp _ _)

end AlgebraicGeometry.Space

end
