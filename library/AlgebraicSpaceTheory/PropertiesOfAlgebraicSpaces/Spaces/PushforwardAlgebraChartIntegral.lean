/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PushforwardAlgebraChartIntegral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestrictionRan
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleImageData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.EtaleCohomology.Descent.PropertyC
public import SchemeTheory.MoreOnMorphisms.Thickenings

/-!
# The structure map of a direct-image algebra on a chart

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces over a scheme `S`. On an étale chart
`V` of `Y`, the structure map of the algebra `f_*𝒪_X` is the map on global sections of
`X ×_Y V ⟶ V`.

## Main results

* `AlgebraicGeometry.Space.pushforwardAlgebra_algebraMap_eq_comp`: the structure-algebra map of
  `f_* 𝒪_X` on a chart is the global-sections map of the cartesian projection followed by the
  inverse of the identification of Stacks 03G8.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The structure-algebra map of `f_* 𝒪_X` on an étale chart `V` of `Y` is the map on global
sections of the cartesian projection `X ×_Y V ⟶ V`, followed by the inverse of the identification
`(f_* 𝒪_X)(V) ≅ Γ(X ×_Y V)` of Stacks 03G8. -/
theorem pushforwardAlgebra_algebraMap_eq_comp (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    ((smallEtaleRingedToposHom B S hS (Over.mk f).hom).fSharp.hom.app (op V)).hom =
      (pushforwardAlgebraSectionsIso B S hS (Over.mk f) hf V).inv.hom.comp
        ((BigFppfOver.toScheme B S hS).map (hf.snd V.1.hom)).appTop.hom :=
  (congrArg CommRingCat.Hom.hom ((Iso.eq_comp_inv _).2
    (fSharp_app_comp_pushforwardAlgebraSectionsIso B S hS (Over.mk f) hf V))).trans
    (CommRingCat.hom_comp _ _)

end AlgebraicGeometry.Space
