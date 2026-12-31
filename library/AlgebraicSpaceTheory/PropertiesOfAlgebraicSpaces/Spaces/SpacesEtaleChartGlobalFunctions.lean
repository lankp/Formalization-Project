/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtaleChartGlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcMorphismDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpacePresentedSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureSheaf
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.SmallEtaleRestrictionFinalSections
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange

/-!
# Global functions of an algebraic space on étale charts

The global functions of the algebraic space represented by an object `U` of the big fppf site over a
scheme `S` are those of the scheme of `U`, and pullback of global functions along a morphism of
algebraic spaces is computed on étale charts.

## Main definitions

* `AlgebraicGeometry.Space.globalFunctionsYonedaRingEquiv`: the ring isomorphism between the global
  regular functions of the algebraic space represented by an object `U` of the big fppf site over
  `S` and the ring `Γ(U, 𝒪_U)` of global regular functions of `U` itself.

## Main results

* `AlgebraicGeometry.Space.globalFunctionsMap_val_chart`: pullback of global regular functions along
  a morphism of algebraic spaces, evaluated at an étale chart of the source, is pullback of global
  sections of schemes along any morphism of charts lying over it.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Pullback of global functions on an étale chart -/

/-- Pullback of global regular functions along a morphism `f : V ⟶ U` of algebraic spaces, evaluated
at an étale chart `WV` of `V`, is pullback of global sections of schemes along any morphism `ψ` of
the underlying objects of the big fppf site which lies over `f` as a morphism from `WV` to an étale
chart `WU` of `U`. -/
theorem globalFunctionsMap_val_chart {U V : AlgebraicSpaces B S hS} (f : V ⟶ U)
    (WU : SmallEtale B S hS U.obj) (WV : SmallEtale B S hS V.obj)
    (ψ : (SmallEtale.toOver B S hS V.obj).obj WV ⟶ (SmallEtale.toOver B S hS U.obj).obj WU)
    (hψ : yoneda.map ψ ≫ ((SmallEtale.inclusion B S hS U.obj).obj WU).hom =
      ((SmallEtale.inclusion B S hS V.obj).obj WV).hom ≫ f.hom)
    (s : globalFunctions' B S hS U.obj) :
    (globalFunctionsMap B S hS f s).val (op WV) =
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map ψ).op).hom (s.val (op WU)) := by
  have key : ∀ (Y : AlgebraicSpaces B S hS) (W : SmallEtale B S hS Y.obj)
      (t : globalFunctions' B S hS Y.obj),
      ((globalFunctionsChartEquiv B S hS Y).val t).val
        (op ((SmallEtale.inclusion B S hS Y.obj).obj W)) = t.val (op W) :=
    fun Y W t ↦ congrFun (congrArg Subtype.val ((globalFunctionsChartEquiv B S hS Y).2 t)) (op W)
  let h : (CostructuredArrow.map f.hom).obj ((SmallEtale.inclusion B S hS V.obj).obj WV) ⟶
      (SmallEtale.inclusion B S hS U.obj).obj WU := CostructuredArrow.homMk ψ hψ
  have hcompat : (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map ψ).op).hom
        (((globalFunctionsChartEquiv B S hS U).val s).val
          (op ((SmallEtale.inclusion B S hS U.obj).obj WU))) =
      ((globalFunctionsChartEquiv B S hS U).val s).val
        (op ((CostructuredArrow.map f.hom).obj
          ((SmallEtale.inclusion B S hS V.obj).obj WV))) :=
    ((globalFunctionsChartEquiv B S hS U).val s).property h.op
  rw [← key V WV, globalFunctionsMap_chart]
  change ((globalFunctionsChartEquiv B S hS U).val s).val
    (op ((CostructuredArrow.map f.hom).obj
      ((SmallEtale.inclusion B S hS V.obj).obj WV))) = _
  rw [← hcompat, key U WU s]

/-! ### Global functions on a representable algebraic space -/

/-- The ring of global regular functions on the algebraic space represented by an object `U` of the
big fppf site over `S` is that of the scheme of `U`. -/
def globalFunctionsYonedaRingEquiv (U : BigFppfOver B S hS) :
    globalFunctions' B S hS (yoneda.obj U) ≃+* Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
  { CategoryTheory.Presheaf.sectionsEquivObjOfIsTerminal (isTerminalIdEtaleChart B S hS U)
      (structurePresheaf B S hS (yoneda.obj U) ⋙ forget CommRingCat.{u}) with
    map_mul' := fun _ _ ↦ rfl
    map_add' := fun _ _ ↦ rfl }

end AlgebraicGeometry.Space
