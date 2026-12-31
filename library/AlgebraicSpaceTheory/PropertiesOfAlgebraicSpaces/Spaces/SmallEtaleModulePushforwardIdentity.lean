/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePushforwardIdentity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleImageData
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Linear maps of sections along an identity

## Main definitions

* `AlgebraicGeometry.Space.moduleHomOfModuleFMapId`: a linear map of sections along the identity of
  `X` as a morphism of modules.

## References

* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- An étale chart of `X` with its identity, as a chart diagram over the identity of `X`. -/
def idChartDiagram (U : SmallEtale B S hS X.1) :
    ChartDiagram B S hS X.1 X.1 (𝟙 X.1) :=
  ⟨U, U, 𝟙 _, by simp⟩

/-- The pullback of functions along the diagram of the identity of a chart is the identity. -/
theorem chartDiagramPullback_idChartDiagram (U : SmallEtale B S hS X.1) :
    chartDiagramPullback B S hS (𝟙 X) (idChartDiagram B S hS X U) = 𝟙 _ := by
  have h : ((BigFppfOver.toScheme B S hS).map (idChartDiagram B S hS X U).g).op = 𝟙 _ := by
    simp [idChartDiagram]
  refine Eq.trans (congrArg
    (fun k ↦ (forget₂ CommRingCat.{u} RingCat.{u}).map (Scheme.Γ.map k)) h) ?_
  refine Eq.trans (congrArg (fun k ↦ (forget₂ CommRingCat.{u} RingCat.{u}).map k)
    (Scheme.Γ.map_id _)) ?_
  exact (forget₂ CommRingCat.{u} RingCat.{u}).map_id _

/-- The pullback along the diagram of the identity of a chart maps a function to itself. -/
theorem chartDiagramPullback_idChartDiagram_apply (U : SmallEtale B S hS X.1)
    (r : ((DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS X.1 X.2).O)).obj.obj (op U)) :
    chartDiagramPullback B S hS (𝟙 X) (idChartDiagram B S hS X U) r = r :=
  ConcreteCategory.congr_hom (chartDiagramPullback_idChartDiagram B S hS X U) r

variable {X}

/-- The morphism of `𝒪_X`-modules that a linear map of sections along the identity of `X` gives. -/
def moduleHomOfModuleFMapId {F G : Modules.{u, u} B S hS X.1 X.2}
    (a : ModuleFMap B S hS (𝟙 X) F G) : G ⟶ F where
  val :=
    { app U := ModuleCat.ofHom
        { toFun := a.app (idChartDiagram B S hS X U.unop)
          map_add' s t := a.map_add (idChartDiagram B S hS X U.unop) s t
          map_smul' r s :=
            (a.map_smul (idChartDiagram B S hS X U.unop) r s).trans
              (congrArg (fun t ↦ t • a.app (idChartDiagram B S hS X U.unop) s)
                (chartDiagramPullback_idChartDiagram_apply B S hS X U.unop r)) }
      naturality {U V} i := by
        refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
        exact a.naturality (idChartDiagram B S hS X U.unop)
          (idChartDiagram B S hS X V.unop) i.unop i.unop (by simp [idChartDiagram]) s }

/-- The value of `moduleHomOfModuleFMapId` at a section over a chart. -/
@[simp]
theorem moduleHomOfModuleFMapId_app {F G : Modules.{u, u} B S hS X.1 X.2}
    (a : ModuleFMap B S hS (𝟙 X) F G) (U : (SmallEtale B S hS X.1)ᵒᵖ) (s : G.val.obj U) :
    (moduleHomOfModuleFMapId B S hS a).val.app U s = a.app (idChartDiagram B S hS X U.unop) s :=
  rfl

end AlgebraicGeometry.Space
