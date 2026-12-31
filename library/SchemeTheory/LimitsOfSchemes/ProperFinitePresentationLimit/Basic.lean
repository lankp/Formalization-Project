/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperFinitePresentationLimit/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import SchemeTheory.LimitsOfSchemes.IdealSheafFiniteType.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeClosedInFinitePresentation.Basic

/-!
# The finite-presentation closed enlargements of a closed subscheme, over a base

For a closed immersion `X ⟶ Y`, the inverse system of the closed subschemes of finite presentation
of `Y` containing `X`, as a diagram of schemes over a base `S` of `Y`.

## Main definitions

* `AlgebraicGeometry.properStageDiagram`: the inverse system.
* `AlgebraicGeometry.properStageStructure`: its structure morphisms to `S`.
* `AlgebraicGeometry.properStageCone`: the projections from `X`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DCAG.Flatness

universe u

namespace AlgebraicGeometry

variable {X Y S : Scheme.{u}}

/-- The inverse system of the closed subschemes of `Y` of finite presentation over `Y` that contain
`X`, for a closed immersion `j : X ⟶ Y`. -/
abbrev properStageDiagram (j : X ⟶ Y) [IsClosedImmersion j] :
    (FinitePresentationSubscheme j.ker)ᵒᵖ ⥤ Scheme.{u} :=
  subschemeDiagram j.ker ⋙ Over.forget Y

/-- The structure morphisms of `AlgebraicGeometry.properStageDiagram` over a base `S` of `Y`. -/
def properStageStructure (j : X ⟶ Y) [IsClosedImmersion j] (p : Y ⟶ S) :
    properStageDiagram j ⟶ (Functor.const (FinitePresentationSubscheme j.ker)ᵒᵖ).obj S where
  app i := ((subschemeDiagram j.ker).obj i).hom ≫ p
  naturality i i' g := by
    dsimp only [Functor.comp_map, Functor.const_obj_map, Functor.const_obj_obj, Over.forget_map]
    rw [Category.comp_id, ← Category.assoc, Over.w ((subschemeDiagram j.ker).map g)]

/-- The projections from `X` to the stages of `AlgebraicGeometry.properStageDiagram`. -/
abbrev properStageCone (j : X ⟶ Y) [IsClosedImmersion j] :
    (Functor.const (FinitePresentationSubscheme j.ker)ᵒᵖ).obj X ⟶ properStageDiagram j :=
  ((Over.forget Y).mapCone (finitePresentationCone j (le_refl j.ker))).π

/-- `X` is the limit of its finite-presentation closed enlargements inside `Y`. -/
def isLimitProperStageCone (j : X ⟶ Y) [IsClosedImmersion j] [CompactSpace Y]
    [QuasiSeparatedSpace Y] : IsLimit (Cone.mk X (properStageCone j)) :=
  haveI := isCofiltered_finitePresentationSubscheme_op j.ker
  isLimitOfPreserves (Over.forget Y) (isLimitFinitePresentationConeOfQcqs j)

/-- A projection `X ⟶ X_i` followed by the closed immersion `X_i ⟶ Y` is `j`. -/
private theorem properStageCone_app_comp_hom (j : X ⟶ Y) [IsClosedImmersion j]
    (i : (FinitePresentationSubscheme j.ker)ᵒᵖ) :
    (properStageCone j).app i ≫ ((subschemeDiagram j.ker).obj i).hom = j :=
  Over.w ((finitePresentationCone j (le_refl j.ker)).π.app i)

/-- Every projection `X ⟶ X_i` is a closed immersion. -/
theorem isClosedImmersion_properStageCone_app (j : X ⟶ Y) [IsClosedImmersion j]
    (i : (FinitePresentationSubscheme j.ker)ᵒᵖ) :
    IsClosedImmersion ((properStageCone j).app i) := by
  have h2 : IsClosedImmersion ((properStageCone j).app i ≫
      ((subschemeDiagram j.ker).obj i).hom) := by
    rw [properStageCone_app_comp_hom]; infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ ((subschemeDiagram j.ker).obj i).hom

/-- Every stage is of finite presentation over `S` if `Y` is. -/
theorem finitePresentation_properStageStructure_app (j : X ⟶ Y) [IsClosedImmersion j] (p : Y ⟶ S)
    (hp : FinitePresentation p) (i : (FinitePresentationSubscheme j.ker)ᵒᵖ) :
    FinitePresentation ((properStageStructure j p).app i) :=
  (finitePresentation_subschemeDiagram_obj j.ker i).comp hp

/-- `AlgebraicGeometry.properStageCone` is a cone over `S`. -/
theorem properStageCone_comp_properStageStructure (j : X ⟶ Y) [IsClosedImmersion j] (p : Y ⟶ S) :
    properStageCone j ≫ properStageStructure j p =
      (Functor.const (FinitePresentationSubscheme j.ker)ᵒᵖ).map (j ≫ p) := by
  ext i
  change (properStageCone j).app i ≫ ((subschemeDiagram j.ker).obj i).hom ≫ p = j ≫ p
  rw [← Category.assoc, properStageCone_app_comp_hom]

end AlgebraicGeometry
