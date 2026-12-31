/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BoundedFibreDescent/GluingPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Scheme.DescentData

/-!
# The gluing isomorphism of a descent datum on fibre products

The gluing isomorphism of a descent datum is an isomorphism `V_i ×_S X_j ≅ X_i ×_S V_j`. Its
composites with the projections are the structure map of `V_i` after the first projection, and the
second projection.

## Main results

* `gluingPullbackIso_hom_fst'`: the gluing isomorphism followed by the first projection of `X_i ×_S
  V_j` is the first projection of `V_i ×_S X_j` followed by the structure map of the `i`-th
  component.
* `gluingPullbackIso_hom_snd`: the transported gluing isomorphism followed by the second projection
  of `X_i ×_S V_j` and the structure map of the `j`-th component is the second projection of `V_i
  ×_S X_j`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.DescentData

variable {ι : Type v} {S : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S}

private lemma gluingPullbackIso_hom_comp (D : DescentData f) (i j : ι) {W : Scheme.{u}}
    (g : pullback (f i) ((D.obj j).hom ≫ f j) ⟶ W) :
    (D.gluingPullbackIso i j).hom ≫ g =
      (Over.prodLeftIsoPullback ((Over.map (f i)).obj (D.obj i)) (Over.mk (f j))).inv ≫
        (D.gluing i j).hom.left.left ≫
          (Over.prodLeftIsoPullback (Over.mk (f i)) ((Over.map (f j)).obj (D.obj j))).hom ≫ g := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Over.forget_map, Category.assoc]

/-- The gluing isomorphism followed by the first projection of `X_i ×_S V_j` is the first projection
of `V_i ×_S X_j` followed by the structure map of the `i`-th component. -/
@[reassoc]
lemma gluingPullbackIso_hom_fst' (D : DescentData f) (i j : ι) :
    (D.gluingPullbackIso i j).hom ≫ pullback.fst (f i) ((D.obj j).hom ≫ f j) =
      pullback.fst ((D.obj i).hom ≫ f i) (f j) ≫ (D.obj i).hom := by
  have h := congrArg (·.left) (D.gluing_hom_fst i j)
  simp only [Over.comp_left] at h
  rw [gluingPullbackIso_hom_comp]
  refine congrArg _ (congrArg _ (Over.prodLeftIsoPullback_hom_fst _ _)) |>.trans ?_
  exact congrArg _ h |>.trans (by simp)

/-- The transported gluing isomorphism followed by the second projection of `X_i ×_S V_j` and the
structure map of the `j`-th component is the second projection of `V_i ×_S X_j`. -/
@[reassoc]
lemma gluingPullbackIso_hom_snd (D : DescentData f) (i j : ι) :
    (D.gluingPullbackIso i j).hom ≫ pullback.snd (f i) ((D.obj j).hom ≫ f j) ≫
        (D.obj j).hom =
      pullback.snd ((D.obj i).hom ≫ f i) (f j) := by
  have h := congrArg (·.left) (D.gluing_hom_snd_structureMap i j)
  simp only [Over.comp_left] at h
  rw [gluingPullbackIso_hom_comp]
  refine congrArg _ (congrArg _ (Over.prodLeftIsoPullback_hom_snd_assoc _ _ _)) |>.trans ?_
  exact congrArg _ h |>.trans (by simp)

end AlgebraicGeometry.DescentData

end
