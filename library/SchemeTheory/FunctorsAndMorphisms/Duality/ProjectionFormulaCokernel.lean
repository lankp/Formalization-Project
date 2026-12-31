/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaFree

/-!
# The projection formula and finite colimits

Let `h : T ⟶ S` be a morphism of schemes and `G` a sheaf of `𝒪_T`-modules.

## Main results

* `CategoryTheory.NatTrans.isIso_app_of_isColimit_mapCocone`: if a natural transformation is an
  isomorphism at the objects of a diagram, then it is one at a colimit that both functors preserve.
* `DCAG.AlgebraicGeometry.ProjectionFormula.preservesFiniteColimits_tensorPushforwardFunctor`: the
  functor `H ↦ h_*G ⊗ H` preserves finite colimits.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
* [Stacks Project, Tag 05NB](https://stacks.math.columbia.edu/tag/05NB)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped CategoryTheory.Prod

namespace CategoryTheory.NatTrans

variable {C : Type*} [Category C] {D : Type*} [Category D] {F G : C ⥤ D}

/-- If a natural transformation is an isomorphism at the objects of a diagram, then it is one at a
colimit that both functors preserve. -/
lemma isIso_app_of_isColimit_mapCocone {J : Type*} [Category J] {Z : J ⥤ C} (τ : F ⟶ G)
    (c : Cocone Z) (hF : IsColimit (F.mapCocone c)) (hG : IsColimit (G.mapCocone c))
    (h : ∀ j, IsIso (τ.app (Z.obj j))) : IsIso (τ.app c.pt) := by
  let e : Z ⋙ F ≅ Z ⋙ G :=
    NatIso.ofComponents (fun j ↦ asIso (τ.app (Z.obj j))) fun _ ↦ τ.naturality _
  have heq : τ.app c.pt = (hF.coconePointsIsoOfNatIso hG e).hom := by
    refine hF.hom_ext fun j ↦ ?_
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact τ.naturality (c.ι.app j)
  rw [heq]
  infer_instance

end CategoryTheory.NatTrans

namespace DCAG.AlgebraicGeometry.ProjectionFormula

open RingedSpaceModuleAdjunction DCAG.SheafOfModules.TensorColimits

universe u

variable {T S : Scheme.{u}} (h : T ⟶ S)

/-- The functor `H ↦ h_*G ⊗ H` preserves finite colimits. -/
lemma preservesFiniteColimits_tensorPushforwardFunctor
    (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)) :
    PreservesFiniteColimits (tensorPushforwardFunctor h G) := by
  have hsize : PreservesColimitsOfSize.{0, u} (tensorPushforwardFunctor h G) :=
    tensorLeft_preservesColimits (Opens.grothendieckTopology S.carrier) S.toRingedSpace.sheaf
      ((modulePushforward h.toLRSHom.toShHom).obj G)
  exact PreservesColimitsOfSize.preservesFiniteColimits _

/-- The functor `H ↦ h_*G ⊗ H` carries a colimit cocone of a finite diagram to a colimit cocone. -/
def isColimitMapCoconeTensorPushforwardFunctorFinite
    (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace)) {J : Type} [SmallCategory J]
    [FinCategory J] {Z : J ⥤ SheafOfModules.{u} (structureSheafRing S.toRingedSpace)} {c : Cocone Z}
    (hc : IsColimit c) : IsColimit ((tensorPushforwardFunctor h G).mapCocone c) :=
  (((preservesFiniteColimits_tensorPushforwardFunctor h G).preservesFiniteColimits
    J).preservesColimit.preserves hc).some

/-- If the map of the projection formula is an isomorphism for `H`, then it is one for every module
isomorphic to `H`. -/
lemma isIso_projectionFormulaMap_of_iso
    (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace))
    {H H' : SheafOfModules.{u} (structureSheafRing S.toRingedSpace)} (e : H ≅ H')
    (hH : IsIso (projectionFormulaMap h G H)) : IsIso (projectionFormulaMap h G H') :=
  (NatTrans.isIso_app_iff_of_iso (projectionFormulaNatTrans h G) e).1 hH

end DCAG.AlgebraicGeometry.ProjectionFormula
