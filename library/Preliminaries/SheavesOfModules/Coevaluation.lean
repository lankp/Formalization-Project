/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocallyFiniteFreeSummand/Coevaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.SheavesOfModules.TensorDualEndomorphism

/-!
# Coevaluation of a finite locally free module

## Main definitions

* `DCAG.SheafOfModules.OnSpace.identityEndomorphism`: the identity of `F` as a morphism from `𝒪` to
  the internal Hom of `F` with itself.
* `DCAG.SheafOfModules.OnSpace.coevaluation`: the coevaluation `𝒪 ⟶ F ⊗ F^∨`.

## Main results

* `DCAG.SheafOfModules.OnSpace.identityEndomorphism_apply_one`: the value of `identityEndomorphism`
  at `1` is the identity.
* `DCAG.SheafOfModules.OnSpace.coevaluation_comp_tensorDualToEndomorphism`: the image of the
  coevaluation in the endomorphisms of `F` is the identity.
* `DCAG.SheafOfModules.OnSpace.coevaluation_apply_eq_sum_of_retract`: if `F|_U` is a direct summand
  of `𝒪_U^n`, then the coevaluation over `U` is the sum of the `e_j ⊗ f_j`.

## References

* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct

universe u

namespace DCAG.SheafOfModules.OnSpace

open DCAG.SheafOfModules.TensorStalkRingedSpace

attribute [local implicit_reducible] restrFun ORestr PresheafOfModules.pushforward
  PresheafOfModules.pushforward₀ ModuleCat.restrictScalars internalHom

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

/-- The identity of `F` as a morphism from `𝒪` to the internal Hom of `F` with itself. -/
noncomputable def identityEndomorphism
    (F : SheafOfModules.{u} (structureSheafRing X)) :
    SheafOfModules.unit (structureSheafRing X) ⟶ sheafHom X F F :=
  (sheafHom X F F).unitHomEquiv.symm
    (PresheafOfModules.sectionsMk
      (fun U ↦ 𝟙 ((restrFun X.presheaf U.unop).obj F.val))
      (by
        intro U V f
        change homRestr X.presheaf F.val F.val f.unop (𝟙 _) = 𝟙 _
        simp [homRestr]))

/-- The value of `identityEndomorphism` at `1` is the identity. -/
theorem identityEndomorphism_apply_one
    (F : SheafOfModules.{u} (structureSheafRing X))
    (U : (Opens X.carrier)ᵒᵖ) :
    ((identityEndomorphism X F).val.app U).hom (1 : X.presheaf.obj U) =
      𝟙 ((restrFun X.presheaf U.unop).obj F.val) :=
  congrArg (fun s : (sheafHom X F F).sections ↦ s.val U)
    ((sheafHom X F F).unitHomEquiv.apply_symm_apply _)

/-- The coevaluation `𝒪 ⟶ F ⊗ F^∨`. -/
@[stacks 0FNV "coevaluation"]
noncomputable def coevaluation
    (F : SheafOfModules.{u} (structureSheafRing X))
    (hF : IsLocallyFiniteFreeSummand X F) :
    SheafOfModules.unit (structureSheafRing X) ⟶
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F)).obj
        ((dualSheaf X F))) :=
  identityEndomorphism X F ≫ @inv _ _ _ _ (tensorDualToEndomorphism X F)
    (tensorDualToEndomorphism_isIso X F hF)

/-- The image of the coevaluation in the endomorphisms of `F` is the identity. -/
@[stacks 0FNV "coevaluation"]
theorem coevaluation_comp_tensorDualToEndomorphism
    (F : SheafOfModules.{u} (structureSheafRing X))
    (hF : IsLocallyFiniteFreeSummand X F) :
    coevaluation X F hF ≫ tensorDualToEndomorphism X F = identityEndomorphism X F := by
  have hI := tensorDualToEndomorphism_isIso X F hF
  change (identityEndomorphism X F ≫ @inv _ _ _ _ (tensorDualToEndomorphism X F) hI) ≫
    tensorDualToEndomorphism X F = _
  exact (Category.assoc _ _ _).trans ((congrArg (identityEndomorphism X F ≫ ·)
    (@IsIso.inv_hom_id _ _ _ _ _ hI)).trans (Category.comp_id _))

/-- If `F|_U` is a direct summand of `𝒪_U^n`, then the coevaluation over `U` is the sum of the `e_j
⊗ f_j`. -/
@[stacks 0FNV "coevaluation"]
theorem coevaluation_apply_eq_sum_of_retract
    (F : SheafOfModules.{u} (structureSheafRing X))
    (hF : IsLocallyFiniteFreeSummand X F) (U : Opens X.carrier) (n : ℕ)
    (i : F.over U ⟶
      SheafOfModules.free (R := (structureSheafRing X).over U) (ULift.{u} (Fin n)))
    (p : SheafOfModules.free (R := (structureSheafRing X).over U)
      (ULift.{u} (Fin n)) ⟶ F.over U) (hip : i ≫ p = 𝟙 _) :
    ((coevaluation X F hF).val.app (op U)).hom (1 : X.presheaf.obj (op U)) =
      ∑ j : Fin n, toTensorSheafSection X F (dualSheaf X F) (op U)
        (splittingBasisSection X F U n p j ⊗ₜ[X.presheaf.obj (op U)]
          splittingDualSection X F U n i j) := by
  have hval : Mono (tensorDualToEndomorphism X F).val :=
    @IsIso.mono_of_iso _ _ _ _ _ ((SheafOfModules.forget (structureSheafRing X)).mapIso
      (@asIso _ _ _ _ (tensorDualToEndomorphism X F)
        (tensorDualToEndomorphism_isIso X F hF))).isIso_hom
  apply PresheafOfModules.injective_of_mono (tensorDualToEndomorphism X F).val (op U)
  refine (congrArg (fun q : SheafOfModules.unit (structureSheafRing X) ⟶ sheafHom X F F ↦
    (q.val.app (op U)).hom (1 : X.presheaf.obj (op U)))
      (coevaluation_comp_tensorDualToEndomorphism X F hF)).trans
        ((identityEndomorphism_apply_one X F (op U)).trans ?_)
  refine Eq.trans ?_ (map_sum ((tensorDualToEndomorphism X F).val.app (op U)).hom
    (fun j : Fin n ↦ toTensorSheafSection X F (dualSheaf X F) (op U)
      (splittingBasisSection X F U n p j ⊗ₜ[X.presheaf.obj (op U)]
        splittingDualSection X F U n i j)) Finset.univ).symm
  refine PresheafOfModules.hom_ext fun V ↦ ?_
  ext g
  refine Eq.trans ?_ (sheafHom_sum_apply X F F U Finset.univ
    (fun j : Fin n ↦ ((tensorDualToEndomorphism X F).val.app (op U)).hom
      (toTensorSheafSection X F (dualSheaf X F) (op U)
        (splittingBasisSection X F U n p j ⊗ₜ[X.presheaf.obj (op U)]
          splittingDualSection X F U n i j))) V g).symm
  refine Eq.trans ?_ (Finset.sum_congr rfl fun j _ ↦
    (tensorDualToEndomorphism_tmul_apply X F U (splittingBasisSection X F U n p j)
      (splittingDualSection X F U n i j) V g).symm)
  exact (splitting_dualBasis X F U n i p hip V g).symm

end DCAG.SheafOfModules.OnSpace
