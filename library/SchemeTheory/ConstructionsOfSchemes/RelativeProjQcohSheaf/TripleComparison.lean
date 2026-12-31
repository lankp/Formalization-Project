/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/TripleComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Basic

/-!
# The maps on sections induced by a quadruple

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  The graded map `ψ`
of a quadruple induces, by adjunction, maps from the sections of `𝒜_{kd}` over an open `U` of `S` to
those of `L^{⊗ k}` over the inverse image of `U`.  They are multiplicative.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.sectionHom`: the maps on sections.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.globalSectionHom`: the maps on global
  sections.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.degreeOneSectionHom`: the sections `ψ(a)`
  of `L`, for `a` a global section of `𝒜_d`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.sectionHom_mul` and
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.globalSectionHom_mul`: the maps are
  multiplicative.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower RingedSpaceModuleAdjunction

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

namespace Twisting

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The inverse image of `S` is `T`. -/
theorem preimage_top (f : T ⟶ S) :
    (opensMap (ringedSpaceHom f)).obj (⊤ : Opens S.toRingedSpace.carrier) = ⊤ :=
  Opens.map_top _

/-- The map that `ψ` induces from the sections of `𝒜_{kd}` over `U` to those of `L^{⊗ k}` over the
inverse image of `U`. -/
def sectionHom (ψ : Twisting f A d L) (k : ℤ) (U : (Opens S.toRingedSpace.carrier)ᵒᵖ) :
    (A.piece (k * d)).val.obj U →+
      ((laurent L).piece k).val.obj ((opensMap (ringedSpaceHom f)).op.obj U) :=
  AddMonoidHom.mk'
    (fun a ↦ (ψ.app k).val.app ((opensMap (ringedSpaceHom f)).op.obj U)
      (pullbackUnit (ringedSpaceHom f) (A.piece (k * d)) U a))
    (fun a b ↦ by
      rw [pullbackUnit_add]
      exact map_add _ _ _)

/-- The value of `sectionHom ψ k U` on `a` is the image under `ψ` of the pullback of `a`. -/
theorem sectionHom_apply (ψ : Twisting f A d L) (k : ℤ)
    (U : (Opens S.toRingedSpace.carrier)ᵒᵖ) (a : (A.piece (k * d)).val.obj U) :
    ψ.sectionHom k U a =
      (ψ.app k).val.app ((opensMap (ringedSpaceHom f)).op.obj U)
        (pullbackUnit (ringedSpaceHom f) (A.piece (k * d)) U a) :=
  rfl

/-- The maps `sectionHom` are multiplicative. -/
theorem sectionHom_mul (ψ : Twisting f A d L) (k l : ℤ)
    (U : (Opens S.toRingedSpace.carrier)ᵒᵖ) (a : (A.piece (k * d)).val.obj U)
    (b : (A.piece (l * d)).val.obj U) :
    ((laurent L).mul k l).app ((opensMap (ringedSpaceHom f)).op.obj U)
        (ψ.sectionHom k U a) (ψ.sectionHom l U b) =
      ψ.sectionHom (k + l) U
        ((eqToHom (congrArg A.piece (by ring : k * d + l * d = (k + l) * d))).val.app U
          ((A.mul (k * d) (l * d)).app U a b)) := by
  have hmul : (ψ.app k ⊗ₘ ψ.app l) ≫ mulHom (laurent L) k l =
      inv (pullbackTensorComparison (ringedSpaceHom f) (A.piece (k * d)) (A.piece (l * d))) ≫
        (pullbackFunctor (ringedSpaceHom f)).map
            (mulHom A (k * d) (l * d) ≫
              eqToHom (congrArg A.piece (by ring : k * d + l * d = (k + l) * d))) ≫
          ψ.app (k + l) :=
    ψ.app_mul k l
  have hcomp := congrArg
    (fun θ : (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (k * d)) ⊗
          (pullbackFunctor (ringedSpaceHom f)).obj (A.piece (l * d)) ⟶
        (laurent L).piece (k + l) ↦
      θ.val.app ((opensMap (ringedSpaceHom f)).op.obj U)
        (tmul T.toRingedSpace ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (k * d)))
          ((pullbackFunctor (ringedSpaceHom f)).obj (A.piece (l * d)))
          ((opensMap (ringedSpaceHom f)).op.obj U)
          (pullbackUnit (ringedSpaceHom f) (A.piece (k * d)) U a)
          (pullbackUnit (ringedSpaceHom f) (A.piece (l * d)) U b)))
    hmul
  rw [SheafOfModules.comp_val_app_apply, SheafOfModules.comp_val_app_apply,
    SheafOfModules.comp_val_app_apply, tensorHom_tmul, mulHom_tmul,
    ← pullbackTensorComparison_pullbackUnit (ringedSpaceHom f) (A.piece (k * d))
      (A.piece (l * d)) U a b,
    inv_val_app_apply, pullbackUnit_naturality, SheafOfModules.comp_val_app_apply,
    mulHom_tmul] at hcomp
  exact hcomp

/-- The map that `ψ` induces from the global sections of `𝒜_{kd}` to those of `L^{⊗ k}`. -/
def globalSectionHom (ψ : Twisting f A d L) (k : ℤ) :
    (A.piece (k * d)).val.obj (op (⊤ : Opens S.toRingedSpace.carrier)) →+
      ((laurent L).piece k).val.obj (op (⊤ : Opens T.toRingedSpace.carrier)) :=
  (((laurent L).piece k).val.restrictₛₗ
      (eqToHom (congrArg op (preimage_top f)) :
        (opensMap (ringedSpaceHom f)).op.obj (op (⊤ : Opens S.toRingedSpace.carrier)) ⟶
          op (⊤ : Opens T.toRingedSpace.carrier))).toAddMonoidHom.comp
    (ψ.sectionHom k (op (⊤ : Opens S.toRingedSpace.carrier)))

/-- The value of `globalSectionHom ψ k` in terms of `sectionHom`. -/
theorem globalSectionHom_apply (ψ : Twisting f A d L) (k : ℤ)
    (a : (A.piece (k * d)).val.obj (op (⊤ : Opens S.toRingedSpace.carrier))) :
    ψ.globalSectionHom k a =
      ((laurent L).piece k).val.map
        (eqToHom (congrArg op (preimage_top f)) :
          (opensMap (ringedSpaceHom f)).op.obj (op (⊤ : Opens S.toRingedSpace.carrier)) ⟶
            op (⊤ : Opens T.toRingedSpace.carrier))
        (ψ.sectionHom k (op (⊤ : Opens S.toRingedSpace.carrier)) a) :=
  rfl

/-- The maps `globalSectionHom` are multiplicative. -/
theorem globalSectionHom_mul (ψ : Twisting f A d L) (k l : ℤ)
    (a : (A.piece (k * d)).val.obj (op (⊤ : Opens S.toRingedSpace.carrier)))
    (b : (A.piece (l * d)).val.obj (op (⊤ : Opens S.toRingedSpace.carrier))) :
    ((laurent L).mul k l).app (op (⊤ : Opens T.toRingedSpace.carrier))
        (ψ.globalSectionHom k a) (ψ.globalSectionHom l b) =
      ψ.globalSectionHom (k + l)
        ((eqToHom (congrArg A.piece (by ring : k * d + l * d = (k + l) * d))).val.app
          (op (⊤ : Opens S.toRingedSpace.carrier)) ((A.mul (k * d) (l * d)).app _ a b)) := by
  rw [globalSectionHom_apply, globalSectionHom_apply, globalSectionHom_apply,
    ← ((laurent L).mul k l).naturality
      (eqToHom (congrArg op (preimage_top f)) :
        (opensMap (ringedSpaceHom f)).op.obj (op (⊤ : Opens S.toRingedSpace.carrier)) ⟶
          op (⊤ : Opens T.toRingedSpace.carrier)),
    ψ.sectionHom_mul k l]

/-- The section `ψ(a)` of `L` given by a global section `a` of `𝒜_d`. -/
def degreeOneSectionHom (ψ : Twisting f A d L) :
    (A.piece d).val.obj (op (⊤ : Opens S.toRingedSpace.carrier)) →+
      L.val.obj (op (⊤ : Opens T.toRingedSpace.carrier)) :=
  letI := DCAG.SheafOfModules.isEquivalence_tensorRightFunctor_of_isInvertible
    T.toRingedSpace.presheaf (isSheafStruct T) L
  ((tensorPowerOneIso T.toRingedSpace.presheaf (isSheafStruct T) L).hom.val.app
        (op (⊤ : Opens T.toRingedSpace.carrier))).hom.toAddMonoidHom.comp
    ((ψ.globalSectionHom 1).comp
      ((eqToHom (congrArg A.piece (one_mul d).symm) :
            A.piece d ⟶ A.piece (1 * d)).val.app
          (op (⊤ : Opens S.toRingedSpace.carrier))).hom.toAddMonoidHom)

end Twisting

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
