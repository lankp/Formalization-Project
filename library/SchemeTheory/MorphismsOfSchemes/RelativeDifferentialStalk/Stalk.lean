/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeDifferentialStalk/Stalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.RelativeDifferentialStalk.Colimit

/-!
# Stalks of the presheaf of relative differentials

Let `φ : O₁ ⟶ O₂` be a morphism of presheaves of commutative rings on a topological space `X` and
`x` a point. The stalk at `x` of the presheaf `U ↦ Ω[O₂(U)⁄O₁(U)]` is the module of Kähler
differentials of the ring map of stalks `O₁,ₓ → O₂,ₓ`.

## Main definitions

* `DCAG.RelativeDifferentialStalk.stalkLinearEquiv`: the isomorphism, linear over the stalk of `O₂`.

## Main results

* `DCAG.RelativeDifferentialStalk.stalkLinearEquiv_germ_D`: it sends the germ of `d a` to `d` of the
  germ of `a`.

## References

* [Stacks Project, Tag 01V0](https://stacks.math.columbia.edu/tag/01V0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.SheafOfModules PresheafOfModules

universe u

namespace DCAG.RelativeDifferentialStalk

variable {X : TopCat.{u}} {O₁ O₂ : X.Presheaf CommRingCat.{u}} (φ : O₁ ⟶ O₂) (x : X)
  [DecidableEq (OrderDual (TopologicalSpace.OpenNhds x))]

/-- The stalk of the presheaf of relative differentials as a module over the colimit of the rings of
sections of `O₂` over the neighbourhoods of `x`. -/
public noncomputable abbrev moduleSinfStalk :
    Module (DCAG.KaehlerDifferential.Colimit.Sinf (trans O₂ (x := x)))
      (ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ).presheaf
          x)) :=
  Module.compHom _ (stalkRingEquiv O₂ x).toRingHom

/-- The isomorphism between the stalk of the presheaf of relative differentials and the
differentials of the stalks, linear over the colimit of the rings of sections. -/
public noncomputable def stalkSinfLinearEquiv :
    letI := algebraNhd φ x
    letI := algebraStalk φ x
    letI := moduleSinfStalk φ x
    letI := moduleSinfOmegaStalk φ x
    ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ).presheaf x)
      ≃ₗ[DCAG.KaehlerDifferential.Colimit.Sinf (trans O₂ (x := x))]
      KaehlerDifferential (ToType (O₁.stalk x)) (ToType (O₂.stalk x)) := by
  letI := algebraNhd φ x
  letI := algebraStalk φ x
  letI := moduleSinfOmegaColim φ x
  letI := moduleSinfStalk φ x
  letI := moduleSinfOmegaStalk φ x
  have h : ∀ (s : DCAG.KaehlerDifferential.Colimit.Sinf (trans O₂ (x := x)))
      (m : ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ).presheaf
          x)),
      (omegaColimStalkAddEquiv φ x).symm (s • m) =
        s • (omegaColimStalkAddEquiv φ x).symm m := by
    intro s m
    apply (omegaColimStalkAddEquiv φ x).injective
    refine (AddEquiv.apply_symm_apply _ _).trans ?_
    rw [omegaColimStalkAddEquiv_smul]
    exact (congrArg (s • ·) (AddEquiv.apply_symm_apply _ m)).symm
  let g := (omegaColimStalkAddEquiv φ x).symm.trans (omegaColimStalkEquiv φ x).toAddEquiv
  exact
    { g with
      map_smul' := fun s m => by
        change omegaColimStalkEquiv φ x ((omegaColimStalkAddEquiv φ x).symm (s • m)) = _
        rw [h s m, map_smul, RingHom.id_apply]
        rfl }

/-- The stalk of the presheaf of relative differentials of `φ` is the module of Kähler differentials
of the ring map of stalks, linearly over the stalk of `O₂`. -/
public noncomputable def stalkLinearEquiv :
    letI := algebraStalk φ x
    ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ).presheaf x)
      ≃ₗ[ToType (O₂.stalk x)]
      KaehlerDifferential (ToType (O₁.stalk x)) (ToType (O₂.stalk x)) := by
  letI := algebraNhd φ x
  letI := algebraStalk φ x
  letI := moduleSinfStalk φ x
  letI := moduleSinfOmegaStalk φ x
  exact linearEquivOfRingEquivScalars (stalkRingEquiv O₂ x) (fun _ _ => rfl) (fun _ _ => rfl)
    (stalkSinfLinearEquiv φ x)

/-- The isomorphism `stalkLinearEquiv` sends the germ of the differential of a section to the
differential of its germ. -/
public theorem stalkLinearEquiv_germ_D (i : OrderDual (TopologicalSpace.OpenNhds x))
    (a : nhdRing O₂ i) :
    letI := algebraStalk φ x
    stalkLinearEquiv φ x
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ).presheaf
          (nhdOpen i) x (mem_nhdOpen i)
          (CommRingCat.KaehlerDifferential.d (f := φ.app (op (nhdOpen i))) a)) =
      KaehlerDifferential.D (ToType (O₁.stalk x)) (ToType (O₂.stalk x))
        (O₂.germ (nhdOpen i) x (mem_nhdOpen i) a) := by
  let := algebraNhd φ x
  let := algebraStalk φ x
  let := moduleSinfOmegaColim φ x
  let := moduleSinfStalk φ x
  let := moduleSinfOmegaStalk φ x
  change omegaColimStalkEquiv φ x
      ((omegaColimStalkAddEquiv φ x).symm
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ).presheaf
          (nhdOpen i) x (mem_nhdOpen i)
          (KaehlerDifferential.D (nhdRing O₁ i) (nhdRing O₂ i) a))) = _
  rw [show (omegaColimStalkAddEquiv φ x).symm
        (TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' φ).presheaf
          (nhdOpen i) x (mem_nhdOpen i) (KaehlerDifferential.D (nhdRing O₁ i) (nhdRing O₂ i) a)) =
      DCAG.KaehlerDifferential.Colimit.ofΩ (trans O₁) (trans O₂) (isCompatible φ x) i
        (KaehlerDifferential.D (nhdRing O₁ i) (nhdRing O₂ i) a) from
    (AddEquiv.symm_apply_eq _).mpr (omegaColimStalkAddEquiv_ofΩ φ x i _).symm]
  exact omegaColimStalkEquiv_ofΩ_D φ x i a

end DCAG.RelativeDifferentialStalk

end
