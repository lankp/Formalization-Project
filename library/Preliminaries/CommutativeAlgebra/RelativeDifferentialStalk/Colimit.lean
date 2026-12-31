/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeDifferentialStalk/Colimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.RelativeDifferentialStalk.Kaehler

/-!
# The stalk of the presheaf of differentials

Let `φ : O₁ ⟶ O₂` be a morphism of presheaves of commutative rings on `X` and `x : X`. The stalk at
`x` of Mathlib's `PresheafOfModules.DifferentialsConstruction.relativeDifferentials'` is the colimit
of the Kähler differentials over the open neighbourhoods of `x`.

## Main definitions

* `DCAG.RelativeDifferentialStalk.omegaColimStalkAddEquiv`: this isomorphism of groups.

## Main results

* `DCAG.RelativeDifferentialStalk.omegaColimStalkAddEquiv_ofΩ`: it maps the class of a differential
  to its germ.
* `DCAG.RelativeDifferentialStalk.omegaColimStalkAddEquiv_smul`: it is semilinear.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.SheafOfModules PresheafOfModules PresheafOfModulesOfCommRing

universe u

namespace DCAG.RelativeDifferentialStalk

variable {X : TopCat.{u}} {O₁ O₂ : X.Presheaf CommRingCat.{u}} (φ : O₁ ⟶ O₂) (x : X)
  [DecidableEq (OrderDual (TopologicalSpace.OpenNhds x))]

/-- The colimit of the sectionwise differentials over the neighbourhoods of `x` is the stalk at `x`
of the presheaf of sectionwise differentials. -/
noncomputable def omegaColimStalkAddEquiv :
    letI := algebraNhd φ x
    DCAG.KaehlerDifferential.Colimit.OmegaColim (trans O₁) (trans O₂) (isCompatible φ x) ≃+
      ToType (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u})
        (DifferentialsConstruction.relativeDifferentials' φ).presheaf x) :=
  (presheafStalkAdditiveDirectLimitIso
    (DifferentialsConstruction.relativeDifferentials' φ).presheaf x).addCommGroupIsoToAddEquiv

/-- The identification of the colimit with the stalk sends the class of a sectionwise differential
to its germ. -/
theorem omegaColimStalkAddEquiv_ofΩ (i : OrderDual (TopologicalSpace.OpenNhds x))
    (z : letI := algebraNhd φ x
      KaehlerDifferential (nhdRing O₁ i) (nhdRing O₂ i)) :
    letI := algebraNhd φ x
    omegaColimStalkAddEquiv φ x
        (DCAG.KaehlerDifferential.Colimit.ofΩ (trans O₁) (trans O₂) (isCompatible φ x) i z) =
      TopCat.Presheaf.germ (C := AddCommGrpCat.{u})
        (DifferentialsConstruction.relativeDifferentials' φ).presheaf (nhdOpen i) x
        (mem_nhdOpen i) z :=
  presheafStalkAdditiveDirectLimitIso_apply_of
    (DifferentialsConstruction.relativeDifferentials' φ).presheaf x i z

open DCAG.KaehlerDifferential.Colimit in
/-- The isomorphism is semilinear on elements that come from one neighbourhood. -/
private theorem omegaColimStalkAddEquiv_of_smul_ofΩ (k : OrderDual (TopologicalSpace.OpenNhds x)) :
    letI := algebraNhd φ x
    letI := moduleSinfOmegaColim φ x
    ∀ (a : nhdRing O₂ k) (w : KaehlerDifferential (nhdRing O₁ k) (nhdRing O₂ k)),
      omegaColimStalkAddEquiv φ x ((Ring.DirectLimit.of _ _ k a : Sinf (trans O₂ (x := x))) •
          ofΩ (trans O₁) (trans O₂) (isCompatible φ x) k w) =
        stalkRingEquiv O₂ x (Ring.DirectLimit.of _ _ k a) •
          omegaColimStalkAddEquiv φ x (ofΩ (trans O₁) (trans O₂) (isCompatible φ x) k w) := by
  let := algebraNhd φ x
  let := moduleSinfOmegaColim φ x
  intro a w
  rw [show (Ring.DirectLimit.of _ _ k a : Sinf (trans O₂ (x := x))) •
      ofΩ (trans O₁) (trans O₂) (isCompatible φ x) k w =
        ofΩ (trans O₁) (trans O₂) (isCompatible φ x) k (a • w) from
    act_apply_ofΩ (trans O₁) (trans O₂) (isCompatible φ x) (directedSystem O₂ x) k a w]
  rw [omegaColimStalkAddEquiv_ofΩ, omegaColimStalkAddEquiv_ofΩ, stalkRingEquiv_of]
  exact PresheafOfModules.germ_smul (DifferentialsConstruction.relativeDifferentials' φ)
    x (nhdOpen k) (mem_nhdOpen k) a w

open DCAG.KaehlerDifferential.Colimit in
/-- The isomorphism is semilinear along the isomorphism `stalkRingEquiv` of the colimit of the rings
with the stalk of `O₂`. -/
theorem omegaColimStalkAddEquiv_smul (s : Sinf (trans O₂ (x := x)))
    (z : letI := algebraNhd φ x
      OmegaColim (trans O₁) (trans O₂) (isCompatible φ x)) :
    letI := algebraNhd φ x
    letI := moduleSinfOmegaColim φ x
    omegaColimStalkAddEquiv φ x (s • z) =
      stalkRingEquiv O₂ x s • omegaColimStalkAddEquiv φ x z := by
  let := algebraNhd φ x
  let := moduleSinfOmegaColim φ x
  refine s.induction_on fun i c ↦ ?_
  refine z.induction_on fun j y ↦ ?_
  have : IsDirectedOrder (OrderDual (TopologicalSpace.OpenNhds x)) := inferInstance
  obtain ⟨m, him, hjm⟩ := exists_ge_ge i j
  have hs : (Ring.DirectLimit.of _ _ i c : Sinf (trans O₂ (x := x))) =
      Ring.DirectLimit.of _ _ m (trans O₂ him c) := (Ring.DirectLimit.of_f him c).symm
  have hz : ofΩ (trans O₁) (trans O₂) (isCompatible φ x) j y =
      ofΩ (trans O₁) (trans O₂) (isCompatible φ x) m
        (omegaTrans (trans O₁) (trans O₂) (isCompatible φ x) j m hjm y) :=
    (ofΩ_omegaTrans (trans O₁) (trans O₂) (isCompatible φ x) hjm y).symm
  change omegaColimStalkAddEquiv φ x ((Ring.DirectLimit.of _ _ i c : Sinf (trans O₂ (x := x))) •
      ofΩ (trans O₁) (trans O₂) (isCompatible φ x) j y) =
    stalkRingEquiv O₂ x (Ring.DirectLimit.of _ _ i c) •
      omegaColimStalkAddEquiv φ x (ofΩ (trans O₁) (trans O₂) (isCompatible φ x) j y)
  rw [hs, hz]
  exact omegaColimStalkAddEquiv_of_smul_ofΩ φ x m _ _

end DCAG.RelativeDifferentialStalk
