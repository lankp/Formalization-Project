/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeDifferentialStalk/Kaehler.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.RelativeDifferentialStalk.Diagram

/-!
# The colimit of the differentials over the neighbourhoods of a point

Let `φ : O₁ ⟶ O₂` be a morphism of presheaves of commutative rings on `X` and `x : X`. The colimit
of the Kähler differentials of `φ` over the open neighbourhoods of `x` is the module of
differentials of the map of stalks.

## Main definitions

* `DCAG.RelativeDifferentialStalk.omegaColimStalkEquiv`: this isomorphism, linear over the colimit
  of the rings.

## Main results

* `DCAG.RelativeDifferentialStalk.omegaColimStalkEquiv_ofΩ_D`: it maps the class of `d a` to the
  differential of the germ of `a`.

## Implementation notes

The module structures are definitions and not instances, so the statements name them.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.SheafOfModules

universe u

namespace DCAG.RelativeDifferentialStalk

variable {X : TopCat.{u}} {O₁ O₂ : X.Presheaf CommRingCat.{u}} (φ : O₁ ⟶ O₂) (x : X)
  [DecidableEq (OrderDual (TopologicalSpace.OpenNhds x))]

/-- The algebra structure on the stalk of `O₂` over the stalk of `O₁` induced by `φ`. -/
noncomputable abbrev algebraStalk :
    Algebra (ToType (O₁.stalk x)) (ToType (O₂.stalk x)) :=
  ((TopCat.Presheaf.stalkFunctor CommRingCat.{u} x).map φ).hom.toAlgebra

/-- The module structure over the colimit ring on the Kähler differentials of the stalk map,
obtained by reading the stalk action through the identification of the colimit with the stalk. -/
noncomputable abbrev moduleSinfOmegaStalk :
    letI := algebraStalk φ x
    Module (DCAG.KaehlerDifferential.Colimit.Sinf (trans O₂ (x := x)))
      (KaehlerDifferential (ToType (O₁.stalk x)) (ToType (O₂.stalk x))) := by
  letI := algebraStalk φ x
  exact Module.compHom _ (stalkRingEquiv O₂ x).toRingHom

/-- The module structure over the colimit ring on the colimit of the sectionwise differentials. -/
noncomputable abbrev moduleSinfOmegaColim :
    letI := algebraNhd φ x
    Module (DCAG.KaehlerDifferential.Colimit.Sinf (trans O₂ (x := x)))
      (DCAG.KaehlerDifferential.Colimit.OmegaColim (trans O₁) (trans O₂) (isCompatible φ x)) := by
  letI := algebraNhd φ x
  exact DCAG.KaehlerDifferential.Colimit.omegaColimModule (trans O₁) (trans O₂) (isCompatible φ x)
    (directedSystem O₂ x)

/-- The colimit of the sectionwise Kähler differentials is the module of Kähler differentials of the
stalks. -/
noncomputable def omegaColimStalkEquiv :
    letI := algebraNhd φ x
    letI := algebraStalk φ x
    letI := moduleSinfOmegaColim φ x
    letI := moduleSinfOmegaStalk φ x
    DCAG.KaehlerDifferential.Colimit.OmegaColim (trans O₁) (trans O₂) (isCompatible φ x)
        ≃ₗ[DCAG.KaehlerDifferential.Colimit.Sinf (trans O₂ (x := x))]
      KaehlerDifferential (ToType (O₁.stalk x)) (ToType (O₂.stalk x)) := by
  letI := algebraNhd φ x
  letI := algebraStalk φ x
  letI := moduleSinfOmegaColim φ x
  letI := DCAG.KaehlerDifferential.Colimit.alginf (trans O₁) (trans O₂) (isCompatible φ x)
  letI := moduleSinfOmegaStalk φ x
  exact
    (omegaColimLinearEquiv (trans O₁) (trans O₂) (isCompatible φ x)
        (directedSystem O₂ x)).trans
      (kaehlerDifferentialRingEquiv (stalkRingEquiv O₁ x) (stalkRingEquiv O₂ x)
        (stalkRingEquiv_uinf φ x))

/-- `DCAG.RelativeDifferentialStalk.omegaColimStalkEquiv` is the isomorphism of the colimit of the
modules of differentials with the module of differentials of the colimit rings, followed by the
transport along the identifications of these rings with the stalks. -/
theorem omegaColimStalkEquiv_apply
    (z : letI := algebraNhd φ x
      DCAG.KaehlerDifferential.Colimit.OmegaColim (trans O₁) (trans O₂) (isCompatible φ x)) :
    letI := algebraNhd φ x
    letI := algebraStalk φ x
    letI := moduleSinfOmegaColim φ x
    letI := moduleSinfOmegaStalk φ x
    letI := DCAG.KaehlerDifferential.Colimit.alginf (trans O₁) (trans O₂) (isCompatible φ x)
    omegaColimStalkEquiv φ x z =
      kaehlerDifferentialRingEquiv (stalkRingEquiv O₁ x) (stalkRingEquiv O₂ x)
        (stalkRingEquiv_uinf φ x)
        (omegaColimLinearEquiv (trans O₁) (trans O₂) (isCompatible φ x)
          (directedSystem O₂ x) z) :=
  rfl

/-- The isomorphism maps the class of `d a`, for a section `a` near `x`, to the differential of the
germ of `a`. -/
theorem omegaColimStalkEquiv_ofΩ_D (i : OrderDual (TopologicalSpace.OpenNhds x))
    (a : nhdRing O₂ i) :
    letI := algebraNhd φ x
    letI := algebraStalk φ x
    letI := moduleSinfOmegaColim φ x
    letI := moduleSinfOmegaStalk φ x
    omegaColimStalkEquiv φ x
        (DCAG.KaehlerDifferential.Colimit.ofΩ (trans O₁) (trans O₂) (isCompatible φ x) i
          (KaehlerDifferential.D (nhdRing O₁ i) (nhdRing O₂ i) a)) =
      KaehlerDifferential.D (ToType (O₁.stalk x)) (ToType (O₂.stalk x))
        (O₂.germ (nhdOpen i) x (mem_nhdOpen i) a) := by
  let := algebraNhd φ x
  let := algebraStalk φ x
  let := moduleSinfOmegaColim φ x
  let := DCAG.KaehlerDifferential.Colimit.alginf (trans O₁) (trans O₂) (isCompatible φ x)
  let := moduleSinfOmegaStalk φ x
  rw [omegaColimStalkEquiv_apply]
  have h₁ : omegaColimLinearEquiv (trans O₁) (trans O₂) (isCompatible φ x) (directedSystem O₂ x)
        (DCAG.KaehlerDifferential.Colimit.ofΩ (trans O₁) (trans O₂) (isCompatible φ x) i
          (KaehlerDifferential.D (nhdRing O₁ i) (nhdRing O₂ i) a)) =
      KaehlerDifferential.D (DCAG.KaehlerDifferential.Colimit.Rinf (trans O₁ (x := x)))
        (DCAG.KaehlerDifferential.Colimit.Sinf (trans O₂ (x := x)))
        (Ring.DirectLimit.of _ _ i a) := by
    change DCAG.KaehlerDifferential.Colimit.colimitComparison (trans O₁) (trans O₂)
      (isCompatible φ x) _ = _
    rw [omegaColimTheta_ofΩ]
    exact DCAG.KaehlerDifferential.Colimit.sqMap_D _ _ _ _ _ _ _ a
  rw [h₁, kaehlerDifferentialRingEquiv_D, stalkRingEquiv_of]

end DCAG.RelativeDifferentialStalk
