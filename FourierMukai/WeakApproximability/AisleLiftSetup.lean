/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.WeakApproximability.ZeroDetectingGenerator
import FourierMukai.WeakApproximability.Recollement
import FourierMukai.WeakApproximability.Closure
import FourierMukai.WeakApproximability.AisleVanishing
import FourierMukai.WeakApproximability.GluedTExact
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
import Mathlib.Tactic
import FourierMukai.Tags.Attribute

/-!
# Setup 4.4 for lifts to aisles

This file packages Setup 4.4 of P. Lank and B. Pauwels, *Gluing weak
approximability along recollements*, using the project's existing recollement,
weak-approximation, envelope, and compactly-generated-aisle definitions.

The structure records the data Setup 4.4 fixes together with the assertions the setup derives: the
compactness and generation of the normalized generator and the description of the three aisles
(Lemma 4.3(2)--(3)), and weak approximation data with the displayed `t`-structures, generators and
common bound `A` together with the bound `Hom(G, D^{≤ -A}) = 0` (Burke--Neeman--Pauwels, Lemma 3.7,
and Lemmas 3.5 and 4.3(4)).  These assertions are proved from the setup's hypotheses in
`FourierMukai/WeakApproximability/Gluing.lean`
(`RelativeWeakApprox.PaperHypothesesW6.exists_paperSetupMainMinimal`) and
`FourierMukai/WeakApproximability/GluingZeroDetecting.lean` (`GluingSetupMinimal.toGluingSetup`).  A
binary biproduct of the two summands of `G` is required to exist, rather than all binary biproducts
in `D`.  The integer `m` is not required to be nonnegative.

## Main definitions

The definitions of this subject that the statements of [LP26] use are in
`FourierMukai/WeakApproximability/Defs.lean`.

## Main results

* `RelativeWeakApprox.PaperM2.TStructure.le_isTriangulatedClosed₂`: A fixed degree of a t-structure
  is closed under extensions.
* `RelativeWeakApprox.PaperM2.GluingSetup.P_isClosedUnderIsomorphisms`: `P` is strictly full.
* `RelativeWeakApprox.PaperM2.GluingSetup.P_coproducts`: `P` is closed under `Type vD`-small
  coproducts.
* `RelativeWeakApprox.PaperM2.GluingSetup.P_extensions`: `P` is closed under extensions along
  distinguished triangles.
-/

@[expose] public section

namespace RelativeWeakApprox.PaperM2

open RelativeWeakApprox

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe vZ uZ vD uD vU uU

section SetupDeclaration

variable (DZ : Type uZ) (D : Type uD) (DU : Type uU)
  [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]

end SetupDeclaration

namespace GluingSetup

variable {DZ D DU}
  [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]

variable (S : GluingSetup DZ D DU)

/-- The normalized compact generator `G = G'⟦m⟧ ⊞ j_!GU`. -/
noncomputable def G : D := S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU

/-- The cutoff `K = A + 1`. -/
def K : ℤ := S.A + 1

/-- The envelope bound `B = 3A`. -/
def B : ℤ := 3 * S.A

/-- The class `P = ⟨G⟩^[-B,B] ∩ D^{≤K}`. -/
def P : ObjectProperty D := envelope S.G (-S.B) S.B ⊓ S.tD.le S.K

/-- `GU` is coproduct-compact, transported from the supplied data on `D_U`. -/
theorem GU_compact : IsCompactAb S.GU := by
  rw [← S.approxU_G]
  exact S.approxU.G_compact

/-- `GU` generates, transported from the supplied data on `D_U`. -/
theorem GU_paperGenerates : IsPaperGenerator S.GU := by
  rw [← S.approxU_G]
  exact S.approxU.G_paperGenerates

/-- `i^*G` is coproduct-compact, transported from the supplied data on `D_Z`. -/
theorem iStar_G_compact : IsCompactAb (S.R.iStar.obj S.G) := by
  dsimp only [G]
  rw [← S.approxZ_G]
  exact S.approxZ.G_compact

/-- `i^*G` generates, transported from the supplied data on `D_Z`. -/
theorem iStar_G_paperGenerates : IsPaperGenerator (S.R.iStar.obj S.G) := by
  dsimp only [G]
  rw [← S.approxZ_G]
  exact S.approxZ.G_paperGenerates

/-- Compact generation of the degree-zero aisle on `D`, with `G` unfolded only
up to its definition. -/
theorem tD_le_zero_eq_coprod : S.tD.le 0 = Coprod (shiftTail S.G 0) :=
  S.tD_compactlyGenerated

/-- Compact generation of the degree-zero aisle on `D_Z`. -/
theorem tZ_le_zero_eq_coprod :
    S.tZ.le 0 = Coprod (shiftTail (S.R.iStar.obj S.G) 0) :=
  S.tZ_compactlyGenerated

/-- The normalized generator lies in its own degree-zero compactly generated
aisle. -/
theorem G_mem_le_zero : S.tD.le 0 S.G := by
  rw [S.tD_le_zero_eq_coprod]
  apply Coprod.of_mem
  exact ⟨0, le_rfl, ⟨(shiftFunctorZero D ℤ).symm.app S.G⟩⟩

/-- The normalized generator belongs to `⟨G⟩^[0,0]`. -/
theorem G_mem_envelope_zero : envelope S.G 0 0 S.G :=
  shiftInterval_le_envelope S.G 0 0 S.G (shiftInterval_self S.G le_rfl le_rfl)

/-- The summand `j_!GU` belongs to `⟨G⟩^[0,0]`, as asserted at the end of
Setup 4.4. -/
theorem jShriek_GU_mem_envelope_zero : envelope S.G 0 0 (S.R.jShriek.obj S.GU) := by
  let : (envelope S.G 0 0).IsStableUnderRetracts :=
    envelope_isStableUnderRetracts S.G 0 0
  exact ObjectProperty.IsStableUnderRetracts.of_biprod_right
    (envelope S.G 0 0) S.G_mem_envelope_zero

/-- Membership in `P` has the two expected components. -/
theorem mem_P_iff {X : D} : S.P X ↔ envelope S.G (-S.B) S.B X ∧ S.tD.le S.K X :=
  Iff.rfl

end GluingSetup

section AisleClosure

variable {C : Type uD} [Category.{vD} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Every existent colimit of objects in an aisle again lies in that aisle.
This is the orthogonality argument behind coproduct closure of aisles. -/
theorem TStructure.le_isClosedUnderColimitsOfShape (t : TStructure C) (n : ℤ)
    (J : Type uU) [Category.{vU} J] : (t.le n).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    apply (t.le_iff_isLE X n).2
    rw [t.isLE_iff_orthogonal n (n + 1) rfl]
    intro Y f hY
    apply p.isColimit.hom_ext
    intro j
    simpa using (t.isLE_iff_orthogonal n (n + 1) rfl _).1
      ⟨p.prop_diag_obj j⟩ Y (p.ι.app j ≫ f) hY

/-- A fixed degree of a t-structure is closed under extensions. -/
theorem TStructure.le_isTriangulatedClosed₂ (t : TStructure C) (n : ℤ) :
    (t.le n).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ => (t.isLE₂ T hT n ⟨h₁⟩ ⟨h₃⟩).le

end AisleClosure

namespace GluingSetup

variable {DZ D DU}
  [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]

variable (S : GluingSetup DZ D DU)

/-- `P` is strictly full. -/
theorem P_isClosedUnderIsomorphisms : S.P.IsClosedUnderIsomorphisms := by
  let : (envelope S.G (-S.B) S.B).IsClosedUnderIsomorphisms :=
    envelope_isClosedUnderIsomorphisms S.G (-S.B) S.B
  dsimp only [P]
  infer_instance

/-- `P` is closed under `Type vD`-small coproducts.  As in Lemma 3.1(1), the
proof of closure for the retract-closed envelope assumes that these coproducts
exist in `D`. -/
theorem P_coproducts [HasCoproducts.{vD} D] (J : Type vD) :
    S.P.IsClosedUnderColimitsOfShape (Discrete J) := by
  let : (envelope S.G (-S.B) S.B).IsClosedUnderColimitsOfShape (Discrete J) :=
    envelope_isClosedUnderColimitsOfShape_discrete S.G (-S.B) S.B J
  let : (S.tD.le S.K).IsClosedUnderColimitsOfShape (Discrete J) :=
    TStructure.le_isClosedUnderColimitsOfShape S.tD S.K (Discrete J)
  refine ⟨?_⟩
  rintro X ⟨p⟩
  exact ⟨(envelope S.G (-S.B) S.B).prop_of_isColimit p.isColimit
      (fun j => (p.prop_diag_obj j).1),
    (S.tD.le S.K).prop_of_isColimit p.isColimit
      (fun j => (p.prop_diag_obj j).2)⟩

/-- `P` is closed under extensions along distinguished triangles. -/
theorem P_extensions : S.P.IsTriangulatedClosed₂ := by
  let : S.P.IsClosedUnderIsomorphisms := S.P_isClosedUnderIsomorphisms
  let : (envelope S.G (-S.B) S.B).IsTriangulatedClosed₂ :=
    envelope_isTriangulatedClosed₂ S.G (-S.B) S.B
  apply ObjectProperty.IsTriangulatedClosed₂.mk'
  intro T hT h₁ h₃
  exact ⟨(envelope S.G (-S.B) S.B).ext_of_isTriangulatedClosed₂ T hT h₁.1 h₃.1,
    (S.tD.isLE₂ T hT S.K ⟨h₁.2⟩ ⟨h₃.2⟩).le⟩

end GluingSetup
end RelativeWeakApprox.PaperM2
