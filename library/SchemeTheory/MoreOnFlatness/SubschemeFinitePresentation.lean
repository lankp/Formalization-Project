/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/SubschemeFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Closed subschemes of finite presentation

A closed subscheme is of finite presentation over the ambient scheme if and only if its ideal sheaf
is finitely generated on every affine open.

## Main results

* `DCAG.Flatness.locallyOfFinitePresentation_iff_app`: an affine morphism is locally of finite
  presentation if and only if it is of finite presentation on sections over affine opens
* `DCAG.Flatness.locallyOfFinitePresentation_subschemeι_iff`,
  `DCAG.Flatness.finitePresentation_subschemeι_iff`: the characterization for closed subschemes
* `DCAG.Flatness.finitePresentation_subschemeι_bot`,
  `DCAG.Flatness.finitePresentation_subschemeι_sup`: the zero ideal sheaf and the sum of two ideal
  sheaves

## References

* [Stacks Project, Tag 01TV](https://stacks.math.columbia.edu/tag/01TV)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.Flatness

/-- The kernel of a surjective ring map of finite presentation is finitely generated. -/
theorem fg_ker_of_finitePresentation {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}
    (h : φ.FinitePresentation) (hs : Function.Surjective φ) : (RingHom.ker φ).FG := by
  algebraize [φ]
  have : Algebra.FinitePresentation R S := h
  exact Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId R S) hs

/-- An affine morphism is locally of finite presentation if and only if it is of finite presentation
on sections over every affine open of the target. -/
theorem locallyOfFinitePresentation_iff_app {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f] :
    LocallyOfFinitePresentation f ↔
      ∀ U : Y.Opens, IsAffineOpen U → (f.app U).hom.FinitePresentation := by
  refine ⟨fun hf U hU ↦ ?_, fun h ↦ ?_⟩
  · have := HasRingHomProperty.appLE @LocallyOfFinitePresentation f hf ⟨U, hU⟩
      ⟨f ⁻¹ᵁ U, hU.preimage f⟩ le_rfl
    rwa [← f.app_eq_appLE] at this
  · have hand := targetAffineLocally_affineAnd_iff_affineLocally
      (Q := fun {_ _} _ _ φ ↦ φ.FinitePresentation) RingHom.finitePresentation_isLocal f
    have hand' := targetAffineLocally_affineAnd_iff'
      (Q := fun {_ _} _ _ φ ↦ φ.FinitePresentation)
      RingHom.finitePresentation_isLocal.respectsIso f
    rw [HasRingHomProperty.iff_appLE (P := @LocallyOfFinitePresentation),
      ← affineLocally_iff_affineOpens_le]
    exact (hand.mp (hand'.mpr ⟨inferInstance, h⟩)).2

/-- A closed subscheme is locally of finite presentation if and only if its ideal sheaf is finitely
generated over every affine open. -/
theorem locallyOfFinitePresentation_subschemeι_iff {X : Scheme.{u}} (I : X.IdealSheafData) :
    LocallyOfFinitePresentation I.subschemeι ↔ ∀ U : X.affineOpens, (I.ideal U).FG := by
  rw [locallyOfFinitePresentation_iff_app]
  refine ⟨fun h U ↦ ?_, fun h U hU ↦ ?_⟩
  · rw [← I.ker_subschemeι_app U]
    exact fg_ker_of_finitePresentation (h U.1 U.2) (I.subschemeι_app_surjective U)
  · exact RingHom.FinitePresentation.of_surjective _ (I.subschemeι_app_surjective ⟨U, hU⟩)
      (by simpa only [I.ker_subschemeι_app ⟨U, hU⟩] using h ⟨U, hU⟩)

/-- A closed subscheme is of finite presentation if and only if its ideal sheaf is finitely
generated over every affine open. -/
theorem finitePresentation_subschemeι_iff {X : Scheme.{u}} (I : X.IdealSheafData) :
    FinitePresentation I.subschemeι ↔ ∀ U : X.affineOpens, (I.ideal U).FG := by
  rw [show FinitePresentation I.subschemeι ↔ LocallyOfFinitePresentation I.subschemeι from
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance, inferInstance⟩⟩,
    locallyOfFinitePresentation_subschemeι_iff]

/-- The closed subscheme defined by the zero ideal sheaf is of finite presentation. -/
theorem finitePresentation_subschemeι_bot {X : Scheme.{u}} :
    FinitePresentation (⊥ : X.IdealSheafData).subschemeι :=
  (finitePresentation_subschemeι_iff _).mpr fun _ ↦ Submodule.fg_bot

/-- If two closed subschemes are of finite presentation, then so is their intersection, defined by
the sum of the ideal sheaves. -/
theorem finitePresentation_subschemeι_sup {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hI : FinitePresentation I.subschemeι) (hJ : FinitePresentation J.subschemeι) :
    FinitePresentation (I ⊔ J).subschemeι :=
  (finitePresentation_subschemeι_iff _).mpr fun U ↦
    Submodule.FG.sup ((finitePresentation_subschemeι_iff _).mp hI U)
      ((finitePresentation_subschemeι_iff _).mp hJ U)

end DCAG.Flatness

end
