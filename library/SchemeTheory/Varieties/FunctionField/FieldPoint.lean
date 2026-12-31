/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.DimensionFormula.FunctionField

import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap

/-!
# Points of a scheme with values in fields

Two morphisms from spectra of fields to a scheme with the same image, both surjective on the local
ring of the image, differ by an isomorphism of the fields.  A morphism of integral schemes which is
at the generic points the morphism given by an isomorphism of the function fields is birational.

## Main results

* `AlgebraicGeometry.Scheme.exists_ringEquiv_of_surjective_stalkClosedPointTo`.
* `AlgebraicGeometry.Scheme.isDominant_and_isBirational_of_fromSpecStalk_comp_eq`.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme

/-- A morphism from the spectrum of a field `K` with image `v` which is surjective on the local ring
of `v` identifies `K` with the residue field of `v`. -/
theorem exists_isIso_eq_comp_fromSpecResidueField {K : Type u} [Field K] {P : Scheme.{u}}
    (a : Spec (.of K) ⟶ P) (ha : Function.Surjective (stalkClosedPointTo a)) {v : P}
    (hv : a (closedPoint K) = v) :
    ∃ α : P.residueField v ⟶ .of K, IsIso α ∧ a = Spec.map α ≫ P.fromSpecResidueField v := by
  subst hv
  let α := descResidueField (stalkClosedPointTo a)
  have h : P.residue _ ≫ α = stalkClosedPointTo a := residue_descResidueField _
  refine ⟨α, ?_, (descResidueField_stalkClosedPointTo_fromSpecResidueField K P a).symm⟩
  refine (ConcreteCategory.isIso_iff_bijective α).mpr ⟨α.hom.injective, fun c ↦ ?_⟩
  obtain ⟨r, rfl⟩ := ha c
  exact ⟨P.residue _ r, congr($h r)⟩

/-- Two morphisms `a` and `b` from the spectra of fields `K` and `L` with the same image, both
surjective on the local ring of the image, differ by an isomorphism of `K` and `L`. -/
theorem exists_isIso_comp_eq_of_surjective_stalkClosedPointTo {K L : Type u} [Field K] [Field L]
    {P : Scheme.{u}} (a : Spec (.of K) ⟶ P) (b : Spec (.of L) ⟶ P)
    (ha : Function.Surjective (stalkClosedPointTo a))
    (hb : Function.Surjective (stalkClosedPointTo b))
    (h : b (closedPoint L) = a (closedPoint K)) :
    ∃ e : CommRingCat.of K ⟶ .of L, IsIso e ∧ Spec.map e ≫ a = b := by
  obtain ⟨v, hv⟩ : ∃ v, a (closedPoint K) = v := ⟨_, rfl⟩
  obtain ⟨α, _, hα⟩ := exists_isIso_eq_comp_fromSpecResidueField a ha hv
  obtain ⟨β, _, hβ⟩ := exists_isIso_eq_comp_fromSpecResidueField b hb (h.trans hv)
  refine ⟨inv α ≫ β, inferInstance, ?_⟩
  rw [hα, hβ, ← Spec.map_comp_assoc, IsIso.hom_inv_id_assoc]

/-- The morphism from the spectrum of the local ring at `x` is an isomorphism on local rings. -/
theorem surjective_stalkClosedPointTo_fromSpecStalk {X : Scheme.{u}} (x : X) :
    Function.Surjective (stalkClosedPointTo (X.fromSpecStalk x)) := by
  rw [stalkClosedPointTo_fromSpecStalk]
  exact (ConcreteCategory.bijective_of_isIso _).2

/-- If `a ≫ p` is the morphism from the spectrum of the local ring at a point `x`, then `a` is
surjective on local rings. -/
theorem surjective_stalkClosedPointTo_of_comp_eq {X P : Scheme.{u}} {x : X}
    {a : Spec (X.presheaf.stalk x) ⟶ P} {p : P ⟶ X} (h : a ≫ p = X.fromSpecStalk x) :
    Function.Surjective (stalkClosedPointTo a) := by
  have (f : Spec (X.presheaf.stalk x) ⟶ X) (hf : f = X.fromSpecStalk x) :
      Function.Surjective (stalkClosedPointTo f) := by
    rw [hf]; exact surjective_stalkClosedPointTo_fromSpecStalk x
  have h' := this _ h
  rw [stalkClosedPointTo_comp] at h'
  exact .of_comp (g := p.stalkMap _) h'

/-- If `ν` is surjective on the local rings at `x`, then so is the composition of `ν` and the
morphism from the spectrum of the local ring at `x`. -/
theorem surjective_stalkClosedPointTo_fromSpecStalk_comp {X P : Scheme.{u}} {x : X} (ν : X ⟶ P)
    (h : Function.Surjective (ν.stalkMap x)) :
    Function.Surjective (stalkClosedPointTo (X.fromSpecStalk x ≫ ν)) := by
  have (y : X) (hy : y = x) : Function.Surjective (ν.stalkMap y) := hy ▸ h
  rw [stalkClosedPointTo_comp]
  exact (surjective_stalkClosedPointTo_fromSpecStalk x).comp (this _ (X.fromSpecStalk_closedPoint))

/-- If a morphism to `Z` is given by a local homomorphism from the local ring at `z` to a local ring
`R`, then it maps the closed point to `z`. -/
theorem apply_closedPoint_eq_of_comp_eq {R : CommRingCat.{u}} [IsLocalRing R] {P Z : Scheme.{u}}
    {z : Z} (a : Spec R ⟶ P) (p : P ⟶ Z) (ε : Z.presheaf.stalk z ⟶ R) [IsLocalHom ε.hom]
    (h : a ≫ p = Spec.map ε ≫ Z.fromSpecStalk z) : p (a (closedPoint R)) = z := by
  refine (congr($h (closedPoint R))).trans
    (.trans (congrArg (Z.fromSpecStalk z) ?_) Z.fromSpecStalk_closedPoint)
  exact IsLocalRing.comap_closedPoint ε.hom

/-- A morphism `g : W ⟶ Y` of integral schemes which on the spectra of the function fields is given
by an isomorphism `e` is dominant and birational, and `e` is the map of function fields. -/
theorem isDominant_and_isBirational_of_fromSpecStalk_comp_eq {W Y : Scheme.{u}} [IsIntegral W]
    [IsIntegral Y] (g : W ⟶ Y) (e : Y.functionField ⟶ W.functionField) [IsIso e]
    (h : W.fromSpecStalk (genericPoint W) ≫ g = Spec.map e ≫ Y.fromSpecStalk (genericPoint Y)) :
    ∃ _ : IsDominant g, IsBirational g ∧ g.functionFieldMap = e := by
  have hg : g (genericPoint W) = genericPoint Y := by
    have : Subsingleton (Spec Y.functionField) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum Y.functionField))
    refine (congrArg g W.fromSpecStalk_closedPoint).symm.trans
      ((congr($h (closedPoint W.functionField))).trans (.trans ?_ Y.fromSpecStalk_closedPoint))
    exact congrArg (Y.fromSpecStalk (genericPoint Y)) (Subsingleton.elim _ _)
  have hdom : IsDominant g := ⟨by
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset ?_)
    rw [← (genericPoint_spec Y).def]
    exact closure_mono (Set.singleton_subset_iff.mpr ⟨_, hg⟩)⟩
  have he : g.functionFieldMap = e := by
    refine Spec.map_injective ((cancel_mono (Y.fromSpecStalk (genericPoint Y))).mp ?_)
    exact (functionFieldMap_fromSpecStalk g).trans h
  refine ⟨hdom, ⟨?_, fun x hx ↦ ?_⟩, he⟩
  · rw [genericPoints_eq_singleton, genericPoints_eq_singleton, Set.bijOn_singleton]
    exact hg
  · rw [genericPoints_eq_singleton] at hx
    obtain rfl := hx
    have h₁ : IsIso (Y.presheaf.stalkSpecializes (specializes_genericPoint_of_isDominant g)) :=
      (Y.presheaf.stalkCongr (.of_eq hg.symm)).isIso_hom
    have h₂ : IsIso (Y.presheaf.stalkSpecializes (specializes_genericPoint_of_isDominant g) ≫
        g.stalkMap (genericPoint W)) := by
      change IsIso g.functionFieldMap
      rw [he]
      infer_instance
    exact IsIso.of_isIso_comp_left
      (Y.presheaf.stalkSpecializes (specializes_genericPoint_of_isDominant g)) _

end AlgebraicGeometry.Scheme
