/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalizationDescent
import FourierMukai.ForStacks.AlgebraicGeometry.Variety.BirationalCodimensionOne
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Vanishing
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-!
# Local rings as subrings of the function field of the base

Let `ρ : V ⟶ X` be a dominant morphism of integral schemes that induces an isomorphism of function
fields.  Then the local rings of `V` are subrings of the function field `K` of `X`.  If `X` is
separated, a local ring in `K` determines the image in `X` of the point: two morphisms from the
spectrum of a domain to a separated scheme that agree at the generic point are equal.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.localSubring`: the local ring of `V` at a point, as a subring of the
  function field of `X`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.stalkEquivLocalSubring`: it is the local ring.
* `AlgebraicGeometry.Scheme.Hom.isFractionRing_localSubring`: the function field is its fraction
  field.
* `AlgebraicGeometry.Scheme.Hom.apply_eq_apply_of_localSubring_eq`: it determines the image in `X`.
* `AlgebraicGeometry.Scheme.Hom.localSubring_injective`: for `V` separated over `X`, it determines
  the point.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 10.7 and
  Lemma 10.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 01I1, 01KZ and 02JU.

## Tags

function field, local ring, birational morphism, separated scheme
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {V V' X : Scheme.{u}} [IsIntegral V] [IsIntegral V'] [IsIntegral X]

/-- The local ring of `V` at `y`, as a subring of the function field of `X`: the functions whose
image in the function field of `V` comes from the local ring at `y`. -/
noncomputable def localSubring (ρ : V ⟶ X) [IsDominant ρ] (y : V) : Subring X.functionField :=
  (algebraMap (V.presheaf.stalk y) V.functionField).range.comap (dominantFunctionFieldMap ρ)

theorem mem_localSubring_iff (ρ : V ⟶ X) [IsDominant ρ] {y : V} {f : X.functionField} :
    f ∈ ρ.localSubring y ↔
      ∃ a, algebraMap (V.presheaf.stalk y) V.functionField a = dominantFunctionFieldMap ρ f :=
  Iff.rfl

/-- The local rings of a composite `ψ ≫ ρ` are the inverse images of those of `ψ`. -/
theorem localSubring_comp (ψ : V' ⟶ V) (ρ : V ⟶ X) [IsDominant ψ] [IsDominant ρ] (y : V') :
    (ψ ≫ ρ).localSubring y = (ψ.localSubring y).comap (dominantFunctionFieldMap ρ) := by
  rw [localSubring, Stacks.Chow.dominantFunctionFieldMap_comp]
  rfl

/-- If `ψ : V' ⟶ V` induces an isomorphism of the local rings at `y` and `ψ(y)`, then these are the
same subring of the function field of `X`. -/
theorem localSubring_comp_of_isIso_stalkMap (ψ : V' ⟶ V) (ρ : V ⟶ X) [IsDominant ψ]
    [IsDominant ρ] (y : V') [IsIso (ψ.stalkMap y)] :
    (ψ ≫ ρ).localSubring y = ρ.localSubring (ψ y) := by
  rw [localSubring_comp, localSubring,
    range_algebraMap_stalk_eq_map_of_isIso_stalkMap ψ y, localSubring,
    Subring.comap_map_eq_self_of_injective (dominantFunctionFieldMap ψ).injective]

section Birational

variable {ρ : V ⟶ X} {ρ' : V' ⟶ X} [IsDominant ρ] [IsDominant ρ']

/-- The isomorphism of function fields induced by a birational morphism `ρ : V ⟶ X`. -/
noncomputable def functionFieldEquiv (hρ : IsBirational ρ) : X.functionField ≃+* V.functionField :=
  .ofBijective _ (Stacks.Chow.bijective_dominantFunctionFieldMap_of_isBirational ρ hρ)

/-- The inclusion of the local ring of `V` at `y` in the function field of `X`. -/
noncomputable def stalkToFunctionField (hρ : IsBirational ρ) (y : V) :
    V.presheaf.stalk y →+* X.functionField :=
  ((functionFieldEquiv hρ).symm : V.functionField →+* X.functionField).comp
    (algebraMap (V.presheaf.stalk y) V.functionField)

/-- In the function field of `V`, the inclusion is the canonical map. -/
theorem dominantFunctionFieldMap_stalkToFunctionField (hρ : IsBirational ρ) (y : V)
    (a : V.presheaf.stalk y) : dominantFunctionFieldMap ρ (stalkToFunctionField hρ y a) =
      algebraMap (V.presheaf.stalk y) V.functionField a :=
  (functionFieldEquiv hρ).apply_symm_apply _

theorem injective_stalkToFunctionField (hρ : IsBirational ρ) (y : V) :
    Function.Injective (stalkToFunctionField hρ y) :=
  (functionFieldEquiv hρ).symm.injective.comp
    (IsFractionRing.injective (V.presheaf.stalk y) V.functionField)

/-- The local ring of `V` at `y` as a subring is the image of the inclusion. -/
theorem range_stalkToFunctionField (hρ : IsBirational ρ) (y : V) :
    (stalkToFunctionField hρ y).range = ρ.localSubring y := by
  ext f
  refine exists_congr fun a ↦ ?_
  rw [← dominantFunctionFieldMap_stalkToFunctionField hρ]
  exact (dominantFunctionFieldMap ρ).injective.eq_iff.symm

/-- If `ρ` is birational, then the local ring of `V` at `y` is isomorphic to its image in the
function field of `X`. -/
noncomputable def stalkEquivLocalSubring (hρ : IsBirational ρ) (y : V) :
    V.presheaf.stalk y ≃+* ρ.localSubring y :=
  (RingEquiv.ofBijective (stalkToFunctionField hρ y).rangeRestrict
    ⟨RingHom.injective_codRestrict.2 (injective_stalkToFunctionField hρ y),
      (stalkToFunctionField hρ y).rangeRestrict_surjective⟩).trans
    (.subringCongr (range_stalkToFunctionField hρ y))

/-- In the function field of `X`, the isomorphism is the inclusion of the local ring. -/
theorem coe_stalkEquivLocalSubring (hρ : IsBirational ρ) (y : V) (a : V.presheaf.stalk y) :
    (stalkEquivLocalSubring hρ y a : X.functionField) = stalkToFunctionField hρ y a :=
  rfl

/-- The function field of `X` is the fraction field of the local ring of `V` at `y`. -/
theorem isFractionRing_localSubring (hρ : IsBirational ρ) (y : V) :
    IsFractionRing (ρ.localSubring y) X.functionField := by
  refine .of_field _ _ fun z ↦ ?_
  obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (A := V.presheaf.stalk y)
    (dominantFunctionFieldMap ρ z)
  refine ⟨stalkEquivLocalSubring hρ y a, stalkEquivLocalSubring hρ y b,
    (dominantFunctionFieldMap ρ).injective ?_⟩
  rw [map_div₀]
  exact h.symm.trans (congrArg₂ (· / ·) (dominantFunctionFieldMap_stalkToFunctionField hρ y a).symm
    (dominantFunctionFieldMap_stalkToFunctionField hρ y b).symm)

/-- The morphism from the spectrum of the function field of `X` to the spectrum of the local ring of
`V` at `y`, followed by the morphism to `X`, is the canonical one. -/
theorem specMap_stalkToFunctionField_comp (hρ : IsBirational ρ) (y : V) :
    Spec.map (CommRingCat.ofHom (stalkToFunctionField hρ y)) ≫ V.fromSpecStalk y ≫ ρ =
      X.fromSpecStalk (genericPoint X) := by
  have hf : functionFieldMap ρ = dominantFunctionFieldMap ρ :=
    (congrArg CommRingCat.Hom.hom (Stacks.Chow.stalkMap_cast_target ρ (genericPoint V)
      (map_genericPoint_of_isDominant ρ))).symm
  have he : IsIso (CommRingCat.ofHom (functionFieldMap ρ)) := by
    rw [hf]
    exact (functionFieldEquiv hρ).toCommRingCatIso.isIso_hom
  rw [← cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap ρ))),
    functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  have h : (functionFieldMap ρ).comp (stalkToFunctionField hρ y) =
      (V.presheaf.stalkSpecializes (genericPoint_specializes y)).hom :=
    RingHom.ext fun a ↦ (congrArg (fun φ : X.functionField →+* V.functionField ↦
      φ (stalkToFunctionField hρ y a)) hf).trans
      (dominantFunctionFieldMap_stalkToFunctionField hρ y a)
  rw [h, CommRingCat.ofHom_hom, Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]

/-- **The local ring determines the image**: let `ρ : V ⟶ X` and `ρ' : V' ⟶ X` be birational
morphisms of integral schemes with `X` separated.  If the local rings of `V` at `y` and of `V'` at
`y'` are the same subring of the function field of `X`, then `ρ(y) = ρ'(y')`. -/
theorem apply_eq_apply_of_localSubring_eq [X.IsSeparated] (hρ : IsBirational ρ)
    (hρ' : IsBirational ρ') {y : V} {y' : V'} (h : ρ.localSubring y = ρ'.localSubring y') :
    ρ y = ρ' y' := by
  let e : V'.presheaf.stalk y' ≃+* V.presheaf.stalk y :=
    (stalkEquivLocalSubring hρ' y').trans
      ((RingEquiv.subringCongr h.symm).trans (stalkEquivLocalSubring hρ y).symm)
  have he : (stalkToFunctionField hρ y).comp e.toRingHom = stalkToFunctionField hρ' y' :=
    RingHom.ext fun a ↦ (coe_stalkEquivLocalSubring hρ y _).symm.trans
      ((congrArg Subtype.val ((stalkEquivLocalSubring hρ y).apply_symm_apply
        (RingEquiv.subringCongr h.symm (stalkEquivLocalSubring hρ' y' a)))).trans
          (coe_stalkEquivLocalSubring hρ' y' a))
  let i : Spec X.functionField ⟶ Spec (V.presheaf.stalk y) :=
    Spec.map (CommRingCat.ofHom (stalkToFunctionField hρ y))
  let ε : Spec (V.presheaf.stalk y) ⟶ Spec (V'.presheaf.stalk y') :=
    Spec.map (CommRingCat.ofHom e.toRingHom)
  have hi : IsDominant i :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (((RingHom.injective_iff_ker_eq_bot _).1 (injective_stalkToFunctionField hρ y)).trans_le
        bot_le)⟩
  have hf : V.fromSpecStalk y ≫ ρ = ε ≫ V'.fromSpecStalk y' ≫ ρ' := by
    have hε : i ≫ ε = Spec.map (CommRingCat.ofHom (stalkToFunctionField hρ' y')) :=
      (Spec.map_comp _ _).symm.trans (congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) he)
    refine ext_of_isDominant i ((specMap_stalkToFunctionField_comp hρ y).trans ?_)
    rw [reassoc_of% hε]
    exact (specMap_stalkToFunctionField_comp hρ' y').symm
  have hl : IsLocalHom e.toRingHom := ⟨fun a ha ↦ (isUnit_map_iff e a).1 ha⟩
  have hc : ε (IsLocalRing.closedPoint (V.presheaf.stalk y)) =
      IsLocalRing.closedPoint (V'.presheaf.stalk y') := IsLocalRing.comap_closedPoint e.toRingHom
  calc
    ρ y = ρ (V.fromSpecStalk y (IsLocalRing.closedPoint _)) := by
      rw [Scheme.fromSpecStalk_closedPoint]
    _ = ρ' (V'.fromSpecStalk y' (ε (IsLocalRing.closedPoint _))) :=
      congrArg (fun g : Spec (V.presheaf.stalk y) ⟶ X ↦ g (IsLocalRing.closedPoint _)) hf
    _ = ρ' y' := by rw [hc, Scheme.fromSpecStalk_closedPoint]

/-- **The local ring determines the point**: let `ρ : V ⟶ X` be a separated birational morphism of
integral schemes with `X` separated.  Two points of `V` with the same local ring in the function
field of `X` are equal. -/
theorem localSubring_injective [X.IsSeparated] [IsSeparated ρ] (hρ : IsBirational ρ) :
    Function.Injective ρ.localSubring := by
  intro y y' h
  have : V.IsSeparated := ⟨by rw [← Limits.terminal.comp_from ρ]; infer_instance⟩
  have hid : IsBirational (𝟙 V) := Stacks.Chow.isBirational_id V
  have hs (z : V) : ρ.localSubring z =
      ((𝟙 V : V ⟶ V).localSubring z).comap (dominantFunctionFieldMap ρ) := by
    rw [← localSubring_comp]
    simp only [Category.id_comp]
  exact apply_eq_apply_of_localSubring_eq hid hid
    (SetLike.coe_injective ((functionFieldEquiv hρ).surjective.preimage_injective
      (congrArg (fun S : Subring X.functionField ↦ (S : Set X.functionField))
        ((hs y).symm.trans (h.trans (hs y'))))))

end Birational

end AlgebraicGeometry.Scheme.Hom
