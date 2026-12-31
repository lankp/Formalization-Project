/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.DimensionFormula.FunctionField
public import SchemeTheory.PropertiesOfSchemes.Normal

import SchemeTheory.MorphismsOfSchemes.Integral.GenericFibrePoint
import SchemeTheory.Varieties.FunctionField.FieldPoint
import SchemeTheory.Varieties.NormalizationOfPoint

/-!
# The common normalization of the closure of a point with values in a function field

Let `P` be a scheme over a field with morphisms to `Y` and `Z`, and `a` a point of `P` with values
in the function field of `Y`, which is the generic point on `Y` and an isomorphism from a local ring
on `Z`.  The normalization of the closure of `a` is a modification of `Y` and of the normalization
of the closure of the image of `a` in `Z`.

## Main results

* `DCAG.FieldKernels.exists_common_normalization`.
* `DCAG.FieldKernels.exists_extension_stalk`: extension of `a` to the local rings of the
  second normalization.
-/

@[expose] public section

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open IsLocalRing (closedPoint)

namespace DCAG.FieldKernels

/-- A morphism which takes the generic point to the generic point is dominant. -/
private theorem isDominant_of_apply_genericPoint_eq {W T : Scheme.{u}} [IsIntegral W] [IsIntegral T]
    (g : W ⟶ T) (h : g (genericPoint W) = genericPoint T) : IsDominant g := ⟨by
  refine dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset ?_)
  rw [← (genericPoint_spec T).def]
  exact closure_mono (Set.singleton_subset_iff.mpr ⟨_, h⟩)⟩

/-- The maps of the local rings in a commutative square, over the generic points. -/
private theorem stalkMap_comp_functionFieldMap_eq {P Y Z T W : Scheme.{u}} [IsIntegral Y]
    [IsIntegral T] [IsIntegral W] (p₂ : P ⟶ Z) (π : T ⟶ Z)
    (ε : Z.presheaf.stalk (π (genericPoint T)) ⟶ Y.functionField) (a : Spec Y.functionField ⟶ P)
    (ha₂ : a ≫ p₂ = Spec.map ε ≫ Z.fromSpecStalk (π (genericPoint T))) {ν : W ⟶ P} {g₂ : W ⟶ T}
    [IsDominant g₂] {e : Y.functionField ⟶ W.functionField}
    (hae : Spec.map e ≫ a = W.fromSpecStalk (genericPoint W) ≫ ν) (hg₂ : g₂ ≫ π = ν ≫ p₂) :
    π.stalkMap (genericPoint T) ≫ g₂.functionFieldMap = ε ≫ e := by
  refine Spec.map_injective ((cancel_mono (Z.fromSpecStalk (π (genericPoint T)))).mp ?_)
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    SpecMap_stalkMap_fromSpecStalk, ← ha₂, ← Category.assoc (Spec.map e), hae, Category.assoc,
    ← hg₂, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ π) (functionFieldMap_fromSpecStalk g₂)

/-- **The common normalization.**  Let `Y` be integral and `P` locally of finite type over a field,
let `p₁ : P ⟶ Y` and `p₂ : P ⟶ Z` be morphisms and `a` a point of `P` with values in the function
field of `Y` which is the generic point on `Y` and an isomorphism `ε` from a local ring on `Z`.  Let
`π : T ⟶ Z` be the normalization of the closure of the image of `a`.  Then there is a finite
morphism `ν : W ⟶ P` from a normal integral scheme such that `ν ≫ p₁` is birational and `ν ≫ p₂`
factors through a birational morphism to `T`, with function fields identified by `a`. -/
theorem exists_common_normalization (k : Type u) [Field k] {P Y Z T : Scheme.{u}}
    (f : P ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IsIntegral Y] [IsIntegral T] (p₁ : P ⟶ Y)
    (p₂ : P ⟶ Z) (π : T ⟶ Z) [IsFinite π]
    (hπ : Function.Surjective (π.stalkMap (genericPoint T)))
    (hT : ∀ (W : Scheme.{u}) [IsIntegral W] [IsNormal W] (g : W ⟶ Z),
      g (genericPoint W) = π (genericPoint T) → ∃ g' : W ⟶ T, g' ≫ π = g)
    (ε : Z.presheaf.stalk (π (genericPoint T)) ⟶ Y.functionField) [IsIso ε]
    (a : Spec Y.functionField ⟶ P) (ha₁ : a ≫ p₁ = Y.fromSpecStalk (genericPoint Y))
    (ha₂ : a ≫ p₂ = Spec.map ε ≫ Z.fromSpecStalk (π (genericPoint T))) :
    IsIso (π.stalkMap (genericPoint T)) ∧
    ∃ (W : Scheme.{u}) (ν : W ⟶ P) (g₂ : W ⟶ T) (_ : IsIntegral W) (_ : IsDominant (ν ≫ p₁))
      (_ : IsDominant g₂) (e : Y.functionField ⟶ W.functionField), IsNormal W ∧ IsFinite ν ∧
      IsBirational (ν ≫ p₁) ∧ IsBirational g₂ ∧ g₂ ≫ π = ν ≫ p₂ ∧ IsIso e ∧
      Spec.map e ≫ a = W.fromSpecStalk (genericPoint W) ≫ ν ∧ (ν ≫ p₁).functionFieldMap = e ∧
      IsIso g₂.functionFieldMap ∧ π.stalkMap (genericPoint T) ≫ g₂.functionFieldMap = ε ≫ e := by
  obtain ⟨W, ν, _, _, _, hν₀, hν, -⟩ := exists_normalization_closure_singleton k f
    (a (closedPoint Y.functionField))
  obtain ⟨e, _, hae⟩ := exists_isIso_comp_eq_of_surjective_stalkClosedPointTo
    (K := Y.functionField) (L := W.functionField) a (W.fromSpecStalk (genericPoint W) ≫ ν)
    (surjective_stalkClosedPointTo_of_comp_eq ha₁)
    (surjective_stalkClosedPointTo_fromSpecStalk_comp ν hν)
    ((congrArg ν W.fromSpecStalk_closedPoint).trans hν₀)
  obtain ⟨_, hb₁, he₁⟩ := isDominant_and_isBirational_of_fromSpecStalk_comp_eq (ν ≫ p₁) e <| by
    rw [← ha₁, ← Category.assoc, ← Category.assoc, hae]
  have hη : p₂ (ν (genericPoint W)) = π (genericPoint T) :=
    (congrArg p₂ hν₀).trans (apply_closedPoint_eq_of_comp_eq a p₂ ε ha₂)
  obtain ⟨g₂, hg₂⟩ := hT W (ν ≫ p₂) hη
  have hgen : g₂ (genericPoint W) = genericPoint T :=
    (eq_of_specializes_of_base_eq_of_isIntegralHom π (genericPoint_specializes _)
      (hη.symm.trans congr($hg₂.symm (genericPoint W)))).symm
  have : IsDominant g₂ := isDominant_of_apply_genericPoint_eq g₂ hgen
  have hcomp : π.stalkMap (genericPoint T) ≫ g₂.functionFieldMap = ε ≫ e :=
    stalkMap_comp_functionFieldMap_eq p₂ π ε a ha₂ hae hg₂
  have : IsIso (π.stalkMap (genericPoint T) ≫ g₂.functionFieldMap) :=
    hcomp ▸ inferInstance
  have : IsIso (π.stalkMap (genericPoint T)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr ⟨.of_comp (f := g₂.functionFieldMap)
      ((ConcreteCategory.bijective_of_isIso (π.stalkMap _ ≫ g₂.functionFieldMap)).1), hπ⟩
  have : IsIso g₂.functionFieldMap := IsIso.of_isIso_comp_left (π.stalkMap (genericPoint T)) _
  obtain ⟨_, hb₂, -⟩ := isDominant_and_isBirational_of_fromSpecStalk_comp_eq g₂ g₂.functionFieldMap
    (functionFieldMap_fromSpecStalk g₂).symm
  exact ⟨inferInstance, W, ν, g₂, inferInstance, inferInstance, inferInstance, e, inferInstance,
    inferInstance, hb₁, hb₂, hg₂, inferInstance, hae, he₁, inferInstance, hcomp⟩

/-- Let `W` be integral and `ν : W ⟶ P` a morphism which on the function fields is a point `a` of
`P` with values in a field `K`.  If the local ring at a point `w` maps by a local homomorphism to a
local ring `R` in `K`, compatibly with the maps to the function field of `W`, then `a` extends to a
morphism from `Spec R` which maps the closed point to `ν w`. -/
theorem exists_extension_of_isLocalHom {W P : Scheme.{u}} [IsIntegral W] (ν : W ⟶ P)
    {K : CommRingCat.{u}} (e : K ⟶ W.functionField) [IsIso e] (a : Spec K ⟶ P)
    (hae : Spec.map e ≫ a = W.fromSpecStalk (genericPoint W) ≫ ν) {R : CommRingCat.{u}}
    [IsLocalRing R] (j : R ⟶ K) (w : W) (χ : W.presheaf.stalk w ⟶ R) [IsLocalHom χ.hom]
    (hχ : χ ≫ j ≫ e = W.presheaf.stalkSpecializes (genericPoint_specializes w)) :
    ∃ g : Spec R ⟶ P, Spec.map j ≫ g = a ∧ g (closedPoint R) = ν w := by
  refine ⟨Spec.map χ ≫ W.fromSpecStalk w ≫ ν, ?_, ?_⟩
  · rw [← cancel_epi (Spec.map e), hae, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
      hχ, SpecMap_stalkSpecializes_fromSpecStalk_assoc]
  · exact congrArg ν (apply_closedPoint_eq_of_comp_eq (Spec.map χ) (W.fromSpecStalk w) χ rfl)

/-- Let `ν : W ⟶ P` be a morphism from an integral scheme which on the function fields is a point
`a` of `P` with values in the function field `K` of `Y`, and let `g₂ : W ⟶ T` be a morphism of
integral schemes which is an isomorphism on the function fields.  If the local ring of `W` at `w`
maps to that of `T` at `t` by a local homomorphism, compatibly with the function fields, then the
local ring at `t` has the fraction field `K`, and `a` extends to a morphism from its spectrum which
maps the closed point to `ν w`. -/
theorem exists_extension_stalk {W P T Y : Scheme.{u}} [IsIntegral W] [IsIntegral T] [IsIntegral Y]
    (ν : W ⟶ P) (g₂ : W ⟶ T) [IsDominant g₂] [IsIso g₂.functionFieldMap]
    (e : Y.functionField ⟶ W.functionField) [IsIso e] (a : Spec Y.functionField ⟶ P)
    (hae : Spec.map e ≫ a = W.fromSpecStalk (genericPoint W) ≫ ν) (t : T) (w : W)
    (χ : W.presheaf.stalk w →+* T.presheaf.stalk t) [IsLocalHom χ]
    (hχ : ∀ r, g₂.functionFieldMap (algebraMap _ T.functionField (χ r)) =
      algebraMap _ W.functionField r) :
    ∃ (_ : Algebra (T.presheaf.stalk t) Y.functionField) (g : Spec (T.presheaf.stalk t) ⟶ P),
      IsFractionRing (T.presheaf.stalk t) Y.functionField ∧
      (∀ r : T.presheaf.stalk t, e (algebraMap _ Y.functionField r) =
        g₂.functionFieldMap (algebraMap _ T.functionField r)) ∧
      Spec.map (CommRingCat.ofHom (algebraMap (T.presheaf.stalk t) Y.functionField)) ≫ g = a ∧
      g (closedPoint _) = ν w := by
  let q : T.functionField ≃+* Y.functionField :=
    (asIso (g₂.functionFieldMap ≫ inv e)).commRingCatIsoToRingEquiv
  have hq (c) : e (q c) = g₂.functionFieldMap c :=
    congr($(show (g₂.functionFieldMap ≫ inv e) ≫ e = g₂.functionFieldMap by simp) c)
  let : Algebra (T.presheaf.stalk t) Y.functionField :=
    (q.toRingHom.comp (algebraMap _ T.functionField)).toAlgebra
  obtain ⟨g, hga, hgc⟩ := exists_extension_of_isLocalHom ν e a hae
    (CommRingCat.ofHom (algebraMap (T.presheaf.stalk t) Y.functionField)) w (CommRingCat.ofHom χ)
      <| by
        ext r
        exact (hq _).trans (hχ r)
  exact ⟨inferInstance, g, IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors _)
    (AlgEquiv.ofRingEquiv (f := q) fun r ↦ rfl :
      T.functionField ≃ₐ[T.presheaf.stalk t] Y.functionField), fun r ↦ hq _, hga, hgc⟩

end DCAG.FieldKernels
