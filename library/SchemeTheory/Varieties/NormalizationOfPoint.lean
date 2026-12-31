/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
import SchemeTheory.GroupoidSchemes.OverField.ReducedOfStalkUnit
import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme

/-!
# The normalization of an integral closed subscheme

Let `Z` be locally of finite type over a field and `i : S ⟶ Z` an integral closed subscheme.  The
composition `S^ν ⟶ S ⟶ Z` of the normalization of `S` with `i` is a finite morphism from a normal
integral scheme which is surjective on the local rings at the generic point, and it is universal
among the morphisms from normal integral schemes which map the generic point to that of `S`.  If the
local ring of `Z` at the generic point of `S` is a field, then it is an isomorphism on local rings
there.

## Main results

* `AlgebraicGeometry.Scheme.normalizationOverField_comp_isClosedImmersion`: these properties.
* `AlgebraicGeometry.Scheme.exists_normalization_closure_singleton`: the case of the closure of a
  point.
* `AlgebraicGeometry.Scheme.isIso_stalkMap_normalizationOverField_comp`: the last statement.

## References

* [Stacks] Stacks Project, Tags 035Q and 0BXR
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {S Z : Scheme.{u}} [IsIntegral S] (f : Z ⟶ Spec (.of k))
  [LocallyOfFiniteType f] (i : S ⟶ Z) [IsClosedImmersion i]

/-- The normalization of an integral scheme locally of finite type over a field is integral. -/
theorem isIntegral_normalizationSchemeOverField (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p] :
    IsIntegral (normalizationSchemeOverField k p) :=
  isIntegral_normalizationScheme _ _

/-- The normalization of an integral scheme maps the generic point to the generic point, and is an
isomorphism on local rings there. -/
theorem normalizationOverField_genericPoint (p : S ⟶ Spec (.of k)) [LocallyOfFiniteType p] :
    haveI := isIntegral_normalizationSchemeOverField k p
    normalizationOverField k p (genericPoint _) = genericPoint S ∧
      IsIso ((normalizationOverField k p).stalkMap (genericPoint _)) := by
  have := isIntegral_normalizationSchemeOverField k p
  have h := isBirational_normalization S (finite_irreducibleComponents_of_locallyOfFiniteType k p)
  have hη : genericPoint (normalizationSchemeOverField k p) ∈
      genericPoints (normalizationSchemeOverField k p) := by
    simp [genericPoints_eq_singleton]
  exact ⟨by simpa [genericPoints_eq_singleton] using h.bijOn.1 hη, h.isIso_stalkMap _ hη⟩

/-- Let `Z` be locally of finite type over a field and `i : S ⟶ Z` an integral closed subscheme.
The composition of the normalization of `S` with `i` is a finite morphism from a normal integral
scheme which maps the generic point to that of `S` and is surjective on the local rings there; every
morphism from a normal integral scheme with the same image of the generic point factors through
it. -/
theorem normalizationOverField_comp_isClosedImmersion :
    haveI := isIntegral_normalizationSchemeOverField k (i ≫ f)
    IsNormal (normalizationSchemeOverField k (i ≫ f)) ∧
      IsFinite (normalizationOverField k (i ≫ f) ≫ i) ∧
      (normalizationOverField k (i ≫ f) ≫ i) (genericPoint _) = i (genericPoint S) ∧
      Function.Surjective ((normalizationOverField k (i ≫ f) ≫ i).stalkMap (genericPoint _)) ∧
      ∀ (W : Scheme.{u}) [IsIntegral W] [IsNormal W] (g : W ⟶ Z),
        g (genericPoint W) = i (genericPoint S) →
          ∃ g', g' ≫ normalizationOverField k (i ≫ f) ≫ i = g := by
  let hS := finite_irreducibleComponents_of_locallyOfFiniteType k (i ≫ f)
  have := isIntegral_normalizationSchemeOverField k (i ≫ f)
  have := isFinite_normalizationOverField k (i ≫ f)
  obtain ⟨hη, _⟩ := normalizationOverField_genericPoint k (i ≫ f)
  refine ⟨isNormal_normalizationScheme S hS, inferInstance, congrArg i hη, ?_, fun W _ _ g hg ↦ ?_⟩
  · rw [Hom.stalkMap_comp]
    exact (ConcreteCategory.bijective_of_isIso
      ((normalizationOverField k (i ≫ f)).stalkMap (genericPoint _))).2.comp
        (i.stalkMap_surjective _)
  obtain ⟨g₀, rfl⟩ := exists_lift_of_isClosedImmersion i g <| by
    rintro _ ⟨w, rfl⟩
    exact ((genericPoint_specializes w).map g.continuous).mem_closed
      i.isClosedEmbedding.isClosed_range (hg ▸ ⟨_, rfl⟩)
  obtain ⟨g', hg', -⟩ := existsUnique_lift_normalization hS g₀ <| by
    rintro ⟨η, hη⟩
    rw [genericPoints_eq_singleton] at hη ⊢
    obtain rfl := hη
    exact i.isClosedEmbedding.injective hg
  exact ⟨g', by rw [← hg', Category.assoc]⟩

include k f in
/-- Let `Z` be locally of finite type over a field and `z` a point of `Z`.  There is a finite
morphism `ν : T ⟶ Z` from a normal integral scheme, the normalization of the closure of `z`, which
maps the generic point of `T` to `z` and is surjective on the local rings there; every morphism from
a normal integral scheme which maps the generic point to `z` factors through `ν`. -/
theorem exists_normalization_closure_singleton (z : Z) :
    ∃ (T : Scheme.{u}) (ν : T ⟶ Z) (_ : IsIntegral T), IsNormal T ∧ IsFinite ν ∧
      ν (genericPoint T) = z ∧ Function.Surjective (ν.stalkMap (genericPoint T)) ∧
      ∀ (W : Scheme.{u}) [IsIntegral W] [IsNormal W] (g : W ⟶ Z), g (genericPoint W) = z →
        ∃ g' : W ⟶ T, g' ≫ ν = g := by
  let I := IdealSheafData.vanishingIdeal (Closeds.closure ({z} : Set Z))
  have : IsIntegral I.subscheme := IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure z
  have hI : I.subschemeι (genericPoint I.subscheme) = z :=
    IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure z
  have h := normalizationOverField_comp_isClosedImmersion k f I.subschemeι
  rw [hI] at h
  exact ⟨_, _, isIntegral_normalizationSchemeOverField k (I.subschemeι ≫ f), h⟩

/-- Let `Z` be locally of finite type over a field and `i : S ⟶ Z` an integral closed subscheme such
that the local ring of `Z` at the generic point of `S` is a field.  Then the composition of the
normalization of `S` with `i` is an isomorphism on local rings at the generic point. -/
theorem isIso_stalkMap_normalizationOverField_comp
    (h : IsField (Z.presheaf.stalk (i (genericPoint S)))) :
    haveI := isIntegral_normalizationSchemeOverField k (i ≫ f)
    IsIso ((normalizationOverField k (i ≫ f) ≫ i).stalkMap (genericPoint _)) := by
  have := isIntegral_normalizationSchemeOverField k (i ≫ f)
  obtain ⟨-, -, hη, hsurj, -⟩ := normalizationOverField_comp_isClosedImmersion k f i
  have h' : IsField (Z.presheaf.stalk
      ((normalizationOverField k (i ≫ f) ≫ i) (genericPoint _))) := hη.symm ▸ h
  let := h'.toField
  exact (ConcreteCategory.isIso_iff_bijective _).2
    ⟨((normalizationOverField k (i ≫ f) ≫ i).stalkMap (genericPoint _)).hom.injective, hsurj⟩

end AlgebraicGeometry.Scheme
