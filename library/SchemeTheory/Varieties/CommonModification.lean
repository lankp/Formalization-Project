/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Varieties.BirationalForms

import Preliminaries.CommutativeAlgebra.DeRham.WeightComparison
import SchemeTheory.Varieties.Curve.ModificationCurve

/-!
# Rational forms on two varieties with a common modification

Let `Y` and `T` be integral schemes over a field `k` and let `W` be an integral scheme with proper
birational morphisms `g₁ : W ⟶ Y` and `g₂ : W ⟶ T` over `k`.  They identify the function fields of
`Y` and `T`, and the rational `d`-forms on `Y` and `T`.  If `W` and `T` are normal and `Y` has
pseudo-rational singularities, then a canonical form on `Y` is regular at the points of codimension
one of `T`.

## Main results

* `AlgebraicGeometry.Scheme.exists_ringEquiv_addEquiv_forms`.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite

/-- Let `φ : R → K` and `ψ : R' → K` be ring homomorphisms with the same image, and let `ψ` be
injective.  Then `φ` factors through `ψ`. -/
theorem RingHom.exists_comp_eq_of_range_le {R R' K : Type*} [CommRing R] [CommRing R'] [CommRing K]
    (φ : R →+* K) {ψ : R' →+* K} (hψ : Function.Injective ψ) (h : φ.range ≤ ψ.range) :
    ∃ χ : R →+* R', ψ.comp χ = φ := by
  let e : R' ≃+* ψ.range := RingEquiv.ofBijective ψ.rangeRestrict
    ⟨fun x y hxy ↦ hψ congr(($hxy : K)), ψ.rangeRestrict_surjective⟩
  refine ⟨(e.symm : ψ.range →+* R').comp (φ.codRestrict ψ.range fun x ↦ h ⟨x, rfl⟩), ?_⟩
  ext x
  exact congr(($(e.apply_symm_apply (φ.codRestrict ψ.range (fun x ↦ h ⟨x, rfl⟩) x)) : K))

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {Y T W : Scheme.{u}} [IsIntegral Y] [IsIntegral T] [IsIntegral W]

/-- Pullback of rational forms along a birational morphism `g : W ⟶ Y`, for a given structure
morphism of `W`: it is semilinear and bijective, and if `Y` has pseudo-rational singularities, `g`
is proper and `W` is normal, then it sends a canonical form on a neighbourhood of `g y` to a form of
the local ring at `y`, for every point `y` of codimension one. -/
theorem exists_addEquiv_forms_of_isBirational (f : Y ⟶ Spec (.of k)) (s : W ⟶ Spec (.of k))
    (g : W ⟶ Y) (hs : g ≫ f = s) [IsDominant g] (hg : IsBirational g) (d : ℕ) :
    letI : Algebra k Y.functionField := algebraStalkOfField k f (genericPoint Y)
    letI : Algebra k W.functionField := algebraStalkOfField k s (genericPoint W)
    letI (y : W) : Algebra k (W.presheaf.stalk y) := algebraStalkOfField k s y
    haveI (y : W) := isScalarTower_algebraStalkOfField k s y
    ∃ p : ⋀[Y.functionField]^d Ω[Y.functionField⁄k] ≃+
        ⋀[W.functionField]^d Ω[W.functionField⁄k],
      (∀ c β, p (c • β) = g.functionFieldMap c • p β) ∧
      ([IsNormal Y] → [IsNormal W] → [LocallyOfFiniteType f] → [IsProper g] →
        HasPseudoRationalSingularities k f d → ∀ y : W, Order.coheight y = 1 →
          ∀ (U : Y.Opens) (β : ⋀[Y.functionField]^d Ω[Y.functionField⁄k]),
            g y ∈ U → genericSection Y _ U β ∈ (canonicalForms k f d).obj (op U) →
              p β ∈ KaehlerDifferential.integralForms k (W.presheaf.stalk y)
                W.functionField d) := by
  subst hs
  let : Algebra k Y.functionField := algebraStalkOfField k f (genericPoint Y)
  let : Algebra k W.functionField := algebraStalkOfField k (g ≫ f) (genericPoint W)
  refine ⟨.ofBijective _ (bijective_pullbackForms k f g d hg), pullbackForms_smul k f g d, ?_⟩
  intro _ _ _ _ h
  exact (pushforwardCanonicalForms_eq_iff k f g d hg).mp (h.pushforwardCanonicalForms_eq W g hg)

/-- Let `g : W ⟶ T` be a dominant birational morphism over `k`, `t` a point of `T` and `w` a point
of `W` such that the local rings at `t` and `w` are the same subring of the function field.  Then a
rational form on `T` is a form of the local ring at `t` if its pullback is one of the local ring
at `w`. -/
theorem mem_integralForms_of_pullbackForms_mem (f : T ⟶ Spec (.of k)) (g : W ⟶ T) [IsDominant g]
    (hg : IsBirational g) (d : ℕ) (t : T) (w : W)
    (h : (algebraMap (W.presheaf.stalk w) W.functionField).range =
      (g.functionFieldMap.hom.comp (algebraMap (T.presheaf.stalk t) T.functionField)).range) :
    letI : Algebra k T.functionField := algebraStalkOfField k f (genericPoint T)
    letI : Algebra k W.functionField := algebraStalkOfField k (g ≫ f) (genericPoint W)
    letI := algebraStalkOfField k f t
    letI := algebraStalkOfField k (g ≫ f) w
    haveI := isScalarTower_algebraStalkOfField k f t
    haveI := isScalarTower_algebraStalkOfField k (g ≫ f) w
    ∀ β, pullbackForms k f g d β ∈
        KaehlerDifferential.integralForms k (W.presheaf.stalk w) W.functionField d →
      β ∈ KaehlerDifferential.integralForms k (T.presheaf.stalk t) T.functionField d := by
  let : Algebra k T.functionField := algebraStalkOfField k f (genericPoint T)
  let : Algebra k W.functionField := algebraStalkOfField k (g ≫ f) (genericPoint W)
  let : Algebra T.functionField W.functionField := g.functionFieldMap.hom.toAlgebra
  have := isScalarTower_functionFieldMap k f g
  let := algebraStalkOfField k f t
  let := algebraStalkOfField k (g ≫ f) w
  have := isScalarTower_algebraStalkOfField k f t
  have := isScalarTower_algebraStalkOfField k (g ≫ f) w
  let : Algebra (T.presheaf.stalk t) W.functionField :=
    (g.functionFieldMap.hom.comp (algebraMap (T.presheaf.stalk t) T.functionField)).toAlgebra
  have : IsScalarTower (T.presheaf.stalk t) T.functionField W.functionField :=
    .of_algebraMap_eq' rfl
  have : IsScalarTower k (T.presheaf.stalk t) W.functionField := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k T.functionField W.functionField,
      IsScalarTower.algebraMap_apply k (T.presheaf.stalk t) T.functionField,
      ← IsScalarTower.algebraMap_apply (T.presheaf.stalk t) T.functionField W.functionField]
  intro β hβ
  obtain ⟨x, hx⟩ := (KaehlerDifferential.integralForms_congr k W.functionField d
    (R := W.presheaf.stalk w) (R' := T.presheaf.stalk t) (congrArg SetLike.coe h)).subset hβ
  refine ⟨x, (bijective_pullbackForms k f g d hg).1 (.trans ?_ hx)⟩
  exact KaehlerDifferential.mapExteriorPower_mapExteriorPower k (T.presheaf.stalk t)
    T.functionField W.functionField d x

/-- Let `W` be an integral scheme with proper birational morphisms `g₁ : W ⟶ Y` and `g₂ : W ⟶ T`
over `k` to integral schemes.  They induce an isomorphism `θ` of the function fields of `Y` and `T`
and a semilinear isomorphism `ρ` of the rational `d`-forms.  If `Y` has pseudo-rational
singularities, `W` and `T` are normal and `T` is of finite type, then for every point `t` of
codimension one of `T` there is a point `w` of `W` over `t` with the same local ring such that `ρ`
sends the canonical forms near `g₁ w` to forms of the local ring at `t`. -/
theorem exists_ringEquiv_addEquiv_forms (f₁ : Y ⟶ Spec (.of k)) (f₂ : T ⟶ Spec (.of k))
    (g₁ : W ⟶ Y) (g₂ : W ⟶ T) (h : g₁ ≫ f₁ = g₂ ≫ f₂) [IsDominant g₁] [IsDominant g₂]
    (hg₁ : IsBirational g₁) (hg₂ : IsBirational g₂) [IsProper g₁] [IsProper g₂] [IsNormal Y]
    [IsNormal W] [IsNormal T] [LocallyOfFiniteType f₁] [LocallyOfFiniteType f₂] (d : ℕ)
    (hY : HasPseudoRationalSingularities k f₁ d) :
    letI : Algebra k Y.functionField := algebraStalkOfField k f₁ (genericPoint Y)
    letI : Algebra k T.functionField := algebraStalkOfField k f₂ (genericPoint T)
    letI (t : T) : Algebra k (T.presheaf.stalk t) := algebraStalkOfField k f₂ t
    haveI (t : T) := isScalarTower_algebraStalkOfField k f₂ t
    ∃ (θ : Y.functionField ≃+* T.functionField)
      (ρ : ⋀[Y.functionField]^d Ω[Y.functionField⁄k] ≃+ ⋀[T.functionField]^d Ω[T.functionField⁄k]),
      (∀ c, g₂.functionFieldMap (θ c) = g₁.functionFieldMap c) ∧
      (∀ c β, ρ (c • β) = θ c • ρ β) ∧
      ∀ t : T, Order.coheight t = 1 → ∃ (w : W) (χ : W.presheaf.stalk w →+* T.presheaf.stalk t),
        IsLocalHom χ ∧ g₂ w = t ∧ (∀ r, g₂.functionFieldMap (algebraMap _ T.functionField (χ r)) =
          algebraMap _ W.functionField r) ∧
        ∀ (U : Y.Opens) (β : ⋀[Y.functionField]^d Ω[Y.functionField⁄k]),
          g₁ w ∈ U → genericSection Y _ U β ∈ (canonicalForms k f₁ d).obj (op U) →
            ρ β ∈ KaehlerDifferential.integralForms k (T.presheaf.stalk t) T.functionField d := by
  let : Algebra k Y.functionField := algebraStalkOfField k f₁ (genericPoint Y)
  let : Algebra k T.functionField := algebraStalkOfField k f₂ (genericPoint T)
  let : Algebra k W.functionField := algebraStalkOfField k (g₂ ≫ f₂) (genericPoint W)
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian f₂
  obtain ⟨p₁, hp₁, hp₁'⟩ := exists_addEquiv_forms_of_isBirational k f₁ (g₂ ≫ f₂) g₁ h hg₁ d
  let p₂ := AddEquiv.ofBijective _ (bijective_pullbackForms k f₂ g₂ d hg₂)
  let θ₁ := RingEquiv.ofBijective g₁.functionFieldMap.hom
    ⟨g₁.functionFieldMap.hom.injective, hg₁.surjective_functionFieldMap⟩
  let θ₂ := RingEquiv.ofBijective g₂.functionFieldMap.hom
    ⟨g₂.functionFieldMap.hom.injective, hg₂.surjective_functionFieldMap⟩
  have hθ (c) : g₂.functionFieldMap ((θ₁.trans θ₂.symm) c) = g₁.functionFieldMap c :=
    θ₂.apply_symm_apply _
  refine ⟨θ₁.trans θ₂.symm, p₁.trans p₂.symm, hθ, fun c β ↦ ?_, fun t ht ↦ ?_⟩
  · refine p₂.symm_apply_eq.mpr ((hp₁ c β).trans ?_)
    refine .trans ?_ (pullbackForms_smul k f₂ g₂ d _ _).symm
    rw [hθ]
    exact congrArg _ (p₂.apply_symm_apply _).symm
  · obtain ⟨w, hw, hwt, hrange⟩ := exists_range_algebraMap_stalk_eq g₂ hg₂ t ht
    have hinj : Function.Injective
        (g₂.functionFieldMap.hom.comp (algebraMap (T.presheaf.stalk t) T.functionField)) :=
      g₂.functionFieldMap.hom.injective.comp (IsFractionRing.injective _ _)
    obtain ⟨χ, hχ⟩ := RingHom.exists_comp_eq_of_range_le _ hinj hrange.le
    have hsurj : Function.Surjective χ := fun r ↦ by
      obtain ⟨r', hr'⟩ := hrange.ge ⟨r, rfl⟩
      exact ⟨r', hinj ((congr($hχ r')).trans hr')⟩
    refine ⟨w, χ, hsurj.isLocalHom, hwt, fun r ↦ congr($hχ r), fun U β hU hβ ↦ ?_⟩
    refine mem_integralForms_of_pullbackForms_mem k f₂ g₂ hg₂ d t w hrange _ ?_
    have h₂ : pullbackForms k f₂ g₂ d (p₂.symm (p₁ β)) = p₁ β := p₂.apply_symm_apply _
    exact h₂ ▸ hp₁' hY w hw U β hU hβ

end AlgebraicGeometry.Scheme
