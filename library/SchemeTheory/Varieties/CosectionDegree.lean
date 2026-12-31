/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Curve.Degree

import SchemeTheory.Varieties.Curve.SectionDegree

/-!
# The degree on a curve of a module with a map to the structure sheaf

Let `Λ : M ⟶ 𝒪_Z` be a morphism of modules on a scheme `Z` and `C ⟶ Z` a morphism from a proper
curve over a field such that the pullback of `M` to `C` is invertible.  If `Λ` is surjective at the
image of a point of `C`, and all its values vanish at the image of another point of `C`, then the
pullback of `M` has negative degree.

## Main results

* `AlgebraicGeometry.Scheme.Modules.pullback_map_comp_pullbackUnitIso_hom_eq_zero_iff`: the pullback
  of `Λ` is zero if and only if the pullbacks of all its values are.
* `AlgebraicGeometry.invertibleCurveDegree_neg_of_cosection`: the degree is negative.

## References

* [Stacks Project, Tag 0B40](https://stacks.math.columbia.edu/tag/0B40)

## Tags

degree, curve, invertible sheaf
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

/-- Let `g : X ⟶ Y` be a morphism of schemes and `Λ : M ⟶ 𝒪_Y` a morphism of modules.  The morphism
`g^* M ⟶ 𝒪_X` given by `Λ` is zero if and only if the pullbacks along `g` of the functions `Λ(s)`
are zero, for all sections `s` of `M`. -/
theorem Scheme.Modules.pullback_map_comp_pullbackUnitIso_hom_eq_zero_iff {X Y : Scheme.{u}}
    (g : X ⟶ Y) {M : Y.Modules} (Λ : M ⟶ Y.unitModule) :
    (pullback g).map Λ ≫ (Scheme.Modules.pullbackUnitIso g).hom = 0 ↔
      ∀ (V : Y.Opens) (s : Γ(M, V)), g.app V (Λ.app V s) = 0 := by
  rw [← ((pullbackPushforwardAdjunction g).homEquiv _ _).injective.eq_iff,
    Adjunction.homEquiv_naturality_left, Scheme.Modules.pullbackUnitIso_homEquiv]
  have h0 : (pullbackPushforwardAdjunction g).homEquiv _ _ (0 : (pullback g).obj M ⟶ X.unitModule) =
      0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, Limits.comp_zero]
  rw [h0]
  refine ⟨fun h V s ↦ congr(($h).app V s), fun h ↦ ?_⟩
  ext V s
  exact h V s

variable {X Y : Scheme.{u}} (g : X ⟶ Y) {M : Y.Modules} (Λ : M ⟶ Y.unitModule)

/-- If some value of `Λ : M ⟶ 𝒪_Y` is invertible at the image of a point of `X`, then the pullback
`g^* M ⟶ 𝒪_X` of `Λ` is not zero. -/
theorem Scheme.Modules.pullback_map_comp_pullbackUnitIso_hom_ne_zero {x : X} {V : Y.Opens}
    (s : Γ(M, V)) (hs : g x ∈ Y.basicOpen (Λ.app V s : Γ(Y, V))) :
    (pullback g).map Λ ≫ (Scheme.Modules.pullbackUnitIso g).hom ≠ 0 := by
  intro h
  let a : Γ(Y, V) := Λ.app V s
  have h1 : g.app V a = 0 :=
    (Scheme.Modules.pullback_map_comp_pullbackUnitIso_hom_eq_zero_iff g Λ).1 h V s
  have h2 : x ∈ g ⁻¹ᵁ Y.basicOpen a := hs
  rw [Scheme.preimage_basicOpen, h1, Scheme.basicOpen_zero] at h2
  exact h2

/-- If all values of `Λ : M ⟶ 𝒪_Y` vanish at the image of a point of `X`, then the pullback
`g^* M ⟶ 𝒪_X` of `Λ` is not an isomorphism. -/
theorem Scheme.Modules.not_isIso_pullback_map_comp_pullbackUnitIso_hom {x : X}
    (h : ∀ (V : Y.Opens) (s : Γ(M, V)), g x ∉ Y.basicOpen (Λ.app V s : Γ(Y, V))) :
    ¬ IsIso ((pullback g).map Λ ≫ (Scheme.Modules.pullbackUnitIso g).hom) := by
  intro hiso
  let p := X.fromSpecResidueField x
  have h1 : (pullback (p ≫ g)).map Λ ≫ (Scheme.Modules.pullbackUnitIso (p ≫ g)).hom = 0 := by
    refine (Scheme.Modules.pullback_map_comp_pullbackUnitIso_hom_eq_zero_iff _ Λ).2 fun V s ↦ ?_
    let a : Γ(Y, V) := Λ.app V s
    refine (basicOpen_eq_bot_iff ((p ≫ g).app V a)).1 ?_
    rw [← Scheme.preimage_basicOpen]
    refine eq_bot_iff.2 fun q hq ↦ h V s ?_
    have h2 : p q = x := X.fromSpecResidueField_apply x q
    have h3 : (p ≫ g) q = g x := by rw [Scheme.Hom.comp_apply, h2]
    exact h3 ▸ hq
  have h1' := (pullbackComp p g).inv.naturality Λ
  rw [← Scheme.Modules.pullbackUnitIso_comp, reassoc_of% h1', Preadditive.IsIso.comp_left_eq_zero,
    ← Functor.map_comp_assoc] at h1
  have h2 : (Scheme.Modules.pullbackUnitIso p).hom = 0 := by
    rwa [Preadditive.IsIso.comp_left_eq_zero] at h1
  have h3 : IsIso (0 : (pullback p).obj X.unitModule ⟶ (Spec (X.residueField x)).unitModule) :=
    h2 ▸ inferInstance
  have h4 := (Limits.isIsoZeroEquiv _ _ h3).2
  have h5 : (1 : Γ(Spec (X.residueField x), ⊤)) = 0 :=
    congr(Hom.app $h4 ⊤ (1 : Γ(Spec (X.residueField x), ⊤)))
  exact one_ne_zero h5

/-- Let `g : C ⟶ Y` be a morphism from a proper curve over a field and `Λ : M ⟶ 𝒪_Y` a morphism of
modules such that the pullback of `M` to `C` is an invertible module `N`.  If a value of `Λ` is
invertible at the image of a point of `C` and all values of `Λ` vanish at the image of another
point, then `N` has negative degree [Stacks, Tag 0B40]. -/
theorem invertibleCurveDegree_neg_of_cosection (k : Type u) [Field k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsCurve k f] [IsProper f] (g : C ⟶ Y)
    (N : C.Modules) [DCAG.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.property N]
    (e : (Scheme.Modules.pullback g).obj M ≅ N) {x x' : C} {V : Y.Opens} (s : Γ(M, V))
    (hs : g x ∈ Y.basicOpen (Λ.app V s : Γ(Y, V)))
    (h : ∀ (V : Y.Opens) (s : Γ(M, V)), g x' ∉ Y.basicOpen (Λ.app V s : Γ(Y, V))) :
    invertibleCurveDegree k f (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le N < 0 := by
  have : DCAG.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.property C.unitModule :=
    DCAG.SheafOfModules.isInvertible_unit _ _
  let φ := (Scheme.Modules.pullback g).map Λ ≫ (Scheme.Modules.pullbackUnitIso g).hom
  have hφ : e.inv ≫ φ ≠ 0 := by
    rw [Ne, Preadditive.IsIso.comp_left_eq_zero]
    exact Scheme.Modules.pullback_map_comp_pullbackUnitIso_hom_ne_zero g Λ s hs
  have h0 := invertibleCurveDegree_eq_zero_of_iso_unit k f
    (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f)).le C.unitModule (Iso.refl _)
  refine lt_of_le_of_ne (h0 ▸ invertibleCurveDegree_le_of_hom_ne_zero k f _ N C.unitModule _ hφ)
    fun hN ↦ ?_
  have := isIso_of_invertibleCurveDegree_eq_of_hom_ne_zero k f _ N C.unitModule _ hφ
    (hN.trans h0.symm)
  exact Scheme.Modules.not_isIso_pullback_map_comp_pullbackUnitIso_hom g Λ h
    (IsIso.of_isIso_comp_left e.inv φ)

end AlgebraicGeometry
