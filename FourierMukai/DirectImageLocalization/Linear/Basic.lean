/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.Linear.Defs

/-!
# Multiplication by functions of the base and derived pullbacks

Let `f : Y ⟶ Spec R` be a morphism from an algebraic space.  Multiplication by `r ∈ R` on
`Lf^*K ⊗^L C` is induced by multiplication by `r` on `K ∈ D(R)`.  For a morphism `φ : V ⟶ Y` the
derived pullback `Lφ^*` sends multiplication by `r` to multiplication by `r`.

## Main results

* `FourierMukai.DirectImageLocalization.linear_smul_eq`: `r • φ` is multiplication by `r` followed
  by `φ`.
* `FourierMukai.DirectImageLocalization.tensor_map_pullAffine_smul_id_comp`: multiplication by `r`
  on an object isomorphic to `Lf^*K ⊗^L C`.
* `FourierMukai.DirectImageLocalization.pull_map_mulNatTrans_app`: the compatibility with `Lφ^*`.
* `FourierMukai.DirectImageLocalization.pull_map_mulNatTrans_app_of_iso`: the criterion for the
  compatibility of `Lq^*` with multiplication by `r` and `s`.

## References

* [Lan26m] P. Lank, §2.4, before Lemma 2.15.

## Tags

linear category, derived pullback, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver MonoidalCategory DerivedCategory.DerivedTensor
open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.BaseChange

namespace FourierMukai.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] {Y : AlgebraicSpaces B S hS}
  (f : Y ⟶ Affine.space U)

/-- The product `r • φ` is multiplication by `r` followed by `φ`. -/
theorem linear_smul_eq {C C' : D B S hS Y} (r : Γ((toScheme B S hS).obj U, ⊤)) (φ : C ⟶ C') :
    letI := linear f
    r • φ = (mulNatTrans f r).app C ≫ φ := rfl

/-- Let `l : I ⊗ Z ≅ Z` be natural in `Z`, let `N` be the endomorphism of the identity functor that
an endomorphism `a` of `I` induces, and let `k : I ⊗ X ≅ X` carry `a` to `x`.  Then `N` is
`x ⊗ C` on `X ⊗ C`. -/
private theorem whiskerRight_eq_app {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {I X : 𝒞}
    (l : (curriedTensor 𝒞).obj I ≅ 𝟭 𝒞) (a : I ⟶ I) {x : X ⟶ X} (k : I ⊗ X ≅ X)
    (h : a ▷ X ≫ k.hom = k.hom ≫ x) (C : 𝒞) :
    x ▷ C = (l.inv ≫ (curriedTensor 𝒞).map a ≫ l.hom).app (X ⊗ C) := by
  let N := l.inv ≫ (curriedTensor 𝒞).map a ≫ l.hom
  have h₁ (Z : 𝒞) : N.app (I ⊗ Z) = a ▷ Z := by
    have h₂ := N.naturality (l.hom.app Z)
    have h₃ : l.hom.app Z ≫ N.app Z = a ▷ Z ≫ l.hom.app Z := by
      simp [N]
    rw [← cancel_mono (l.hom.app Z)]
    exact h₂.symm.trans h₃
  let w : I ⊗ X ⊗ C ≅ X ⊗ C := (α_ I X C).symm ≪≫ whiskerRightIso k C
  have h₄ := N.naturality w.hom
  have h₅ : a ▷ (X ⊗ C) ≫ w.hom = w.hom ≫ x ▷ C := by
    simp only [w, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc,
      whiskerRight_tensor, Iso.hom_inv_id_assoc, ← comp_whiskerRight, h]
  rw [← cancel_epi w.hom]
  exact h₅.symm.trans ((congrArg (· ≫ w.hom) (h₁ _)).symm.trans h₄.symm)

/-- Multiplication by `r` on an object `C'` with an isomorphism `w : Lf^*K ⊗^L C ≅ C'` is given by
multiplication by `r` on `K`. -/
theorem tensor_map_pullAffine_smul_id_comp
    (K : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))) {C C' : D B S hS Y}
    (w : ((tensor Y).obj ((pullAffine f).obj K)).obj C ⟶ C')
    (r : Γ((toScheme B S hS).obj U, ⊤)) :
    ((tensor Y).map ((pullAffine f).map (r • 𝟙 K))).app C ≫ w =
      w ≫ (mulNatTrans f r).app C' := by
  let := Mates.monoidalD Y
  obtain ⟨k, hk⟩ := exists_iso_tensor_map_pullAffine_smul_id f K
  have h := whiskerRight_eq_app (tensorPullAffineUnitIso f)
    ((pullAffine f).map (r • 𝟙 (𝟙_ _))) k (hk r) C
  exact (congrArg (· ≫ w) h).trans ((mulNatTrans f r).naturality w).symm

private theorem map_conj_eq {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟) {X C : 𝒞}
    (l : X ≅ C) {a : X ⟶ X} {Z : 𝒟} (e : F.obj X ≅ Z) {b : Z ⟶ Z} {N : F.obj C ⟶ F.obj C}
    (h : F.map a ≫ e.hom = e.hom ≫ b)
    (h' : b ≫ e.inv ≫ F.map l.hom = (e.inv ≫ F.map l.hom) ≫ N) :
    F.map (l.inv ≫ a ≫ l.hom) = N := by
  have h₁ : F.map a = e.hom ≫ b ≫ e.inv := by rw [← reassoc_of% h, e.hom_inv_id, Category.comp_id]
  rw [F.map_comp, F.map_comp, h₁, Category.assoc, Category.assoc, h', Category.assoc,
    e.hom_inv_id_assoc, ← F.map_comp_assoc, l.inv_hom_id, F.map_id, Category.id_comp]

/-- Let `f : Y ⟶ Spec R`, `f' : Y' ⟶ Spec R'` and `q : Y' ⟶ Y` be morphisms, `r ∈ R` and `s ∈ R'`.
If an isomorphism `Lq^*(Lf^*R ⊗^L C) ≅ L(f')^*K ⊗^L Lq^*C` carries multiplication by `r` on `R` to
multiplication by `s` on `K ∈ D(R')`, then `Lq^*` sends multiplication by `r` on `C` to
multiplication by `s` on `Lq^*C`. -/
theorem pull_map_mulNatTrans_app_of_iso {U' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U')] {Y' : AlgebraicSpaces B S hS}
    (f' : Y' ⟶ Affine.space U') (q : Y' ⟶ Y) (C : D B S hS Y)
    {r : Γ((toScheme B S hS).obj U, ⊤)} {s : Γ((toScheme B S hS).obj U', ⊤)}
    {K : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U', ⊤))}
    (e : (pull q).obj (((tensor Y).obj ((pullAffine f).obj (𝟙_ _))).obj C) ≅
      ((tensor Y').obj ((pullAffine f').obj K)).obj ((pull q).obj C))
    (he : (pull q).map (((tensor Y).map ((pullAffine f).map (r • 𝟙 (𝟙_ _)))).app C) ≫ e.hom =
      e.hom ≫ ((tensor Y').map ((pullAffine f').map (s • 𝟙 K))).app ((pull q).obj C)) :
    (pull q).map ((mulNatTrans f r).app C) = (mulNatTrans f' s).app ((pull q).obj C) :=
  map_conj_eq (pull q) ((tensorPullAffineUnitIso f).app C) e he
    (tensor_map_pullAffine_smul_id_comp f' K _ s)

/-- The derived pullback `Lφ^*` sends multiplication by `r` on `C ∈ D(Y)` to multiplication by `r`
on `Lφ^*C`. -/
theorem pull_map_mulNatTrans_app {V : AlgebraicSpaces B S hS} (φ : V ⟶ Y) (C : D B S hS Y)
    (r : Γ((toScheme B S hS).obj U, ⊤)) :
    (pull φ).map ((mulNatTrans f r).app C) = (mulNatTrans (φ ≫ f) r).app ((pull φ).obj C) := by
  obtain ⟨e, he⟩ := exists_iso_pull_tensor_pullAffine f φ C
  exact pull_map_mulNatTrans_app_of_iso f (φ ≫ f) φ C (e _) (he (r • 𝟙 (𝟙_ _)))

end FourierMukai.DirectImageLocalization
