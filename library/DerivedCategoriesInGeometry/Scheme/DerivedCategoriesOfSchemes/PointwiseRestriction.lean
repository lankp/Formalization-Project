/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/PointwiseRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePointwiseRingChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoverRepresentatives
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoverStep
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TensorBaseChange.StalkLocalization
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompIsoLeftApp

/-!
# The pointwise base change condition on open subschemes

Let `X' = X ×_S S'` be a Cartesian square of schemes, `K ∈ D(𝒪_X)`, `K' ∈ D(𝒪_{X'})` and `φ :
L(g')^*K ⟶ K'`. If a second Cartesian square maps to it by open immersions, then the map on the
cohomology of stalks (`AlgebraicGeometry.baseChangeCohomologyMap`, [Stacks, Tag 0DJ7]) of the second
square is invertible at a point if that of the first is invertible at its image. So the condition
that these maps are invertible at all points restricts to opens.

## Main results

* `AlgebraicGeometry.isIso_baseChangeCohomologyMap_comp_left`: restriction to an open of `X'`.
* `AlgebraicGeometry.isIso_baseChangeCohomologyMap_restrict_source`: restriction to opens of `X`,
  `S` and `S'`.
* `AlgebraicGeometry.isIso_baseChangeCohomologyMap_pullDatum`: both together.

## References

* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
* [Stacks Project, Tag 0DJ8](https://stacks.math.columbia.edu/tag/0DJ8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open RingTheory.TorIndependence CochainComplex.DerivedExtensionScalars
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces DCAG.DerivedPullback.Composition

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}

section RingMaps

variable {R A R' B : Type u} [CommRing R] [CommRing A] [CommRing R'] [CommRing B]

variable {r : R →+* A} {s : R →+* R'} {a : A →+* B} {b : R' →+* B} {h : a.comp r = b.comp s}

/-- The condition `IsIsoBaseChange` is invariant under isomorphisms of `K` and `E`. -/
private theorem isIsoBaseChange_iff_of_iso {K₁ K₂ : DerivedCategory (ModuleCat.{u} A)}
    {E₁ E₂ : DerivedCategory (ModuleCat.{u} B)} (θ : K₁ ≅ K₂) (ψ : E₁ ≅ E₂)
    (φ₁ : (totalDerivedExtensionScalars.{u, u, u} a).functor.obj K₁ ⟶ E₁)
    (φ₂ : (totalDerivedExtensionScalars.{u, u, u} a).functor.obj K₂ ⟶ E₂)
    (hφ : (totalDerivedExtensionScalars.{u, u, u} a).functor.map θ.hom ≫ φ₂ = φ₁ ≫ ψ.hom)
    (n : ℤ) : IsIsoBaseChange r s a b h K₁ E₁ φ₁ n ↔ IsIsoBaseChange r s a b h K₂ E₂ φ₂ n := by
  let := r.toAlgebra
  let := s.toAlgebra
  let := (a.comp r).toAlgebra
  let := a.toAlgebra
  let := b.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq' h
  exact isIso_ringBaseChangeCohomologyMap_iff_of_iso (R := R) (R' := R') θ ψ φ₁ φ₂ hφ n

section Target

variable {C : Type u} [CommRing C] {t : B →+* C} (ht : Function.Bijective t) {a₂ : A →+* C}
  {b₂ : R' →+* C} (ha : a₂ = t.comp a) (hb : b₂ = t.comp b) (h₂ : a₂.comp r = b₂.comp s)

include ht ha hb

/-- The condition `IsTensorLocalization` is invariant under a bijective map `B → C`. -/
private theorem IsTensorLocalization.of_bijective (hloc : IsTensorLocalization r s a b h) :
    IsTensorLocalization r s a₂ b₂ h₂ := by
  let := r.toAlgebra
  let := s.toAlgebra
  let := (a.comp r).toAlgebra
  let := a.toAlgebra
  let := b.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq' h
  let := t.toAlgebra
  let := a₂.toAlgebra
  let := b₂.toAlgebra
  let := (a₂.comp r).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' ha
  have : IsScalarTower R' B C := IsScalarTower.of_algebraMap_eq' hb
  have : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R' C := IsScalarTower.of_algebraMap_eq' h₂
  exact exists_isLocalization_of_bijective (R := R) (A := A) (R' := R') (A' := B) (A'₂ := C)
    ht hloc

/-- If `B` is a localization of `A ⊗_R R'` and `B → C` is bijective, the condition
`IsIsoBaseChange` at `φ : K ⊗ᴸ_A B ⟶ K'` gives the one at `K ⊗ᴸ_A C ≅ (K ⊗ᴸ_A B) ⊗ᴸ_B C ⟶
K' ⊗ᴸ_B C`. -/
private theorem IsIsoBaseChange.of_bijective (hloc : IsTensorLocalization r s a b h)
    {K : DerivedCategory (ModuleCat.{u} A)} {K' : DerivedCategory (ModuleCat.{u} B)}
    {φ : (totalDerivedExtensionScalars.{u, u, u} a).functor.obj K ⟶ K'} {n : ℤ}
    (hφ : IsIsoBaseChange r s a b h K K' φ n) :
    letI := a.toAlgebra
    letI := t.toAlgebra
    letI := a₂.toAlgebra
    letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' ha
    IsIsoBaseChange r s a₂ b₂ h₂ K ((totalDerivedExtensionScalars.{u, u, u} t).functor.obj K')
      ((derivedTowerIso A B C).inv.app K ≫
        (totalDerivedExtensionScalars.{u, u, u} t).functor.map φ) n := by
  let := r.toAlgebra
  let := s.toAlgebra
  let := (a.comp r).toAlgebra
  let := a.toAlgebra
  let := b.toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq' h
  let := t.toAlgebra
  let := a₂.toAlgebra
  let := b₂.toAlgebra
  let := (a₂.comp r).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' ha
  have : IsScalarTower R' B C := IsScalarTower.of_algebraMap_eq' hb
  have : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R' C := IsScalarTower.of_algebraMap_eq' h₂
  exact isIso_ringBaseChangeCohomologyMap_target (R := R) (R' := R') ht hloc K K' φ n hφ

end Target

/-- Let bijective maps `ρ : R → R₁`, `α : A → A₁`, `σ : R' → R'₁` make the square
`R₁ → A₁ → B`, `R₁ → R'₁ → B` isomorphic to `R → A → B`, `R → R' → B`. The condition
`IsIsoBaseChange` for the second square at `ψ : K ⊗ᴸ_A B ⟶ E` gives the one for the first at
`(K ⊗ᴸ_A A₁) ⊗ᴸ_{A₁} B ≅ K ⊗ᴸ_A B ⟶ E`. -/
private theorem IsIsoBaseChange.of_bijective_source {R₁ A₁ R'₁ : Type u} [CommRing R₁]
    [CommRing A₁] [CommRing R'₁] {r₁ : R₁ →+* A₁} {s₁ : R₁ →+* R'₁} {a₁ : A₁ →+* B}
    {b₁ : R'₁ →+* B} {h₁ : a₁.comp r₁ = b₁.comp s₁} {ρ : R →+* R₁} {α : A →+* A₁} {σ : R' →+* R'₁}
    (hρ : Function.Bijective ρ) (hα : Function.Bijective α) (hσ : Function.Bijective σ)
    (hr : α.comp r = r₁.comp ρ) (hs : s₁.comp ρ = σ.comp s) (ha : a = a₁.comp α)
    (hb : b = b₁.comp σ) (hloc : IsTensorLocalization r s a b h)
    (hloc₁ : IsTensorLocalization r₁ s₁ a₁ b₁ h₁) {K : DerivedCategory (ModuleCat.{u} A)}
    {E : DerivedCategory (ModuleCat.{u} B)}
    {ψ : (totalDerivedExtensionScalars.{u, u, u} a).functor.obj K ⟶ E} {n : ℤ}
    (hψ : IsIsoBaseChange r s a b h K E ψ n) :
    letI := α.toAlgebra
    letI := a₁.toAlgebra
    letI := a.toAlgebra
    letI : IsScalarTower A A₁ B := IsScalarTower.of_algebraMap_eq' ha
    IsIsoBaseChange r₁ s₁ a₁ b₁ h₁ ((totalDerivedExtensionScalars.{u, u, u} α).functor.obj K) E
      ((derivedTowerIso A A₁ B).hom.app K ≫ ψ) n := by
  let := r.toAlgebra; let := s.toAlgebra; let := a.toAlgebra; let := b.toAlgebra
  let := r₁.toAlgebra; let := s₁.toAlgebra; let := a₁.toAlgebra; let := b₁.toAlgebra
  let := ρ.toAlgebra; let := α.toAlgebra; let := σ.toAlgebra
  let := (a.comp r).toAlgebra
  let := (a₁.comp r₁).toAlgebra
  let := (α.comp r).toAlgebra
  let := (s₁.comp ρ).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R' B := IsScalarTower.of_algebraMap_eq' h
  have : IsScalarTower R₁ A₁ B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R₁ R'₁ B := IsScalarTower.of_algebraMap_eq' h₁
  have : IsScalarTower R A A₁ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R₁ A₁ := IsScalarTower.of_algebraMap_eq' hr
  have : IsScalarTower A A₁ B := IsScalarTower.of_algebraMap_eq' ha
  have : IsScalarTower R' R'₁ B := IsScalarTower.of_algebraMap_eq' hb
  have : IsScalarTower R R₁ R'₁ := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R' R'₁ := IsScalarTower.of_algebraMap_eq' hs
  have := isLocalization_bot_of_bijective (C := R) (D := R₁) hρ
  have := isLocalization_bot_of_bijective (C := A) (D := A₁) hα
  have := isLocalization_bot_of_bijective (C := R') (D := R'₁) hσ
  exact (isIso_ringBaseChangeCohomologyMap_iff_localization (R := R) (R' := R') (R₁ := R₁)
    (R'₁ := R'₁) ⊥ ⊥ ⊥ hloc hloc₁ K E ψ n).1 hψ

end RingMaps

/-- The map `AlgebraicGeometry.baseChangeCohomologyMap` at `x'` is invertible exactly when
`IsIsoBaseChange` holds for the local rings. -/
private theorem isIso_baseChangeCohomologyMap_iff_isIsoBaseChange (w : g' ≫ f = f' ≫ g)
    (K : DerivedCategory X.Modules) (K' : DerivedCategory X'.Modules)
    (φ : (derivedPullback g'.toLRSHom.toShHom).obj K ⟶ K') (x' : X') (n : ℤ) :
    IsIso (baseChangeCohomologyMap f g f' g' w K K' φ x' n) ↔
      IsIsoBaseChange (f.stalkMap (g' x')).hom (baseStalkMap f g f' g' w x') (g'.stalkMap x').hom
        (f'.stalkMap x').hom (stalkMap_square f g f' g' w x') ((derivedStalkFunctor (g' x')).obj K)
        ((derivedStalkFunctor x').obj K')
        ((derivedPullbackStalkIso g' x').inv.app K ≫ (derivedStalkFunctor x').map φ) n :=
  isIso_baseChangeCohomologyMap_iff_ring f g f' g' w K K' φ x' n

/-- If `X = W ≪≫ D`, then `W.inv = D.hom ≫ X.inv`. -/
private theorem inv_eq_of_eq_trans {C : Type*} [Category C] {a b c : C} (X : a ≅ c) (W : a ≅ b)
    (D : b ≅ c) (h : X = W ≪≫ D) : W.inv = D.hom ≫ X.inv := by
  subst h
  simp

/-- If `Xinv = Einv ≫ tdg ≫ Pinv` and `sc = Dhom ≫ Xinv`, where `Dinv ≫ Dhom` and `Pinv ≫ Phom` are
identities and `sL ≫ PhK = Phom ≫ tsφ`, then `Einv ≫ tdg ≫ tsφ = Dinv ≫ sc ≫ sL ≫ PhK`. -/
private theorem chase_left {C : Type*} [Category C] {P₀ P₂ P₃ P₄ P₅ P₆ P₇ : C}
    (τ : P₃ ⟶ P₃) (Einv : P₃ ⟶ P₇) (Tc : P₇ ⟶ P₆) (Dinv : P₃ ⟶ P₀) (Sc : P₀ ⟶ P₅)
    (PhK : P₅ ⟶ P₆) (Dhom : P₀ ⟶ P₃) (sc : P₀ ⟶ P₂) (tdg : P₇ ⟶ P₄) (Pinv : P₄ ⟶ P₂)
    (Phom : P₂ ⟶ P₄) (sL : P₂ ⟶ P₅) (tsφ : P₄ ⟶ P₆)
    (hτ : τ = 𝟙 _) (hT : Tc = tdg ≫ tsφ) (hS : Sc = sc ≫ sL) (h1 : Dinv ≫ Dhom = 𝟙 _)
    (hN : sL ≫ PhK = Phom ≫ tsφ) (h2 : Pinv ≫ Phom = 𝟙 _) (Xinv : P₃ ⟶ P₂)
    (hX : Xinv = Einv ≫ tdg ≫ Pinv) (hW : sc = Dhom ≫ Xinv) :
    τ ≫ Einv ≫ Tc = (Dinv ≫ Sc) ≫ PhK := by
  subst hτ hT hS hW hX
  simp only [Category.assoc, Category.id_comp, hN, reassoc_of% h1, reassoc_of% h2]

/-- Let `j : Z' ⟶ X'` be an open immersion. If the map `AlgebraicGeometry.baseChangeCohomologyMap`
at `φ` is invertible at `j z'`, then that of the square with `X'` replaced by `Z'`, at
`L(j ≫ g')^*K ≅ Lj^*L(g')^*K ⟶ Lj^*K'`, is invertible at `z'`. -/
theorem isIso_baseChangeCohomologyMap_comp_left (hpb : IsPullback g' f' f g) {Z' : Scheme.{u}}
    (j : Z' ⟶ X') [IsOpenImmersion j] (K : DerivedCategory X.Modules)
    (K' : DerivedCategory X'.Modules) (φ : (derivedPullback g'.toLRSHom.toShHom).obj K ⟶ K')
    (z' : Z') (n : ℤ) (h : IsIso (baseChangeCohomologyMap f g f' g' hpb.w K K' φ (j z') n)) :
    IsIso (baseChangeCohomologyMap f g (j ≫ f') (j ≫ g')
      (by rw [Category.assoc, hpb.w, Category.assoc]) K
      ((derivedPullback j.toLRSHom.toShHom).obj K')
      ((derivedPullbackCompIsoCanonical j.toLRSHom.toShHom g'.toLRSHom.toShHom).inv.app K ≫
        (derivedPullback j.toLRSHom.toShHom).map φ) z' n) := by
  have w₄ : (j ≫ g') ≫ f = (j ≫ f') ≫ g := by rw [Category.assoc, hpb.w, Category.assoc]
  have h₄ := IsIsoBaseChange.of_bijective (ConcreteCategory.bijective_of_isIso (j.stalkMap z'))
    (DCAG.ModuleSkyscraper.stalkMap_hom_comp j g' z')
    (DCAG.ModuleSkyscraper.stalkMap_hom_comp j f' z')
    (stalkMap_square f g (j ≫ f') (j ≫ g') w₄ z') (exists_isLocalization_stalk hpb (j z'))
    ((isIso_baseChangeCohomologyMap_iff_isIsoBaseChange hpb.w K K' φ (j z') n).1 h)
  refine (isIso_baseChangeCohomologyMap_iff_isIsoBaseChange w₄ K _ _ z' n).2 ?_
  refine (isIsoBaseChange_iff_of_iso (Iso.refl _) ((derivedPullbackStalkIso j z').app K')
    _ _ ?_ n).2 h₄
  have hW0 := inv_eq_of_eq_trans _ _ _ (derivedPullbackStalkCompIso_eq j g' z')
  have hN := (derivedPullbackStalkIso j z').hom.naturality φ
  have hW1 := congrArg (fun t ↦ NatTrans.app t K) hW0
  refine chase_left _ _ _ _ _ _ _ _ _ _ _ _ _ (CategoryTheory.Functor.map_id _ _)
    (CategoryTheory.Functor.map_comp _ _ _) (CategoryTheory.Functor.map_comp _ _ _)
    (Iso.inv_hom_id_app _ _) hN (Iso.inv_hom_id_app (derivedPullbackStalkIso j z') _)
    ((derivedPullbackStalkCompIso j g' z').inv.app K) ?_ hW1
  exact Category.assoc _ _ _

/-- The invertibility of the map `AlgebraicGeometry.baseChangeCohomologyMap` transports along
equalities of the morphisms `f'`, `g'` and of `φ`. -/
theorem isIso_baseChangeCohomologyMap_congr (f : X ⟶ S) (g : S' ⟶ S) {f'₁ f'₂ : X' ⟶ S'}
    {g'₁ g'₂ : X' ⟶ X} (hf : f'₁ = f'₂) (hg : g'₁ = g'₂) (w₁ : g'₁ ≫ f = f'₁ ≫ g)
    (w₂ : g'₂ ≫ f = f'₂ ≫ g) (K : DerivedCategory X.Modules) (K' : DerivedCategory X'.Modules)
    (φ₁ : (derivedPullback g'₁.toLRSHom.toShHom).obj K ⟶ K')
    (φ₂ : (derivedPullback g'₂.toLRSHom.toShHom).obj K ⟶ K') (hφ : HEq φ₁ φ₂)
    (x' : X') (n : ℤ) (h : IsIso (baseChangeCohomologyMap f g f'₁ g'₁ w₁ K K' φ₁ x' n)) :
    IsIso (baseChangeCohomologyMap f g f'₂ g'₂ w₂ K K' φ₂ x' n) := by
  subst hf hg
  cases eq_of_heq hφ
  exact h

/-- The local ring of `X'` at `x'` is a localization of the tensor product of the local rings of `X`
and `S'` over that of `S`. -/
abbrev IsStalkLocalization (f : X ⟶ S) (g : S' ⟶ S) (f' : X' ⟶ S') (g' : X' ⟶ X)
    (w : g' ≫ f = f' ≫ g) (x' : X') : Prop :=
  letI : Algebra (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x')) :=
    ((f.stalkMap (g' x')).hom).toAlgebra
  letI : Algebra (S.presheaf.stalk (f (g' x'))) (S'.presheaf.stalk (f' x')) :=
    (baseStalkMap f g f' g' w x').toAlgebra
  letI : Algebra (S.presheaf.stalk (f (g' x'))) (X'.presheaf.stalk x') :=
    (((g'.stalkMap x').hom).comp ((f.stalkMap (g' x')).hom)).toAlgebra
  letI : Algebra (X.presheaf.stalk (g' x')) (X'.presheaf.stalk x') :=
    ((g'.stalkMap x').hom).toAlgebra
  letI : Algebra (S'.presheaf.stalk (f' x')) (X'.presheaf.stalk x') :=
    ((f'.stalkMap x').hom).toAlgebra
  letI : IsScalarTower (S.presheaf.stalk (f (g' x'))) (X.presheaf.stalk (g' x'))
      (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower (S.presheaf.stalk (f (g' x'))) (S'.presheaf.stalk (f' x'))
      (X'.presheaf.stalk x') := IsScalarTower.of_algebraMap_eq' (stalkMap_square f g f' g' w x')
  letI := (baseChangeTensorRingMap (R := S.presheaf.stalk (f (g' x')))
    (A := X.presheaf.stalk (g' x')) (R' := S'.presheaf.stalk (f' x'))
    (A' := X'.presheaf.stalk x')).toAlgebra
  ∃ M : Submonoid (X.presheaf.stalk (g' x') ⊗[S.presheaf.stalk (f (g' x'))]
    S'.presheaf.stalk (f' x')), IsLocalization M (X'.presheaf.stalk x')

/-- The condition `IsStalkLocalization` transports along equalities of the morphisms `f'` and `g'`.
-/
theorem IsStalkLocalization.congr (f : X ⟶ S) (g : S' ⟶ S) {f'₁ f'₂ : X' ⟶ S'}
    {g'₁ g'₂ : X' ⟶ X} (hf : f'₁ = f'₂) (hg : g'₁ = g'₂) (w₁ : g'₁ ≫ f = f'₁ ≫ g)
    (w₂ : g'₂ ≫ f = f'₂ ≫ g) (x' : X') (h : IsStalkLocalization f g f'₁ g'₁ w₁ x') :
    IsStalkLocalization f g f'₂ g'₂ w₂ x' := by
  subst hf hg
  exact h

/-- A Cartesian square of schemes satisfies `IsStalkLocalization` at every point. -/
theorem isStalkLocalization_of_isPullback (hpb : IsPullback g' f' f g) (x' : X') :
    IsStalkLocalization f g f' g' hpb.w x' :=
  exists_isLocalization_stalk hpb x'

/-- If `IsStalkLocalization` holds at `j z'` for an open immersion `j : Z' ⟶ X'`, it holds at `z'`
for the square with `X'` replaced by `Z'`. -/
theorem IsStalkLocalization.comp_left (w : g' ≫ f = f' ≫ g) {Z' : Scheme.{u}}
    (j : Z' ⟶ X') [IsOpenImmersion j] (z' : Z') (h : IsStalkLocalization f g f' g' w (j z')) :
    IsStalkLocalization f g (j ≫ f') (j ≫ g') (by rw [Category.assoc, w, Category.assoc])
      z' :=
  IsTensorLocalization.of_bijective (h := stalkMap_square f g f' g' w (j z'))
    (ConcreteCategory.bijective_of_isIso (j.stalkMap z'))
    (DCAG.ModuleSkyscraper.stalkMap_hom_comp j g' z')
    (DCAG.ModuleSkyscraper.stalkMap_hom_comp j f' z')
    (stalkMap_square f g (j ≫ f') (j ≫ g') (by rw [Category.assoc, w, Category.assoc]) z') h

/-- Two composites of stalk identifications between the same points agree. -/
private theorem stalkCongr_comp_eq {T : Scheme.{u}} {a b c d : T} (h₁ : a = b) (h₂ : b = d)
    (h₃ : a = c) (h₄ : c = d) :
    (T.presheaf.stalkCongr (.of_eq h₁)).hom ≫ (T.presheaf.stalkCongr (.of_eq h₂)).hom =
      (T.presheaf.stalkCongr (.of_eq h₃)).hom ≫ (T.presheaf.stalkCongr (.of_eq h₄)).hom := by
  subst h₁ h₂ h₄
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    Category.comp_id]

/-- If `X = W ≪≫ D`, then `D.inv = X.inv ≫ W.hom`. -/
private theorem inv_eq_of_eq_trans_right {C : Type*} [Category C] {a b c : C} (X : a ≅ c)
    (W : a ≅ b) (D : b ≅ c) (h : X = W ≪≫ D) : D.inv = X.inv ≫ W.hom := by
  subst h
  simp

/-- If `Einv = twinv ≫ Tθinv ≫ Dinv ≫ Dc`, where `tw ≫ twinv` and `Tθ ≫ Tθinv` are identities, then
`Tθ ≫ tw ≫ Einv ≫ Dψ = Dinv ≫ Dc ≫ Dψ`. -/
private theorem chase_source {C : Type*} [Category C] {P₀ P₁ P₂ P₃ P₄ P₅ : C}
    (Tθ : P₀ ⟶ P₁) (tw : P₁ ⟶ P₂) (Einv : P₂ ⟶ P₄) (Dψ : P₄ ⟶ P₅) (Dinv : P₀ ⟶ P₃)
    (Dcψ : P₃ ⟶ P₅) (ι : P₅ ⟶ P₅) (Dc : P₃ ⟶ P₄) (twinv : P₂ ⟶ P₁) (Tθinv : P₁ ⟶ P₀)
    (Xinv : P₂ ⟶ P₃) (hι : ι = 𝟙 _) (hD : Dcψ = Dc ≫ Dψ) (hE : Einv = Xinv ≫ Dc)
    (hX : Xinv = twinv ≫ Tθinv ≫ Dinv) (h1 : tw ≫ twinv = 𝟙 _) (h2 : Tθ ≫ Tθinv = 𝟙 _) :
    Tθ ≫ tw ≫ Einv ≫ Dψ = (Dinv ≫ Dcψ) ≫ ι := by
  subst hι hD hE hX
  simp only [Category.assoc, Category.comp_id, reassoc_of% h1, reassoc_of% h2]

variable {X₂ S₂ S₂' Y : Scheme.{u}}

/-- Let a commutative square `Y → X₂ → S₂`, `Y → S₂' → S₂` map to `X → S ← S'`. The composites
`𝒪_{S} ⟶ 𝒪_{S₂} ⟶ 𝒪_{S₂'}` and `𝒪_{S} ⟶ 𝒪_{S'} ⟶ 𝒪_{S₂'}` of maps of local rings at the images of
`y ∈ Y` agree. -/
private theorem stalkMap_comp_baseStalkMap_eq (f : X ⟶ S) (g : S' ⟶ S)
    {f₂ : X₂ ⟶ S₂} {g₂ : S₂' ⟶ S₂} {f₂' : Y ⟶ S₂'} {g₂' : Y ⟶ X₂} (iX : X₂ ⟶ X)
    (iS : S₂ ⟶ S) (iS' : S₂' ⟶ S') (hg : g₂ ≫ iS = iS' ≫ g) (y : Y)
    (hpt : iS (f₂ (g₂' y)) = f (iX (g₂' y)))
    (hpt₂ : f₂ (g₂' y) = g₂ (f₂' y)) (hpt₅ : f (iX (g₂' y)) = g (iS' (f₂' y))) :
    ((S.presheaf.stalkCongr (.of_eq hpt.symm)).hom ≫ iS.stalkMap (f₂ (g₂' y))) ≫
        (S₂.presheaf.stalkCongr (.of_eq hpt₂)).hom ≫ g₂.stalkMap (f₂' y) =
      ((S.presheaf.stalkCongr (.of_eq hpt₅)).hom ≫
        g.stalkMap (iS' (f₂' y))) ≫ iS'.stalkMap (f₂' y) := by
  have e1 := Scheme.Hom.stalkMap_congr_point iS (f₂ (g₂' y)) (g₂ (f₂' y)) hpt₂
  have e2 := Scheme.Hom.stalkMap_congr_hom (iS' ≫ g) (g₂ ≫ iS) hg.symm (f₂' y)
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at e2
  rw [Category.assoc, reassoc_of% e1, Category.assoc, e2]
  simp only [← Category.assoc]
  exact (stalkCongr_comp_eq hpt.symm (congrArg iS hpt₂) hpt₅
    (congrArg (fun k : S₂' ⟶ S ↦ k (f₂' y)) hg).symm =≫ _) =≫ _

/-- Let a commutative square `Y → X₂ → S₂`, `Y → S₂' → S₂` map to `X → S ← S'` by open immersions
`X₂ ⟶ X`, `S₂ ⟶ S`, `S₂' ⟶ S'`. If the map `AlgebraicGeometry.baseChangeCohomologyMap` of `Y → X →
S`, `Y → S' → S` at `ψ` is invertible at `y`, so is that of the first square at `L(g₂')^*L(iX)^*K ≅
L(g₂' ≫ iX)^*K ⟶ E'`. -/
theorem isIso_baseChangeCohomologyMap_restrict_source (f : X ⟶ S) (g : S' ⟶ S)
    {f₂ : X₂ ⟶ S₂} {g₂ : S₂' ⟶ S₂} {f₂' : Y ⟶ S₂'} {g₂' : Y ⟶ X₂}
    (w₂ : g₂' ≫ f₂ = f₂' ≫ g₂) (iX : X₂ ⟶ X) (iS : S₂ ⟶ S) (iS' : S₂' ⟶ S')
    [IsOpenImmersion iX] [IsOpenImmersion iS] [IsOpenImmersion iS']
    (hf : f₂ ≫ iS = iX ≫ f) (hg : g₂ ≫ iS = iS' ≫ g) (w : (g₂' ≫ iX) ≫ f = (f₂' ≫ iS') ≫ g)
    (K : DerivedCategory X.Modules) (E' : DerivedCategory Y.Modules)
    (ψ : (derivedPullback (g₂' ≫ iX).toLRSHom.toShHom).obj K ⟶ E') (y : Y) (n : ℤ)
    (hloc : IsStalkLocalization f g (f₂' ≫ iS') (g₂' ≫ iX) w y)
    (hloc₂ : IsStalkLocalization f₂ g₂ f₂' g₂' w₂ y)
    (h : IsIso (baseChangeCohomologyMap f g (f₂' ≫ iS') (g₂' ≫ iX) w K E' ψ y n)) :
    IsIso (baseChangeCohomologyMap f₂ g₂ f₂' g₂' w₂
      ((derivedPullback iX.toLRSHom.toShHom).obj K) E'
      ((derivedPullbackCompIsoCanonical g₂'.toLRSHom.toShHom iX.toLRSHom.toShHom).hom.app K ≫
        ψ) y n) := by
  have hpt : iS (f₂ (g₂' y)) = f (iX (g₂' y)) := congrArg (fun k : X₂ ⟶ S ↦ k (g₂' y)) hf
  let ρ := (S.presheaf.stalkCongr (.of_eq hpt.symm)).hom ≫ iS.stalkMap (f₂ (g₂' y))
  have hr : (iX.stalkMap (g₂' y)).hom.comp (f.stalkMap ((g₂' ≫ iX) y)).hom =
      (f₂.stalkMap (g₂' y)).hom.comp ρ.hom := by
    have e := Scheme.Hom.stalkMap_congr_hom (iX ≫ f) (f₂ ≫ iS) hf.symm (g₂' y)
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at e
    exact congrArg CommRingCat.Hom.hom (e.trans (Category.assoc _ _ _).symm)
  have h₂ := IsIsoBaseChange.of_bijective_source (h₁ := stalkMap_square f₂ g₂ f₂' g₂' w₂ y)
    (ρ := ρ.hom)
    (ConcreteCategory.bijective_of_isIso ρ)
    (ConcreteCategory.bijective_of_isIso (iX.stalkMap (g₂' y)))
    (ConcreteCategory.bijective_of_isIso (iS'.stalkMap (f₂' y))) hr
    (congrArg CommRingCat.Hom.hom (stalkMap_comp_baseStalkMap_eq f g iX iS iS' hg y hpt
      (congrArg (fun k : Y ⟶ S₂ ↦ k y) w₂) (congrArg (fun k : Y ⟶ S ↦ k y) w)))
    (DCAG.ModuleSkyscraper.stalkMap_hom_comp g₂' iX y)
    (DCAG.ModuleSkyscraper.stalkMap_hom_comp f₂' iS' y) hloc hloc₂
    ((isIso_baseChangeCohomologyMap_iff_isIsoBaseChange w K E' ψ y n).1 h)
  refine (isIso_baseChangeCohomologyMap_iff_isIsoBaseChange w₂ _ E' _ y n).2 ?_
  refine (isIsoBaseChange_iff_of_iso ((derivedPullbackStalkIso iX (g₂' y)).app K) (Iso.refl _)
    _ _ ?_ n).2 h₂
  have hW0 := inv_eq_of_eq_trans_right _ _ _ (derivedPullbackStalkCompIso_eq g₂' iX y)
  have hW1 := congrArg (fun t ↦ NatTrans.app t K) hW0
  refine chase_source _ _ _ _ _ _ _ _ _
    ((totalDerivedExtensionScalars.{u, u, u} (g₂'.stalkMap y).hom).functor.map
      ((derivedPullbackStalkIso iX (g₂' y)).inv.app K))
    ((derivedPullbackStalkCompIso g₂' iX y).inv.app K)
    rfl (CategoryTheory.Functor.map_comp _ _ _) hW1 ?_ (Iso.hom_inv_id_app _ _)
    ((CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg _ (Iso.hom_inv_id_app _ _)).trans (CategoryTheory.Functor.map_id _ _)))
  exact Category.assoc _ _ _

/-- Let a Cartesian square `Y = X₂ ×_{S₂} S₂'` map by open immersions to the Cartesian square `X' =
X ×_S S'`. If the map `AlgebraicGeometry.baseChangeCohomologyMap` of the second at `φ : L(g')^*K ⟶
K'` is invertible at the image of `y` in degree `n`, so is that of the first at `y`, at the morphism
pulled back from `φ`. -/
theorem isIso_baseChangeCohomologyMap_pullDatum (sq : IsPullback g' f' f g)
    {f₂ : X₂ ⟶ S₂} {g₂ : S₂' ⟶ S₂} {f₂' : Y ⟶ S₂'} {g₂' : Y ⟶ X₂}
    (sq₂ : IsPullback g₂' f₂' f₂ g₂) (iX : X₂ ⟶ X) (iY : Y ⟶ X') (iS : S₂ ⟶ S) (iS' : S₂' ⟶ S')
    [IsOpenImmersion iX] [IsOpenImmersion iY] [IsOpenImmersion iS] [IsOpenImmersion iS']
    (hg : g₂' ≫ iX = iY ≫ g') (hf : f₂ ≫ iS = iX ≫ f) (hf' : f₂' ≫ iS' = iY ≫ f')
    (hgS : g₂ ≫ iS = iS' ≫ g)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toSheafedSpace)))
    (K' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X'.toSheafedSpace)))
    (φ : (derivedPullback g'.toLRSHom.toShHom).obj K ⟶ K')
    (y : Y) (n : ℤ) (h : IsIso (baseChangeCohomologyMap f g f' g' sq.w K K' φ (iY y) n)) :
    IsIso (baseChangeCohomologyMap f₂ g₂ f₂' g₂' sq₂.w
      ((derivedPullback iX.toLRSHom.toShHom).obj K) ((derivedPullback iY.toLRSHom.toShHom).obj K')
      (DCAG.Cohomology.BaseChangeCover.pullDatum g₂'.toLRSHom.toShHom iY.toLRSHom.toShHom
        iX.toLRSHom.toShHom g'.toLRSHom.toShHom (comp_toShHom_of_comm hg) K K' φ) y n) := by
  have w₅ : (g₂' ≫ iX) ≫ f = (f₂' ≫ iS') ≫ g := by
    rw [Category.assoc, ← hf, ← Category.assoc, sq₂.w, Category.assoc, hgS, Category.assoc]
  have h₄ := isIso_baseChangeCohomologyMap_comp_left sq iY K K' φ y n h
  have hφ :
      HEq ((derivedPullbackCompIsoCanonical iY.toLRSHom.toShHom g'.toLRSHom.toShHom).inv.app K ≫
        (derivedPullback iY.toLRSHom.toShHom).map φ)
        ((DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft g₂'.toLRSHom.toShHom
          iY.toLRSHom.toShHom iX.toLRSHom.toShHom g'.toLRSHom.toShHom
          (comp_toShHom_of_comm hg)).inv.app K ≫ (derivedPullback iY.toLRSHom.toShHom).map φ) := by
    rw [DCAG.Cohomology.DerivedBaseChange.derivedPullbackCompIsoLeft_inv_app_comp
      g'.toLRSHom.toShHom iX.toLRSHom.toShHom iY.toLRSHom.toShHom g₂'.toLRSHom.toShHom
      (comp_toShHom_of_comm hg) K K' φ]
    exact (eqToHom_comp_heq _ _).symm
  have h₅ := isIso_baseChangeCohomologyMap_congr f g hf'.symm hg.symm _ w₅ K _ _ _ hφ y n h₄
  have hloc₅ := IsStalkLocalization.congr f g hf'.symm hg.symm _ w₅ y
    (IsStalkLocalization.comp_left sq.w iY y (isStalkLocalization_of_isPullback sq (iY y)))
  exact isIso_baseChangeCohomologyMap_restrict_source f g sq₂.w iX iS iS' hf hgS w₅ K _ _ y n
    hloc₅ (isStalkLocalization_of_isPullback sq₂ y) h₅

end AlgebraicGeometry
