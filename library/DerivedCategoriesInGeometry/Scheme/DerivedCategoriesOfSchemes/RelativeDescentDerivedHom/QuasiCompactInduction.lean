/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentDerivedHom/QuasiCompactInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem

/-!
# The case of the whole scheme in the relative descent situation

Let `U₀ = X₀` in the relative descent situation. Then `U_i ⟶ X_i` and `U ⟶ X` are isomorphisms, so
restriction is bijective on morphisms in the derived categories, and the descent of morphisms for
`U₀` is the one for `X₀`.

## Main definitions

* `AlgebraicGeometry.RelativeDescentSituation.restrictTopToAmbientInv`,
  `AlgebraicGeometry.RelativeDescentSituation.restrictTopToAmbientLimitInv`: the inverses of
  `U_i ⟶ X_i` and `U ⟶ X`.

## Main results

* `DCAG.DerivedPullback.isEquivalence_derivedPullback`: the derived pullback along an isomorphism is
  an equivalence.
* `AlgebraicGeometry.RelativeDescentSituation.homDescent_of_restrictHomDescent_top`: descent of
  morphisms for `U₀ = X₀` implies the one for `X₀`.

## References

* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)
open DCAG.Cohomology.DerivedPushforwardAssociativity (derivedPullbackCompIsoCanonical_assoc
  derivedPullbackIdIso derivedPullbackCompIsoCanonical_id_comp)

attribute [local instance] HasDerivedCategory.standard

universe v u

namespace DCAG.DerivedPullback

section IsoRingedSpaces

variable {X Y : RingedSpace.{u, u}}

/-- The derived pullback along an isomorphism of ringed spaces is an equivalence. -/
theorem isEquivalence_derivedPullback (f : X ⟶ Y) (g : Y ⟶ X) (hfg : f ≫ g = 𝟙 X)
    (hgf : g ≫ f = 𝟙 Y) : (derivedPullback f).IsEquivalence :=
  Functor.IsEquivalence.mk' (derivedPullback g)
    (factorIso g f (𝟙 Y) hgf ≪≫ derivedPullbackIdIso Y).symm
    (factorIso f g (𝟙 X) hfg ≪≫ derivedPullbackIdIso X)

/-- The derived pullback along an isomorphism of ringed spaces is bijective on morphisms. -/
theorem bijective_derivedPullback_map (f : X ⟶ Y) (g : Y ⟶ X) (hfg : f ≫ g = 𝟙 X)
    (hgf : g ≫ f = 𝟙 Y) (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    Function.Bijective ((derivedPullback f).map :
      (K ⟶ L) → ((derivedPullback f).obj K ⟶ (derivedPullback f).obj L)) := by
  have := isEquivalence_derivedPullback f g hfg hgf
  exact ⟨(derivedPullback f).map_injective, (derivedPullback f).map_surjective⟩

end IsoRingedSpaces

section IsoSchemes

variable {V W Y Z : Scheme.{u}}

/-- The map on morphisms in the derived categories given by a commutative square of schemes is
bijective if one side is an isomorphism. -/
theorem bijective_schemeFactorSquareHom (r : V ⟶ W) (g : W ⟶ Z) (e : V ⟶ Y) (ι : Y ⟶ Z)
    (h : r ≫ g = e ≫ ι) (r' : W ⟶ V) (hrr' : r ≫ r' = 𝟙 V) (hr'r : r' ≫ r = 𝟙 W)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace))) :
    Function.Bijective (schemeFactorSquareHom r g e ι h K L) := by
  have key : schemeFactorSquareHom r g e ι h K L =
      (Iso.homCongr ((schemeFactorSquareIso r g e ι h).app K).symm
          ((schemeFactorSquareIso r g e ι h).app L).symm) ∘
        (derivedPullback r.toLRSHom.toShHom).map :=
    funext (schemeFactorSquareHom_eq r g e ι h K L)
  rw [key]
  exact (Equiv.bijective _).comp
    (bijective_derivedPullback_map r.toLRSHom.toShHom r'.toLRSHom.toShHom
      (congrArg (fun m : V ⟶ V ↦ m.toLRSHom.toShHom) hrr')
      (congrArg (fun m : W ⟶ W ↦ m.toLRSHom.toShHom) hr'r) _ _)

end IsoSchemes

end DCAG.DerivedPullback

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{v, u} I)

attribute [local implicit_reducible] restrict

variable (K₀ L₀ : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))
variable (hT : IsCompact ((⊤ : D.X₀.left.Opens) : Set D.X₀.left))

/-! ### The open `U₀ = X₀` -/

/-- The inverse of `U_i ⟶ X_i` for `U₀ = X₀`. -/
def restrictTopToAmbientInv (i : D.LaterIndex) :
    D.schemeAt i ⟶ (D.restrict ⊤ hT).schemeAt i :=
  pullback.lift (D.toFixedStage i ≫ D.X₀.left.topIso.inv)
    (pullback.snd D.X₀.hom (D.baseMap i))
    (by
      change (D.toFixedStage i ≫ D.X₀.left.topIso.inv) ≫
          (⊤ : D.X₀.left.Opens).ι ≫ D.X₀.hom =
        pullback.snd D.X₀.hom (D.baseMap i) ≫ D.baseMap i
      rw [Category.assoc, Scheme.toIso_inv_ι_assoc]
      exact pullback.condition)

/-- The inverse of `U_i ⟶ X_i` lies over the inverse of `U₀ ⟶ X₀`. -/
theorem restrictTopToAmbientInv_comp_toFixedStage (i : D.LaterIndex) :
    D.restrictTopToAmbientInv hT i ≫ (D.restrict ⊤ hT).toFixedStage i =
      D.toFixedStage i ≫ D.X₀.left.topIso.inv :=
  pullback.lift_fst _ _ _

/-- The inverse of `U_i ⟶ X_i` is a morphism over `S_i`. -/
theorem restrictTopToAmbientInv_comp_snd (i : D.LaterIndex) :
    D.restrictTopToAmbientInv hT i ≫
        pullback.snd ((⊤ : D.X₀.left.Opens).ι ≫ D.X₀.hom) (D.baseMap i) =
      pullback.snd D.X₀.hom (D.baseMap i) :=
  pullback.lift_snd _ _ _

/-- The morphism `U_i ⟶ X_i ⟶ U_i` is the identity. -/
theorem restrictToAmbient_comp_restrictTopToAmbientInv (i : D.LaterIndex) :
    D.restrictToAmbient ⊤ hT i ≫ D.restrictTopToAmbientInv hT i =
      𝟙 ((D.restrict ⊤ hT).schemeAt i) := by
  apply pullback.hom_ext
  · rw [Category.assoc, D.restrictTopToAmbientInv_comp_toFixedStage hT i, ← Category.assoc,
      D.restrictToAmbient_comp_toFixedStage ⊤ hT i, Category.assoc, Scheme.ι_toIso_inv,
      Category.id_comp]
    exact Category.comp_id _
  · change _ ≫ pullback.snd ((⊤ : D.X₀.left.Opens).ι ≫ D.X₀.hom) (D.baseMap i) =
      _ ≫ pullback.snd ((⊤ : D.X₀.left.Opens).ι ≫ D.X₀.hom) (D.baseMap i)
    rw [Category.assoc, D.restrictTopToAmbientInv_comp_snd hT i,
      D.restrictToAmbient_comp_snd ⊤ hT i, Category.id_comp]

/-- The morphism `X_i ⟶ U_i ⟶ X_i` is the identity. -/
theorem restrictTopToAmbientInv_comp_restrictToAmbient (i : D.LaterIndex) :
    D.restrictTopToAmbientInv hT i ≫ D.restrictToAmbient ⊤ hT i = 𝟙 (D.schemeAt i) := by
  apply pullback.hom_ext
  · rw [Category.assoc, D.restrictToAmbient_comp_toFixedStage ⊤ hT i, ← Category.assoc,
      D.restrictTopToAmbientInv_comp_toFixedStage hT i, Category.assoc, Scheme.toIso_inv_ι,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, D.restrictToAmbient_comp_snd ⊤ hT i,
      D.restrictTopToAmbientInv_comp_snd hT i, Category.id_comp]

/-- The inverse of `U ⟶ X` for `U₀ = X₀`. -/
def restrictTopToAmbientLimitInv : D.limitScheme ⟶ (D.restrict ⊤ hT).limitScheme :=
  pullback.lift (D.limitToFixedStage ≫ D.X₀.left.topIso.inv)
    (pullback.snd D.X₀.hom (D.descent.limitCone.π.app (op D.descent.base)))
    (by
      change (D.limitToFixedStage ≫ D.X₀.left.topIso.inv) ≫
          (⊤ : D.X₀.left.Opens).ι ≫ D.X₀.hom =
        pullback.snd D.X₀.hom (D.descent.limitCone.π.app (op D.descent.base)) ≫
          D.descent.limitCone.π.app (op D.descent.base)
      rw [Category.assoc, Scheme.toIso_inv_ι_assoc]
      exact pullback.condition)

/-- The inverse of `U ⟶ X` lies over the inverse of `U₀ ⟶ X₀`. -/
theorem restrictTopToAmbientLimitInv_comp_limitToFixedStage :
    D.restrictTopToAmbientLimitInv hT ≫ (D.restrict ⊤ hT).limitToFixedStage =
      D.limitToFixedStage ≫ D.X₀.left.topIso.inv :=
  pullback.lift_fst _ _ _

/-- The inverse of `U ⟶ X` is a morphism over `S`. -/
theorem restrictTopToAmbientLimitInv_comp_snd :
    D.restrictTopToAmbientLimitInv hT ≫
        pullback.snd ((⊤ : D.X₀.left.Opens).ι ≫ D.X₀.hom)
          (D.descent.limitCone.π.app (op D.descent.base)) =
      pullback.snd D.X₀.hom (D.descent.limitCone.π.app (op D.descent.base)) :=
  pullback.lift_snd _ _ _

/-- The morphism `U ⟶ X ⟶ U` is the identity. -/
theorem restrictToAmbientLimit_comp_restrictTopToAmbientLimitInv :
    D.restrictToAmbientLimit ⊤ hT ≫ D.restrictTopToAmbientLimitInv hT =
      𝟙 ((D.restrict ⊤ hT).limitScheme) := by
  apply pullback.hom_ext
  · rw [Category.assoc, D.restrictTopToAmbientLimitInv_comp_limitToFixedStage hT,
      ← Category.assoc, D.restrictToAmbientLimit_comp_limitToFixedStage ⊤ hT, Category.assoc,
      Scheme.ι_toIso_inv, Category.id_comp]
    exact Category.comp_id _
  · change _ ≫ pullback.snd ((⊤ : D.X₀.left.Opens).ι ≫ D.X₀.hom)
          (D.descent.limitCone.π.app (op D.descent.base)) =
      _ ≫ pullback.snd ((⊤ : D.X₀.left.Opens).ι ≫ D.X₀.hom)
          (D.descent.limitCone.π.app (op D.descent.base))
    rw [Category.assoc, D.restrictTopToAmbientLimitInv_comp_snd hT,
      D.restrictToAmbientLimit_comp_snd ⊤ hT, Category.id_comp]

/-- The morphism `X ⟶ U ⟶ X` is the identity. -/
theorem restrictTopToAmbientLimitInv_comp_restrictToAmbientLimit :
    D.restrictTopToAmbientLimitInv hT ≫ D.restrictToAmbientLimit ⊤ hT =
      𝟙 D.limitScheme := by
  apply pullback.hom_ext
  · rw [Category.assoc, D.restrictToAmbientLimit_comp_limitToFixedStage ⊤ hT, ← Category.assoc,
      D.restrictTopToAmbientLimitInv_comp_limitToFixedStage hT, Category.assoc,
      Scheme.toIso_inv_ι, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, D.restrictToAmbientLimit_comp_snd ⊤ hT,
      D.restrictTopToAmbientLimitInv_comp_snd hT, Category.id_comp]

/-- For `U₀ = X₀` restriction from `X_i` to `U_i` is bijective on morphisms. -/
theorem bijective_homRestrictToOpen_top (i : D.LaterIndex) :
    Function.Bijective (D.homRestrictToOpen K₀ L₀ ⊤ hT i) :=
  DCAG.DerivedPullback.bijective_schemeFactorSquareHom (D.restrictToAmbient ⊤ hT i)
    (D.toFixedStage i) ((D.restrict ⊤ hT).toFixedStage i) (⊤ : D.X₀.left.Opens).ι
    (D.restrictToAmbient_comp_toFixedStage ⊤ hT i) (D.restrictTopToAmbientInv hT i)
    (D.restrictToAmbient_comp_restrictTopToAmbientInv hT i)
    (D.restrictTopToAmbientInv_comp_restrictToAmbient hT i) K₀ L₀

/-- For `U₀ = X₀` restriction from `X` to `U` is bijective on morphisms. -/
theorem bijective_homRestrictToOpenLimit_top :
    Function.Bijective (D.homRestrictToOpenLimit K₀ L₀ ⊤ hT) :=
  DCAG.DerivedPullback.bijective_schemeFactorSquareHom (D.restrictToAmbientLimit ⊤ hT)
    D.limitToFixedStage (D.restrict ⊤ hT).limitToFixedStage (⊤ : D.X₀.left.Opens).ι
    (D.restrictToAmbientLimit_comp_limitToFixedStage ⊤ hT) (D.restrictTopToAmbientLimitInv hT)
    (D.restrictToAmbientLimit_comp_restrictTopToAmbientLimitInv hT)
    (D.restrictTopToAmbientLimitInv_comp_restrictToAmbientLimit hT) K₀ L₀

/-- Descent of morphisms for the open `U₀ = X₀` implies descent of morphisms for `X₀`. -/
theorem homDescent_of_restrictHomDescent_top (h : D.RestrictHomDescent K₀ L₀ ⊤ hT) :
    D.HomDescent K₀ L₀ := by
  obtain ⟨hs, hi⟩ := h
  constructor
  · intro ψ
    obtain ⟨i, φ', hφ'⟩ := hs (D.homRestrictToOpenLimit K₀ L₀ ⊤ hT ψ)
    obtain ⟨φ, hφ⟩ := (D.bijective_homRestrictToOpen_top K₀ L₀ hT i).surjective φ'
    rw [← hφ] at hφ'
    exact ⟨i, φ, (D.bijective_homRestrictToOpenLimit_top K₀ L₀ hT).injective
      ((D.homComparison_homRestrictToOpen K₀ L₀ ⊤ hT i φ).symm.trans hφ')⟩
  · intro i φ φ' hφ
    obtain ⟨j, hij, hj⟩ := hi i (D.homRestrictToOpen K₀ L₀ ⊤ hT i φ)
      (D.homRestrictToOpen K₀ L₀ ⊤ hT i φ')
      ((D.homComparison_homRestrictToOpen K₀ L₀ ⊤ hT i φ).trans
        ((congrArg (D.homRestrictToOpenLimit K₀ L₀ ⊤ hT) hφ).trans
          (D.homComparison_homRestrictToOpen K₀ L₀ ⊤ hT i φ').symm))
    exact ⟨j, hij, (D.bijective_homRestrictToOpen_top K₀ L₀ hT j).injective
      ((D.homTransition_homRestrictToOpen K₀ L₀ ⊤ hT hij φ).symm.trans
        (hj.trans (D.homTransition_homRestrictToOpen K₀ L₀ ⊤ hT hij φ')))⟩

end AlgebraicGeometry.RelativeDescentSituation

end
