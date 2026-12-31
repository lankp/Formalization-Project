/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekPullbackComparisonCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.AffineBaseChangeLocal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.CompositionComparison
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap

/-!
# Maps of compactifications and derived pullback

Let `f : X ⟶ Y` be a morphism of `AlgebraicGeometry.FTS S`. A morphism `g` of compactifications of
`X` over `Y` with `g⁻¹(X) = X` gives a transformation `α_g` between the functors `f^!` computed at
the two compactifications. Here `α_g` is expressed by the base change map of the right adjoints
along derived pullback.

## Main results

* `DCAG.Duality.upperShriekCompactificationMap_app_eq`: the expression of `α_g`.

## References

* [Stacks Project, Tag 0AA0](https://stacks.math.columbia.edu/tag/0AA0)
* [Stacks Project, Tag 0B6T](https://stacks.math.columbia.edu/tag/0B6T)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.Duality.DerivedPushforward

universe u

namespace DCAG.Duality

variable {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] {X Y : FTS S} (f : X ⟶ Y)

/-! ### Coherence of the composition isomorphisms of derived pullback -/

section Coherence

omit [CompactSpace S] [QuasiSeparatedSpace S] in
private lemma chase_of_mono {C : Type*} [Category C] {P Q R R' Q' T : C} (a : P ⟶ Q) (b : Q ⟶ R)
    (m : P ⟶ T) (c : T ⟶ R) (e : R ⟶ R') (e' : Q ⟶ Q') (k : Q' ⟶ R') (n : T ⟶ Q') [Mono k]
    (A : a ≫ b = m ≫ c) (L : b ≫ e = e' ≫ k) (R : n ≫ k = c ≫ e) : a ≫ e' = m ≫ n := by
  rw [← cancel_mono k, Category.assoc, ← L, reassoc_of% A, Category.assoc, R]

/-- The isomorphism `L𝟙^* ∘ L𝟙^* ≅ L𝟙^*` at `Ld^* N` is `L𝟙^*` applied to `L𝟙^* ∘ Ld^* ≅ Ld^*`
([Stacks, Tag 0D5S]). -/
theorem derivedPullbackCompIso_id_id_hom_app {X Z : Scheme.{u}} (d : X ⟶ Z)
    (N : DerivedCategory Z.Modules) :
    (derivedPullbackCompIso (𝟙 X) (𝟙 X)).hom.app ((derivedPullback d).obj N) ≫
        eqToHom (congrArg (fun h : X ⟶ X ↦ (derivedPullback h).obj ((derivedPullback d).obj N))
          (Category.id_comp (𝟙 X))) =
      (derivedPullback (𝟙 X)).map ((derivedPullbackCompIso (𝟙 X) d).hom.app N ≫
        eqToHom (congrArg (fun h : X ⟶ Z ↦ (derivedPullback h).obj N) (Category.id_comp d))) := by
  have A := derivedPullbackCompIso_assoc_app (𝟙 X) (𝟙 X) d N
  have L := derivedPullbackCompIso_hom_app_eqToHom_left d (Category.id_comp (𝟙 X)) N
  have R := map_eqToHom_derivedPullbackCompIso_hom_app (𝟙 X) (Category.id_comp d) N
  rw [Functor.map_comp]
  exact chase_of_mono _ _ _ _ _ _ _ _ A L R

/-- The identification of `L𝟙^*` with the identity is inverse to the composition isomorphism `L𝟙^* ∘
Ld^* ≅ L(𝟙 ≫ d)^*`. -/
theorem quasiCoherentDerivedPullbackCompIso_inv_app_comp_idIsoOfComp {X Z : Scheme.{u}}
    (d : X ⟶ Z) (N : quasiCoherentDerivedCategory Z) :
    ((quasiCoherentDerivedPullbackCompIso (𝟙 X) d).inv.app N ≫
        (quasiCoherentDerivedPullbackIdIsoOfComp X).hom.app
          ((quasiCoherentDerivedPullback' d).obj N)).hom =
      eqToHom (congrArg (fun h : X ⟶ Z ↦ (derivedPullback h).obj N.obj) (Category.id_comp d)) := by
  have : (derivedPullback (𝟙 X)).Faithful :=
    Functor.Faithful.of_iso (derivedPullbackIdIso X).symm
  have h₁ := congrArg (fun φ ↦ φ.hom) (Functor.FullyFaithful.map_preimage
    ((Functor.FullyFaithful.id _).ofIso (quasiCoherentDerivedPullbackIdIso X
      (isQuasicoherent_homology_derivedPullback' _)).symm)
    ((quasiCoherentDerivedPullbackCompIso (𝟙 X) (𝟙 X) ≪≫
      quasiCoherentDerivedPullbackCongr (Category.id_comp _)).hom.app
      ((quasiCoherentDerivedPullback' d).obj N)))
  have K := derivedPullbackCompIso_id_id_hom_app d N.obj
  apply (derivedPullback (𝟙 X)).map_injective
  rw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp]
  refine (congrArg (fun t ↦ (derivedPullback (𝟙 X)).map
    ((derivedPullbackCompIso (𝟙 X) d).inv.app N.obj) ≫ t) (h₁.trans K)).trans ?_
  rw [← Functor.map_comp, Iso.inv_hom_id_app_assoc]

end Coherence

/-! ### `α_g` through the base change map along derived pullback -/

section CompactificationMap

variable (c₁ c₂ : CompactificationOf (Over.mk f.left)) (g : c₁.space ⟶ c₂.space)
  (hg : g ≫ c₂.toBase = c₁.toBase) (sq : IsPullback c₁.immersion (𝟙 X.left) g c₂.immersion)

/-- The base change map `a_g ⋙ L(c₁)^* ⟶ L(c₂)^* ⋙ a_{𝟙_X}` of the right adjoints along derived
pullback, for the open square `X ⊆ P₁` over `X ⊆ P₂`. -/
abbrev compactificationMapBaseChange :=
  haveI := isIso_rightAdjointSquare_of_isOpenImmersion c₁.immersion (𝟙 X.left) g c₂.immersion sq
  DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange
    (quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g))
    (quasiCoherentDerivedAdjunction (𝟙 X.left) (isQuasicoherent_homology_derivedPullback' _)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
    (quasiCoherentDerivedAdjunction c₂.immersion (isQuasicoherent_homology_derivedPullback' _)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
    (quasiCoherentDerivedAdjunction c₁.immersion (isQuasicoherent_homology_derivedPullback' _)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
    (quasiCoherentDerivedPullbackCompIso (𝟙 X.left) c₂.immersion)
    (quasiCoherentDerivedPullbackCompIso c₁.immersion g ≪≫ quasiCoherentDerivedPullbackCongr sq.w)
    (twistedInverseImageAdjunction g (isQuasicoherent_homology_derivedPushforward_of_qcqs g))
    (twistedInverseImageAdjunction (𝟙 X.left)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))

/-- The isomorphism `a_{p₁} = a_{g ≫ p₂} ≅ a_g ∘ a_{p₂}` for the structure morphisms `pᵢ : Pᵢ ⟶ Y`.
-/
abbrev compactificationMapCompIso :
    twistedInverseImage c₁.toBase (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≅
      twistedInverseImage c₂.toBase (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ⋙
        twistedInverseImage g (isQuasicoherent_homology_derivedPushforward_of_qcqs _) :=
  twistedInverseImageCongr hg.symm _ (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≪≫
    twistedInverseImageCompIso g c₂.toBase _ _ _

/-- For an open immersion `j`, derived pullback along `j` is the restriction. -/
private abbrev derivedPullbackIsoRestrict {U V : Scheme.{u}} [CompactSpace V]
    (j : U ⟶ V) [IsOpenImmersion j] [QuasiCompact j] :=
  Adjunction.leftAdjointUniq
    (quasiCoherentDerivedAdjunction j (isQuasicoherent_homology_derivedPullback' _)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
    (OpenImmersion.quasiCoherentDerivedRestrictAdjunction j
      (OpenImmersion.isQuasicoherent_homology_derivedRestrict _)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))

/-- For an open immersion `j`, the restriction is derived pullback along `j`. -/
private abbrev derivedRestrictIsoPullback {U V : Scheme.{u}} [CompactSpace V]
    (j : U ⟶ V) [IsOpenImmersion j] [QuasiCompact j] :=
  Adjunction.leftAdjointUniq
    (OpenImmersion.quasiCoherentDerivedRestrictAdjunction j
      (OpenImmersion.isQuasicoherent_homology_derivedRestrict _)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
    (quasiCoherentDerivedAdjunction j (isQuasicoherent_homology_derivedPullback' _)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))

/-- The transformation `α_g` is `L(c₁)^*` of `a_{p₁} ≅ a_g ∘ a_{p₂}`, followed by the base change
map of the right adjoints along derived pullback for the open square `X ⊆ P₁` over `X ⊆ P₂` and by
the identification of `a_{𝟙_X}` with the identity. -/
theorem upperShriekCompactificationMap_app_eq (K : quasiCoherentDerivedCategory Y.left) :
    (upperShriekCompactificationMap f c₁ c₂ g hg sq).app K =
      (quasiCoherentDerivedPullback' c₁.immersion).map
          ((compactificationMapCompIso f c₁ c₂ g hg).hom.app K) ≫
        (compactificationMapBaseChange f c₁ c₂ g sq).app
          ((twistedInverseImage c₂.toBase
            (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj K) ≫
        (twistedInverseImageIdIsoOfComp X.left).hom.app
          ((quasiCoherentDerivedPullback' c₂.immersion).obj ((twistedInverseImage c₂.toBase
            (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj K)) := by
  let KY := (twistedInverseImage c₂.toBase
    (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).obj K
  have hs : (upperShriekCompactificationMapSrcIso f c₁ c₂ g hg).hom.app K =
      (quasiCoherentDerivedPullback' c₁.immersion).map
          ((compactificationMapCompIso f c₁ c₂ g hg).hom.app K) ≫
        (derivedPullbackIsoRestrict c₁.immersion).hom.app _ ≫ 𝟙 _ :=
    rfl
  have ht : (upperShriekCompactificationMapTgtIso f c₂).hom.app K =
      (twistedInverseImageIdIsoOfComp X.left).hom.app
          ((OpenImmersion.restrictedDerivedRestrict c₂.immersion).obj
            KY) ≫ 𝟙 _ ≫
        (derivedRestrictIsoPullback c₂.immersion).hom.app _ :=
    rfl
  rw [upperShriekCompactificationMap_app, hs, ht, compactificationMapBaseChange,
    rightAdjointBaseChange_app_eq_twistedInverseImageRestrictionMap c₁.immersion (𝟙 X.left) g
      c₂.immersion sq]
  have hn : (twistedInverseImageIdIsoOfComp X.left).hom.app
        ((OpenImmersion.restrictedDerivedRestrict c₂.immersion).obj KY) ≫
      (derivedRestrictIsoPullback c₂.immersion).hom.app KY =
      (twistedInverseImage (𝟙 X.left) (isQuasicoherent_homology_derivedPushforward_of_qcqs _)).map
          ((derivedRestrictIsoPullback c₂.immersion).hom.app
            KY) ≫
        (twistedInverseImageIdIsoOfComp X.left).hom.app
          ((quasiCoherentDerivedPullback' c₂.immersion).obj KY) :=
    ((twistedInverseImageIdIsoOfComp X.left).hom.naturality _).symm
  simp only [Category.assoc, Category.id_comp, Category.comp_id]
  rw [hn]
  exact Category.assoc _ _ _

/-- The composition isomorphism of derived pullback followed by a congruence is monoidal. -/
private instance isMonoidal_pullbackCompIso_trans_congr {Z W V : Scheme.{u}} (a : Z ⟶ W)
    (b : W ⟶ V) (c : Z ⟶ V) (h : a ≫ b = c) :
    NatTrans.IsMonoidal (quasiCoherentDerivedPullbackCompIso a b ≪≫
      quasiCoherentDerivedPullbackCongr h).hom :=
  inferInstanceAs (NatTrans.IsMonoidal ((quasiCoherentDerivedPullbackCompIso a b).hom ≫
    (quasiCoherentDerivedPullbackCongr h).hom))

end CompactificationMap

/-! ### Independence of the compactification -/

/-- `𝒪_Y` as an object of `D⁺_QCoh(𝒪_Y)`. -/
abbrev derivedStructureSheafPlus (Z : Scheme.{u}) : quasiCoherentDerivedCategoryPlusOfModel Z :=
  ⟨derivedStructureSheaf Z, DCAG.Duality.KoszulRegular.isBoundedBelow_singleFunctor_obj _⟩

end DCAG.Duality
