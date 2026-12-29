/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/UpperShriekPullbackComparisonComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekPullbackComparisonCanonical
public import Preliminaries.Categories.Monoidal.ComparisonMapIdentity
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekPullbackComparisonCanonicalMaps

/-!
# The map `μ_{f,K}` and composition

For morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of `AlgebraicGeometry.FTS S`, the maps `μ` of
[Stacks, Tag 0B6T] for `f`, `g` and `g ∘ f` are compatible with the isomorphism
`(g ∘ f)^! ≅ f^! ∘ g^!` of [Stacks, Tag 0ATX] (`DCAG.Duality.upperShriekCompIso`). The proof is
the source's: compute `(g ∘ f)^!` through a compactification `P` of `X` over `Z` proper over a
compactification `Ȳ` of `Y`, apply [Stacks, Tag 0B6R] to `P ⟶ Ȳ ⟶ Z`, restrict to the inverse
image `Q` of `Y` by [Stacks, Tag 0B6P], and remove the auxiliary compactifications with the
independence of `μ` of the compactification.

## Main results

* `DCAG.Duality.CompCompactification.upperShriekCompHom_app_eq` — the comparison
  `(f ≫ g)^! ⟶ f^! ∘ g^!` at `P` and `Q` through the base change map along derived pullback.

## References

* [Stacks Project, Tag 0B6T](https://stacks.math.columbia.edu/tag/0B6T)
* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
* [Stacks Project, Tag 0B6R](https://stacks.math.columbia.edu/tag/0B6R)
* [Stacks Project, Tag 0B6P](https://stacks.math.columbia.edu/tag/0B6P)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.Duality.DerivedPushforward

universe u

/-! ### Coherence of the composition isomorphisms of derived pullback for `X ⊆ Q ⊆ P ⟶ Ȳ ⟶ Z` -/

namespace DCAG.Duality.CompCompactification

variable {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] {X Y Z : FTS S}
  (f : X ⟶ Y) (g : Y ⟶ Z) (cg : CompactificationOf (Over.mk g.left))
  (cfg : CompactificationOf (Over.mk (f ≫ g).left))

/-- The base change map `a_{P/Ȳ} ⋙ L(Q ⟶ P)^* ⟶ L(Y ⟶ Ȳ)^* ⋙ a_{Q/Y}` of the right adjoints for
the cartesian square `Q ⊆ P` over `Y ⊆ Ȳ`, built with derived pullback. -/
abbrev restrictBaseChange :=
  haveI := isIso_rightAdjointSquare_of_isOpenImmersion (pullback.fst (proj f g cg cfg) cg.immersion)
    (pullback.snd (proj f g cg cfg) cg.immersion) (proj f g cg cfg) cg.immersion
    (IsPullback.of_hasPullback _ _)
  DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange
    (quasiCoherentDerivedAdjunction (proj f g cg cfg) (isQuasicoherent_homology_derivedPullback' _)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
    (quasiCoherentDerivedAdjunction (pullback.snd (proj f g cg cfg) cg.immersion)
      (isQuasicoherent_homology_derivedPullback' _)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
    (quasiCoherentDerivedAdjunction cg.immersion (isQuasicoherent_homology_derivedPullback' _)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
    (quasiCoherentDerivedAdjunction (pullback.fst (proj f g cg cfg) cg.immersion)
      (isQuasicoherent_homology_derivedPullback' _)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
    (quasiCoherentDerivedPullbackCompIso (pullback.snd (proj f g cg cfg) cg.immersion)
      cg.immersion)
    (quasiCoherentDerivedPullbackCompIso (pullback.fst (proj f g cg cfg) cg.immersion)
        (proj f g cg cfg) ≪≫
      quasiCoherentDerivedPullbackCongr
        (IsPullback.of_hasPullback (proj f g cg cfg) cg.immersion).w)
    (twistedInverseImageAdjunction (proj f g cg cfg)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
    (twistedInverseImageAdjunction (pullback.snd (proj f g cg cfg) cg.immersion)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _))

/-- `L(X ⟶ P)^* ≅ L(Q ⟶ P)^* ⋙ L(X ⟶ Q)^*`. -/
abbrev restrictPullbackIso :
    quasiCoherentDerivedPullback' (ι f g cg cfg) ≅
      quasiCoherentDerivedPullback' (pullback.fst (proj f g cg cfg) cg.immersion) ⋙
        quasiCoherentDerivedPullback' (restrictι f g cg cfg) :=
  quasiCoherentDerivedPullbackCongr (pullback.lift_fst _ _ _).symm ≪≫
    (quasiCoherentDerivedPullbackCompIso (restrictι f g cg cfg) (pullback.fst _ _)).symm

omit [CompactSpace S] [QuasiSeparatedSpace S] in
private lemma compHom_app_aux {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B₁ B₂ : D} {E₀ E₁ E₂ E₃ : C} (x : A ⟶ B₁) (a : B₁ ⟶ B₂) (b : B₂ ⟶ F.obj E₀)
    (u : E₀ ⟶ E₁) (γ : E₁ ⟶ E₂) (w : E₂ ⟶ E₃) :
    (x ≫ ((a ≫ (b ≫ F.map u)) ≫ (𝟙 _ ≫ 𝟙 _))) ≫ F.map γ ≫ (𝟙 _ ≫ F.map w) ≫ 𝟙 _ =
      x ≫ (a ≫ b) ≫ F.map (u ≫ γ ≫ w) := by
  simp

/-- **The comparison `(f ≫ g)^! ⟶ f^! ∘ g^!` at `P` and `Q` through derived pullback**: it is
`L(X ⟶ P)^*` of `a_{P/Z} ≅ a_{P/Ȳ} ∘ a_{Ȳ/Z}`, the identification
`L(X ⟶ P)^* ≅ L(Q ⟶ P)^* ⋙ L(X ⟶ Q)^*`, and `L(X ⟶ Q)^*` of the base change map along derived
pullback for `Q ⊆ P` over `Y ⊆ Ȳ`. -/
theorem upperShriekCompHom_app_eq (K : quasiCoherentDerivedCategory Z.left) :
    (upperShriekCompHom f g cg cfg).app K =
      (quasiCoherentDerivedPullback' (ι f g cg cfg)).map
          ((twistedInverseImageCompIso (proj f g cg cfg) cg.toBase _ _ _).hom.app K) ≫
        (restrictPullbackIso f g cg cfg).hom.app ((aProj f g cg cfg).obj ((aBase g cg).obj K)) ≫
        (pullRes f g cg cfg).map
          ((restrictBaseChange f g cg cfg).app ((aBase g cg).obj K)) := by
  have hs : (srcIso f g cg cfg).hom.app K =
      (quasiCoherentDerivedPullback' (ι f g cg cfg)).map
          ((twistedInverseImageCompIso (proj f g cg cfg) cg.toBase _ _ _).hom.app K) ≫
        (((quasiCoherentDerivedPullbackCongr (pullback.lift_fst _ _ _).symm).hom.app
            ((aProj f g cg cfg).obj ((aBase g cg).obj K)) ≫
          ((quasiCoherentDerivedPullbackCompIso (restrictι f g cg cfg) (pullback.fst _ _)).inv.app
            ((aProj f g cg cfg).obj ((aBase g cg).obj K)) ≫
          (pullRes f g cg cfg).map ((restrictedDerivedRestrictAdjointIso
            (pullback.fst (proj f g cg cfg) cg.immersion)).inv.app
              ((aProj f g cg cfg).obj ((aBase g cg).obj K))))) ≫ (𝟙 _ ≫ 𝟙 _)) :=
    rfl
  have hm : (midIso f g cg cfg).hom.app K =
      (𝟙 _ ≫ (pullRes f g cg cfg).map ((aRes f g cg cfg).map
        ((restrictedDerivedRestrictAdjointIso cg.immersion).hom.app ((aBase g cg).obj K)))) ≫
        𝟙 _ :=
    rfl
  rw [restrictBaseChange, rightAdjointBaseChange_app_eq_twistedInverseImageRestrictionMap
    (pullback.fst (proj f g cg cfg) cg.immersion) (pullback.snd (proj f g cg cfg) cg.immersion)
    (proj f g cg cfg) cg.immersion (IsPullback.of_hasPullback _ _)]
  change (srcIso f g cg cfg).hom.app K ≫ (step₃ f g cg cfg).app K ≫
    (midIso f g cg cfg).hom.app K = _
  rw [hs, hm]
  exact compHom_app_aux _ _ _ _ _ _ _

/-! ### The compatibility of `μ` with composition at the compactifications `P`, `Q` and `Ȳ` -/

section Pentagon

variable [AlgebraicGeometry.IsNoetherian S]

/-- `𝒪_Z` is bounded below, so the map of [Stacks, Tag 0A9L] for `Q ⊆ P` over `Y ⊆ Ȳ` is
invertible at `ā_Ȳ(𝒪_Z)`. -/
instance isIso_restrictionMap_app_structureSheaf :
    IsIso ((restrictionMap f g cg cfg).app
      ((aBase g cg).obj (DerivedPushforward.derivedStructureSheaf Z.left))) :=
  isIso_twistedInverseImageRestrictionMap_app_of_isProper _ _ _ _ _ _
    (isBoundedBelow_twistedInverseImage_obj cg.toBase _
      (DCAG.Duality.KoszulRegular.isBoundedBelow_singleFunctor_obj _))

end Pentagon

end DCAG.Duality.CompCompactification

end
