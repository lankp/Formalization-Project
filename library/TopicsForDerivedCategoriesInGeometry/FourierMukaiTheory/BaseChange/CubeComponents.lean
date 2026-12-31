/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleDerivedModuleAdjunction
public import Preliminaries.Categories.Adjunction.Unique
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Cube.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.CubeIsomorphisms
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.Morphisms.PseudoCoherent.DerivedPullbackCompositionAgree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction

/-!
# The components of the base change morphisms of integral transforms

For a cube of algebraic spaces, the 2-cells $\alpha^K$ and $\beta^K$ of [GL26, Lemmas 6.11 and 10.1]
(`FMCube.alpha`, `FMCube.beta`, pastings of 2-squares) have as components the composites
`transformPullMap` and `transformPushMap` of AxiomMath's base change map, monoidality or projection
formula map, and composition isomorphisms.  The compatibility of the two with the counits of
$\mathbf{L}t_i^* \dashv \mathbf{R}(t_i)_*$, the counit square of [GL26, Lemma 10.2], follows from
that of the 2-cells.

## Main results

* `DCAG.BaseChange.alpha_app_eq_transformPullMap`: the components of $\alpha^K$.
* `DCAG.BaseChange.beta_app_eq_transformPushMap`: the components of $\beta^K$.
* `DCAG.BaseChange.transformPullMap_comp_counit`: the counit square.
* `DCAG.BaseChange.isIso_transformPullMap_of_isFlat`,
  `DCAG.BaseChange.isIso_transformPushMap_of_isFlat`: $\alpha^K_E$ and $\beta^K_E$ are
  isomorphisms for `E` and `K` with quasi-coherent cohomology.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry AlgebraicGeometry.Space
  DCAG.CategoricalPreliminaries

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The pseudofunctoriality isomorphisms -/

/-- `λ_□` of `tensorPullPushData` is AxiomMath's identification of the two composite pullbacks. -/
lemma lam_hom_eq_pullbackSquareIso {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq g' f' f g) :
    ((tensorPullPushData B S hS).toPullPushData.lam sq).hom =
      (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w).hom ≫
        (smallEtaleDerivedModulePullbackCompIso B S hS f' g).inv := by
  refine (lam_hom_eq_smallEtaleDerivedModulePullbackCompIso sq sq.w.symm).trans ?_
  rw [smallEtaleDerivedModulePullbackSquareIso_hom, Iso.trans_inv, eqToIso.inv]
  exact (Category.assoc _ _ _).symm

/-- The canonical composition isomorphism of derived pushforwards is AxiomMath's
`smallEtaleDerivedPushforwardCompIsoToposHom`: both are conjugate to the composition isomorphism of
derived pullbacks. -/
lemma canonicalPushComp_eq_pushforwardCompIso_symm {X Y Z : AlgebraicSpaces B S hS} (a : X ⟶ Y)
    (b : Y ⟶ Z) :
    canonicalPushComp a b = (smallEtaleDerivedPushforwardCompIsoToposHom B S hS a b).symm :=
  Iso.ext_inv <|
    (congrArg (conjugateEquiv ((pullPushAdj b).comp (pullPushAdj a)) (pullPushAdj (a ≫ b)))
      (congrArg Iso.inv ((canonical_iso_eq_compIso a b (a ≫ b) rfl).trans ((Iso.trans_refl _).trans
        (smallEtaleDerivedModulePullbackCompIso_eq B S hS a b).symm)))).trans
      (Adjunction.rightAdjointUniq_ofNatIsoLeft_hom ((pullPushAdj b).comp (pullPushAdj a))
        (pullPushAdj (a ≫ b)) (smallEtaleDerivedModulePullbackCompIso B S hS a b)).symm

/-- `ρ_□` of `tensorPullPushData` is the composite of AxiomMath's composition isomorphisms of
derived pushforwards. -/
lemma rho_hom_eq_pushforwardCompIso {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y}
    {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : CommSq f' g' g f) :
    ((tensorPullPushData B S hS).toPullPushData.rho sq).hom =
      (smallEtaleDerivedPushforwardCompIsoToposHom B S hS g' f ≪≫
        eqToIso (congrArg (fun k ↦ push k) sq.w.symm) ≪≫
          (smallEtaleDerivedPushforwardCompIsoToposHom B S hS f' g).symm).hom :=
  (PullPushData.rho_hom _ sq).trans (congrArg₂ (· ≫ ·)
    (congrArg Iso.inv (canonicalPushComp_eq_pushforwardCompIso_symm g' f))
    (congrArg₂ (· ≫ ·) rfl (congrArg Iso.hom (canonicalPushComp_eq_pushforwardCompIso_symm f' g))))

/-! ### The components -/

section Transform

variable {W W' Y₁ Y₁' Y₂ Y₂' : AlgebraicSpaces B S hS} {p₁ : W ⟶ Y₁} {p₂ : W ⟶ Y₂}
  {q₁ : W' ⟶ Y₁'} {q₂ : W' ⟶ Y₂'} {t' : W' ⟶ W} {t₁ : Y₁' ⟶ Y₁} {t₂ : Y₂' ⟶ Y₂}
  (h₁ : t' ≫ p₁ = q₁ ≫ t₁) (h₂ : t' ≫ p₂ = q₂ ≫ t₂)

/-- $\alpha^K_E$ is the base change map followed by $\mathbf{R}(q_2)_*$ of the monoidality of
$\mathbf{L}(t')^*$ and the composition isomorphisms of derived pullbacks. -/
theorem transformPullMap_eq (K : D B S hS W) (E : D B S hS Y₁) :
    transformPullMap h₁ h₂ K E =
      smallEtaleDerivedModuleBaseChangeMap B S hS p₂ t₂ q₂ t' h₂
          (tensorObj ((pull p₁).obj E) K) ≫
        (push q₂).map ((smallEtaleDerivedPullbackTensorIso t').hom.app ((pull p₁).obj E, K) ≫
          ((tensor W').map
            ((smallEtaleDerivedModulePullbackSquareIso B S hS p₁ t₁ q₁ t' h₁).hom.app E ≫
              (smallEtaleDerivedModulePullbackCompIso B S hS q₁ t₁).inv.app E)).app
                ((pull t').obj K)) :=
  rfl

/-- $\beta^K_E$ is $\mathbf{R}(p_2)_*$ of the base change map and the projection formula map,
followed by the composition isomorphisms of derived pushforwards. -/
theorem transformPushMap_eq (K : D B S hS W) (E : D B S hS Y₁') :
    transformPushMap h₁ h₂ K E =
      ((push p₂).map
          (((tensor W).map
              (smallEtaleDerivedModuleBaseChangeMap B S hS t₁ p₁ t' q₁ h₁.symm E)).app K ≫
            smallEtaleProjectionFormulaMap B S hS t' ((pull q₁).obj E) K) ≫
        (smallEtaleDerivedPushforwardCompIsoToposHom B S hS t' p₂ ≪≫
          eqToIso (congrArg (fun f ↦ push f) h₂) ≪≫
            (smallEtaleDerivedPushforwardCompIsoToposHom B S hS q₂ t₂).symm).hom.app
          (tensorObj ((pull q₁).obj E) ((pull t').obj K)) :
        (spanTransform p₁ p₂ K).obj ((push t₁).obj E) ⟶
          (push t₂).obj ((spanTransform q₁ q₂ ((pull t').obj K)).obj E)) :=
  congrArg₂ (· ≫ ·) rfl (congrArg (fun τ ↦ NatTrans.app τ _) rfl)

end Transform

variable (C : FMCube (AlgebraicSpaces B S hS)) (K : D B S hS C.Y₁₂)

/-- **The components of $\alpha^K$** ([GL26, proof of Lemma 6.11]): flat base change, monoidality
of the derived pullback, pseudofunctoriality. -/
theorem alpha_app_eq_transformPullMap (E : D B S hS C.Y₁) :
    (C.alpha (tensorPullPushData B S hS) K).app E =
      transformPullMap C.isPullback₁.w C.isPullback₂.w K E := by
  refine (C.alpha_app (tensorPullPushData B S hS) K E).trans ?_
  have hl : ((tensorPullPushData B S hS).tensorRight C.Y₁₂T
      (((tensorPullPushData B S hS).pull C.t').obj K)).map
        (((tensorPullPushData B S hS).lam C.sq₁).hom.app E) =
      ((tensor C.Y₁₂T).map (((smallEtaleDerivedModulePullbackSquareIso B S hS C.f'₂ C.t₁ C.g'₂ C.t'
        C.isPullback₁.w).hom ≫ (smallEtaleDerivedModulePullbackCompIso B S hS C.g'₂
          C.t₁).inv).app E)).app ((pull C.t').obj K) :=
    congrArg (fun τ ↦ ((tensorPullPushData B S hS).tensorRight C.Y₁₂T
      (((tensorPullPushData B S hS).pull C.t').obj K)).map (NatTrans.app τ E))
      (lam_hom_eq_pullbackSquareIso C.sq₁)
  have hθ : ((tensorPullPushData B S hS).theta C.sq₂).app
        (((tensorPullPushData B S hS).tensorRight C.Y₁₂ K).obj
          (((tensorPullPushData B S hS).pull C.f'₂).obj E)) =
      smallEtaleDerivedModuleBaseChangeMap B S hS C.f'₁ C.t₂ C.g'₁ C.t' C.isPullback₂.w
        (tensorObj ((pull C.f'₂).obj E) K) :=
    theta_app_eq_baseChangeMap C.sq₂ C.isPullback₂.w _
  rw [transformPullMap_eq, hθ, hl]
  exact congrArg (fun τ ↦ _ ≫ (push C.g'₁).map (_ ≫ ((tensor C.Y₁₂T).map τ).app _))
    (NatTrans.comp_app _ _ _)

/-- A component of a natural transformation at two equal objects.  The kernel compares the
components of `ρ_□`, or of a counit, at two spellings of one object by unfolding the transformation;
this lemma replaces that comparison by one of the objects. -/
private lemma app_heq_of_eq {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (τ : F ⟶ G)
    {M M' : C} (h : M' = M) {b : F.obj M ⟶ G.obj M} (hb : τ.app M = b) : HEq (τ.app M') b := by
  subst h
  exact heq_of_eq hb

/-- **The components of $\beta^K$** ([GL26, proof of Lemma 10.1]): flat base change, the projection
formula, pseudofunctoriality. -/
theorem beta_app_eq_transformPushMap (E : D B S hS C.Y₁T) :
    (C.beta (tensorPullPushData B S hS) K).app E =
      transformPushMap C.isPullback₁.w C.isPullback₂.w K E := by
  refine (C.beta_app (tensorPullPushData B S hS) K E).trans ?_
  rw [transformPushMap_eq]
  exact congrArg₂ (· ≫ ·) (congrArg (push C.f'₁).map (congrArg₂ (· ≫ ·)
      (congrArg ((tensorPullPushData B S hS).tensorRight C.Y₁₂ K).map
        (theta_app_eq_baseChangeMap C.sq₁ C.isPullback₁.w.symm E)) (projMap_app_eq C.t' K _)))
    (eq_of_heq (app_heq_of_eq ((tensorPullPushData B S hS).rho C.sq₂).hom
      (M := tensorObj ((pull C.g'₂).obj E) ((pull C.t').obj K))
      (M' := ((tensorPullPushData B S hS).tensorRight C.Y₁₂T
        (((tensorPullPushData B S hS).pull C.t').obj K)).obj
          (((tensorPullPushData B S hS).pull C.g'₂).obj E)) rfl
      (congrArg (fun τ ↦ NatTrans.app τ (tensorObj ((pull C.g'₂).obj E) ((pull C.t').obj K)))
        (rho_hom_eq_pushforwardCompIso C.sq₂))))

/-- **The counit square of $\alpha^K$ and $\beta^K$** ([GL26, proof of Lemma 10.2]): for the counits
$\xi^i$ of $\mathbf{L}t_i^* \dashv \mathbf{R}(t_i)_*$ and `E` in $D(\mathcal{O}_{Y_1 \times_S T})$,
$\Phi_{\mathbf{L}(t')^*K}(\xi^1_E) \circ \alpha^K_{\mathbf{R}(t_1)_*E} =
\xi^2 \circ \mathbf{L}t_2^*(\beta^K_E)$. -/
theorem transformPullMap_comp_counit (E : D B S hS C.Y₁T) :
    transformPullMap C.isPullback₁.w C.isPullback₂.w K ((push C.t₁).obj E) ≫
        (spanTransform C.g'₂ C.g'₁ ((pull C.t').obj K)).map ((pullPushAdj C.t₁).counit.app E) =
      (pull C.t₂).map (transformPushMap C.isPullback₁.w C.isPullback₂.w K E) ≫
        (pullPushAdj C.t₂).counit.app
          ((spanTransform C.g'₂ C.g'₁ ((pull C.t').obj K)).obj E) := by
  have h := (counitSquare_iff_app _ _ _ _).1
    (C.counitSquare_alpha_beta (tensorPullPushData B S hS) K) E
  refine Eq.trans (congrArg₂ (· ≫ ·) (alpha_app_eq_transformPullMap C K
      (((tensorPullPushData B S hS).push C.t₁).obj E)).symm rfl)
    (h.trans (congrArg₂ (· ≫ ·) (congrArg (pull C.t₂).map (beta_app_eq_transformPushMap C K E)) ?_))
  exact eq_of_heq (app_heq_of_eq (pullPushAdj C.t₂).counit
    (M := (spanTransform C.g'₂ C.g'₁ ((pull C.t').obj K)).obj E)
    (M' := (C.ΦT (tensorPullPushData B S hS) K).obj E) rfl rfl)

/-! ### Naturality and invertibility -/

/-- $\alpha^K_E$ is natural in `E`. -/
theorem transformPullMap_naturality {E E' : D B S hS C.Y₁} (g : E ⟶ E') :
    (pull C.t₂).map ((spanTransform C.f'₂ C.f'₁ K).map g) ≫
        transformPullMap C.isPullback₁.w C.isPullback₂.w K E' =
      transformPullMap C.isPullback₁.w C.isPullback₂.w K E ≫
        (spanTransform C.g'₂ C.g'₁ ((pull C.t').obj K)).map ((pull C.t₁).map g) := by
  rw [← alpha_app_eq_transformPullMap, ← alpha_app_eq_transformPullMap]
  exact (C.alpha (tensorPullPushData B S hS) K).naturality g

/-- $\beta^K_E$ is natural in `E`. -/
theorem transformPushMap_naturality {E E' : D B S hS C.Y₁T} (g : E ⟶ E') :
    (spanTransform C.f'₂ C.f'₁ K).map ((push C.t₁).map g) ≫
        transformPushMap C.isPullback₁.w C.isPullback₂.w K E' =
      transformPushMap C.isPullback₁.w C.isPullback₂.w K E ≫
        (push C.t₂).map ((spanTransform C.g'₂ C.g'₁ ((pull C.t').obj K)).map g) := by
  rw [← beta_app_eq_transformPushMap, ← beta_app_eq_transformPushMap]
  exact (C.beta (tensorPullPushData B S hS) K).naturality g

variable {K} (hK : Dqc C.Y₁₂ K)
include hK

/-- $\alpha^K_E$ is an isomorphism for `E` and `K` with quasi-coherent cohomology, if `f'₁` (`p₂` in
[GL26, Lemma 6.11]) is flat, quasi-compact and quasi-separated. -/
theorem isIso_transformPullMap_of_isFlat (hfl : IsFlat B S hS C.f'₁.hom)
    (hqc : IsQuasiCompact B S hS C.f'₁.hom) (hqs : IsQuasiSeparated B S hS C.f'₁.hom)
    {E : D B S hS C.Y₁} (hE : Dqc C.Y₁ E) :
    IsIso (transformPullMap C.isPullback₁.w C.isPullback₂.w K E) := by
  rw [← alpha_app_eq_transformPullMap]
  exact isIso_alpha_app_of_isFlat C hfl hqc hqs hK E hE

/-- $\beta^K_E$ is an isomorphism for `E` and `K` with quasi-coherent cohomology, if `f'₂` (`p₁` in
[GL26, Lemma 10.1]) is flat and `t₁`, `t'` are quasi-compact and quasi-separated. -/
theorem isIso_transformPushMap_of_isFlat (hfl : IsFlat B S hS C.f'₂.hom)
    (ht₁qc : IsQuasiCompact B S hS C.t₁.hom) (ht₁qs : IsQuasiSeparated B S hS C.t₁.hom)
    (hqc : IsQuasiCompact B S hS C.t'.hom) (hqs : IsQuasiSeparated B S hS C.t'.hom)
    {E : D B S hS C.Y₁T} (hE : Dqc C.Y₁T E) :
    IsIso (transformPushMap C.isPullback₁.w C.isPullback₂.w K E) := by
  rw [← beta_app_eq_transformPushMap]
  exact isIso_beta_app_of_isFlat C hfl ht₁qc ht₁qs hqc hqs hK E hE

end DCAG.BaseChange
