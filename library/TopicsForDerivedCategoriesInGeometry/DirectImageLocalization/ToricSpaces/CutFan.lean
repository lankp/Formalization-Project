/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.ToricSpaces.Basic
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ToricSchemes.Fans.CutFan
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FibreDimension
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperYoneda
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.LocalProperties.EtaleLocalList
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleLocality
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Quot.CurvesH01
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinMorphisms.OpenLocus
import SchemeTheory.ToricSchemes.CutMap
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.IndexTests
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.StructureUnit
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibrationBaseChange
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureCone
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureUnitAffine

/-!
# Cutting a fan along a hyperplane, over an algebraic space

Let `Δ` be a fan, `u` an element of `M`, and `X` a Noetherian algebraic space.  The morphism
$X_{Δ_u} ×_{\mathrm{Spec}\,R} X → X_Δ ×_{\mathrm{Spec}\,R} X$ is proper, the derived direct image of
its structure sheaf is the structure sheaf, and its fibres have dimension at most `1`.  Étale
locally on the target it is the morphism of schemes over $\mathrm{Spec}\,Λ[S_σ]$.

## Main results

* `DCAG.Toric.isProperHom_toricProductMap_cutFan`,
  `DCAG.Toric.isStructureUnitIso_toricProductMap_cutFan` and
  `DCAG.Toric.fibreDimensionLE_toricProductMap_cutFan`: the morphism of the refinement of a fan by
  one cut is proper, with fibres of dimension at most one, and the direct image of the structure
  sheaf is the structure sheaf (Lemma B.6).

## References

* [Lan26m] P. Lank, Lemma B.6.

## Tags

toric scheme, fan, algebraic space, direct image, dimension of fibres
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.DirectImageLocalization
open scoped TensorProduct

universe u v

namespace DCAG.Toric

open DCAG.IntegralTransform DCAG.IntegralTransform.Elliptic
  DCAG.Examples.Elliptic

attribute [local instance] pointTopology
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {R : Type u} [CommRing R] (b : S ⟶ Spec (.of R))
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Δ Δ' : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))} [IsFan Δ] [IsFan Δ']
  {X : AlgebraicSpaces B S hS}

/-! ### Étale charts -/

/-- The condition on the unit is étale local on the target: if `φ i : U i ⟶ X` are étale morphisms
that cover `|X|` and the base changes of a proper morphism `f : Y ⟶ X` along them satisfy it, then
`f` does. -/
private theorem isStructureUnitIso_of_forall_isPullback {ι : Type*} {Y : AlgebraicSpaces B S hS}
    {f : Y ⟶ X} (hf : IsProperHom f) {U V : ι → AlgebraicSpaces B S hS} {φ : ∀ i, U i ⟶ X}
    (hφ : ∀ i, IsEtale B S hS (φ i).hom) (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i)))
    {ψ : ∀ i, V i ⟶ Y} {f' : ∀ i, V i ⟶ U i} (sq : ∀ i, IsPullback (ψ i) (f' i) f (φ i))
    (h : ∀ i, IsStructureUnitIso (f' i)) : IsStructureUnitIso f := by
  refine (Triangle.isZero₃_iff_isIso₁ _ (structureConeTriangle_distinguished f)).1
    (isZero_of_forall_isZero_pull hφ hcov _ fun i ↦ ?_)
  obtain ⟨e⟩ := nonempty_pull_structureCone_iso (sq i) (isQuasiCompact_of_isProper hf)
    (isQuasiSeparated_of_isProper hf)
    (torIndependent_of_isFlat_left (φ i) f (isFlat_of_isEtale B S hS (hφ i))).symm
  exact ((Triangle.isZero₃_iff_isIso₁ _
    (structureConeTriangle_distinguished (f' i))).2 (h i)).of_iso e

/-- A scheme `Z` with a morphism to $X_Δ$ and a morphism to an object `U` of the site that agree on
$\mathrm{Spec}\,R$ has a morphism to $X_Δ ×_{\mathrm{Spec}\,R} S$ over `S`. -/
private noncomputable def liftObject {U Z : BigFppfOver B S hS} (c : Z ⟶ U)
    (a : (BigFppfOver.toScheme B S hS).obj Z ⟶ toricScheme R Δ)
    (h : a ≫ toricScheme.toSpec R Δ =
      (BigFppfOver.toScheme B S hS).map c ≫ U.hom.hom ≫ b) : Z ⟶ toricObject hS b Δ :=
  Over.homMk ⟨pullback.lift a ((BigFppfOver.toScheme B S hS).map c ≫ U.hom.hom)
    (by rw [Category.assoc]; exact h)⟩
    (InducedCategory.hom_ext ((pullback.lift_snd _ _ _).trans
      (congrArg (fun a ↦ a.hom) (Over.w c))))

private theorem map_liftObject {U Z : BigFppfOver B S hS} (c : Z ⟶ U)
    (a : (BigFppfOver.toScheme B S hS).obj Z ⟶ toricScheme R Δ)
    (h : a ≫ toricScheme.toSpec R Δ = (BigFppfOver.toScheme B S hS).map c ≫ U.hom.hom ≫ b) :
    (BigFppfOver.toScheme B S hS).map (liftObject b c a h) =
      pullback.lift a ((BigFppfOver.toScheme B S hS).map c ≫ U.hom.hom)
        (by rw [Category.assoc]; exact h) :=
  rfl

/-- If `Z` is the fibre product of $X_Δ$ and `U` over $\mathrm{Spec}\,R$, then it is the fibre
product of $X_Δ ×_{\mathrm{Spec}\,R} S$ and `U` over `S`. -/
private theorem isPullback_liftObject {U Z : BigFppfOver B S hS} (c : Z ⟶ U)
    {a : (BigFppfOver.toScheme B S hS).obj Z ⟶ toricScheme R Δ}
    (sq : IsPullback a ((BigFppfOver.toScheme B S hS).map c) (toricScheme.toSpec R Δ)
      (U.hom.hom ≫ b)) :
    IsPullback (liftObject b c a sq.w) c (Over.mkIdTerminal.from _) (Over.mkIdTerminal.from _) := by
  have hU : (BigFppfOver.toScheme B S hS).map (Over.mkIdTerminal.from U) = U.hom.hom :=
    (Category.comp_id _).symm.trans (congrArg (fun a ↦ a.hom) (Over.w (Over.mkIdTerminal.from U)))
  have sq' (p) (hp : p = pullback.snd (toricScheme.toSpec R Δ) b) (q) (hq : q = U.hom.hom) :
      IsPullback (pullback.lift a ((BigFppfOver.toScheme B S hS).map c ≫ U.hom.hom)
        (by rw [Category.assoc]; exact sq.w)) ((BigFppfOver.toScheme B S hS).map c) p q := by
    rw [hp, hq]
    exact .of_right (h₁₂ := pullback.fst _ b) (h₂₂ := b) (by rw [pullback.lift_fst]; exact sq)
      (pullback.lift_snd _ _ _) (.of_hasPullback _ _)
  exact .of_map (BigFppfOver.toScheme B S hS) (Over.mkIdTerminal.hom_ext _ _)
    (sq' _ (map_from_toricObject b) _ hU)

/-- A fibre product `W` of schemes over $X_{Δ'} → X_Δ$ and a scheme `Z` over
$X_Δ ×_{\mathrm{Spec}\,R} U$ is a fibre product over
$X_{Δ'} ×_{\mathrm{Spec}\,R} S → X_Δ ×_{\mathrm{Spec}\,R} S$. -/
private theorem isPullback_liftObject_of_isPullback (h : IsRefinement Δ' Δ)
    {U P Z W : BigFppfOver B S hS} (c : P ⟶ U)
    {a : (BigFppfOver.toScheme B S hS).obj P ⟶ toricScheme R Δ}
    (ha : a ≫ toricScheme.toSpec R Δ = (BigFppfOver.toScheme B S hS).map c ≫ U.hom.hom ≫ b)
    (j : Z ⟶ P) (π : W ⟶ Z) {k : (BigFppfOver.toScheme B S hS).obj W ⟶ toricScheme R Δ'}
    (hk : k ≫ toricScheme.toSpec R Δ' =
      (BigFppfOver.toScheme B S hS).map (π ≫ j ≫ c) ≫ U.hom.hom ≫ b)
    (sq : IsPullback k ((BigFppfOver.toScheme B S hS).map π) (toricScheme.map R h)
      ((BigFppfOver.toScheme B S hS).map j ≫ a)) :
    IsPullback (liftObject b (π ≫ j ≫ c) k hk) π (toricObjectMap hS b h)
      (j ≫ liftObject b c a ha) := by
  have hw : liftObject b (π ≫ j ≫ c) k hk ≫ toricObjectMap hS b h =
      π ≫ j ≫ liftObject b c a ha := by
    refine Over.OverMorphism.ext (ObjectProperty.hom_ext _ (pullback.hom_ext ?_ ?_))
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_fst _ _ _)).trans
          (sq.w.trans ?_)))
      exact (congrArg (fun t ↦ (BigFppfOver.toScheme B S hS).map π ≫
        (BigFppfOver.toScheme B S hS).map j ≫ t) (pullback.lift_fst _ _ _).symm).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
    · exact congrArg (fun a ↦ a.hom) ((Over.w (liftObject b _ k hk ≫ toricObjectMap hS b h)).trans
        (Over.w (π ≫ j ≫ liftObject b c a ha)).symm)
  have sq' (k') (hk' : k' = k) (a') (ha' : a' = (BigFppfOver.toScheme B S hS).map j ≫ a) :
      IsPullback k' ((BigFppfOver.toScheme B S hS).map π) (toricScheme.map R h) a' := by
    rwa [hk', ha']
  exact .of_map (BigFppfOver.toScheme B S hS) hw (.of_right
    (sq' _ (pullback.lift_fst _ _ _) _ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))))
    ((BigFppfOver.toScheme B S hS).congr_map hw) (isPullback_map_toricObjectMap hS b h))

/-- An étale morphism `g : U ⟶ X` from a scheme gives an étale morphism from the scheme
$X_Δ ×_{\mathrm{Spec}\,R} U$ to $X_Δ ×_{\mathrm{Spec}\,R} X$; it is surjective if `g` is. -/
private theorem isPullback_lift_toricProduct {U Z : BigFppfOver B S hS} (g : schemeSpace U ⟶ X)
    (c : Z ⟶ U) {a : (BigFppfOver.toScheme B S hS).obj Z ⟶ toricScheme R Δ}
    (sq : IsPullback a ((BigFppfOver.toScheme B S hS).map c) (toricScheme.toSpec R Δ)
      (U.hom.hom ≫ b)) :
    IsPullback (schemeSpaceMap c)
      (prod.lift (schemeSpaceMap (liftObject b c a sq.w)) (schemeSpaceMap c ≫ g) :
        schemeSpace Z ⟶ toricProduct b Δ X) g prod.snd := by
  obtain ⟨x, hx⟩ := isPullback_toricProduct_snd b Δ X
  have h := isPullback_schemeSpaceMap_iff.2 (isPullback_liftObject b c sq)
  have e : schemeSpaceMap (Over.mkIdTerminal.from U) = g ≫ x :=
    ObjectProperty.hom_ext _ ((IsTerminal.isTerminalObj yoneda _ Over.mkIdTerminal).hom_ext _ _)
  rw [e] at h
  exact (IsPullback.of_right (h₁₂ := prod.fst) (h₂₂ := x) (by rw [prod.lift_fst]; exact h)
    (prod.lift_snd _ _) hx).flip

/-- In the situation of `isPullback_liftObject_of_isPullback`, let `g : U ⟶ X` be a morphism from
the scheme `U`.  Then `W` is a fibre product over
$X_{Δ'} ×_{\mathrm{Spec}\,R} X → X_Δ ×_{\mathrm{Spec}\,R} X$. -/
private theorem isPullback_lift_toricProductMap (h : IsRefinement Δ' Δ)
    {U P Z W : BigFppfOver B S hS} (g : schemeSpace U ⟶ X) (c : P ⟶ U)
    {a : (BigFppfOver.toScheme B S hS).obj P ⟶ toricScheme R Δ}
    (ha : a ≫ toricScheme.toSpec R Δ = (BigFppfOver.toScheme B S hS).map c ≫ U.hom.hom ≫ b)
    (j : Z ⟶ P) (π : W ⟶ Z) {k : (BigFppfOver.toScheme B S hS).obj W ⟶ toricScheme R Δ'}
    (hk : k ≫ toricScheme.toSpec R Δ' =
      (BigFppfOver.toScheme B S hS).map (π ≫ j ≫ c) ≫ U.hom.hom ≫ b)
    (sq : IsPullback k ((BigFppfOver.toScheme B S hS).map π) (toricScheme.map R h)
      ((BigFppfOver.toScheme B S hS).map j ≫ a))
    {φ : schemeSpace Z ⟶ toricProduct b Δ X} (hφ : φ = schemeSpaceMap j ≫
      prod.lift (schemeSpaceMap (liftObject b c a ha)) (schemeSpaceMap c ≫ g)) :
    IsPullback (prod.lift (schemeSpaceMap (liftObject b (π ≫ j ≫ c) k hk))
      (schemeSpaceMap π ≫ φ ≫ prod.snd) : schemeSpace W ⟶ toricProduct b Δ' X) (schemeSpaceMap π)
        (toricProductMap b h X) φ := by
  have sqS := isPullback_schemeSpaceMap_iff.2
    (isPullback_liftObject_of_isPullback b h c ha j π hk sq)
  have e : schemeSpaceMap (j ≫ liftObject b c a ha) = φ ≫ prod.fst := by
    rw [hφ, Category.assoc, prod.lift_fst]
    exact ObjectProperty.hom_ext _ (yoneda.map_comp _ _)
  rw [e] at sqS
  refine IsPullback.of_right (h₁₂ := prod.fst) (h₂₂ := prod.fst) (by rwa [prod.lift_fst]) ?_
    (isPullback_toricProductMap b X _)
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, toricProductMap_fst, prod.lift_fst_assoc, sqS.w]
    exact (Category.assoc _ _ _).symm
  · rw [Category.assoc, toricProductMap_snd, prod.lift_snd]
    exact (Category.assoc _ _ _).symm

/-- The charts of `exists_chart` over the affine open subschemes `Z'` of the base change `P` of the
toric scheme to an affine scheme `U` over `X`. -/
private theorem exists_chart_of_isPullback (u : M) {U P : BigFppfOver B S hS}
    {g : schemeSpace U ⟶ X} {c : P ⟶ U}
    {a : (BigFppfOver.toScheme B S hS).obj P ⟶ toricScheme R Δ}
    (sq : IsPullback a ((BigFppfOver.toScheme B S hS).map c) (toricScheme.toSpec R Δ)
      (U.hom.hom ≫ b))
    (hφ : IsEtale B S hS (prod.lift (schemeSpaceMap (liftObject b c a sq.w))
      (schemeSpaceMap c ≫ g) : schemeSpace P ⟶ toricProduct b Δ X).hom)
    (p : Pts (schemeSpace P)) {Z' W' : Scheme.{u}}
    {j : Z' ⟶ (BigFppfOver.toScheme B S hS).obj P} {π : W' ⟶ Z'}
    {k : W' ⟶ toricScheme R (cutFan Δ u)} (hZ : IsAffine Z')
    (hj : AlgebraicGeometry.IsOpenImmersion j) (hjc : AlgebraicGeometry.QuasiCompact j)
    (hz : schemePointsHomeomorph B S hS P p ∈ Set.range j)
    (sqW : IsPullback k π (toricScheme.map R (isRefinement_cutFan Δ u)) (j ≫ a))
    (h0 : IsIso π.appTop)
    (h : ∀ q, 0 < q → IsZero (((DCAG.Cohomology.sectionsFunctor W' ⊤).rightDerived q).obj
      (SheafOfModules.unit W'.ringCatSheaf))) :
    ∃ (V W : AlgebraicSpaces B S hS) (φ : V ⟶ toricProduct b Δ X)
      (ψ : W ⟶ toricProduct b (cutFan Δ u) X) (π : W ⟶ V), IsEtale B S hS φ.hom ∧
        ptsMap (prod.lift (schemeSpaceMap (liftObject b c a sq.w)) (schemeSpaceMap c ≫ g) :
          schemeSpace P ⟶ toricProduct b Δ X) p ∈ Set.range (ptsMap φ) ∧
        IsPullback ψ π (toricProductMap b (isRefinement_cutFan Δ u) X) φ ∧
        IsStructureUnitIso π := by
  have hZ' : B.Contains Z' :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact j P.left.property
  have hπ : IsProper π := MorphismProperty.of_isPullback (P := @IsProper) sqW
    (toricScheme.isProper_map_cutFan R u)
  have hW' : B.Contains W' := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact π hZ'
  let Z : BigFppfOver B S hS := Over.mk ((⟨j⟩ : B.obj hZ' ⟶ P.left) ≫ P.hom)
  let W : BigFppfOver B S hS := Over.mk ((⟨π⟩ : B.obj hW' ⟶ Z.left) ≫ Z.hom)
  let j' : Z ⟶ P := Over.homMk ⟨j⟩ rfl
  let π' : W ⟶ Z := Over.homMk ⟨π⟩ rfl
  obtain ⟨z, hz⟩ := hz
  let φ : schemeSpace Z ⟶ toricProduct b Δ X := schemeSpaceMap j' ≫
    prod.lift (schemeSpaceMap (liftObject b c _ sq.w)) (schemeSpaceMap c ≫ g)
  have hp : IsProperHom (schemeSpaceMap π') := (isProper_yoneda_map_iff B S hS _).2 hπ
  have hw : k ≫ toricScheme.toSpec R (cutFan Δ u) =
      (BigFppfOver.toScheme B S hS).map (π' ≫ j' ≫ c) ≫ U.hom.hom ≫ b := by
    rw [← toricScheme.map_toSpec R (isRefinement_cutFan Δ u), reassoc_of% sqW.w]
    exact congrArg (π ≫ j ≫ ·) sq.w
  refine ⟨schemeSpace Z, schemeSpace W, φ, prod.lift (schemeSpaceMap (liftObject b _ k hw))
    (schemeSpaceMap π' ≫ φ ≫ prod.snd), schemeSpaceMap π', ?_, ?_,
    isPullback_lift_toricProductMap b (isRefinement_cutFan Δ u) g c sq.w j' π' hw sqW rfl, ?_⟩
  · exact isEtale_comp B S hS (isEtale_of_isOpenImmersion B S hS
      (isOpenImmersion_yoneda_map B S hS j' hj)) hφ
  · refine ⟨(schemePointsHomeomorph B S hS Z).symm z, ?_⟩
    refine (BaseChange.ptsMap_comp_apply _ _ _).trans (congrArg _ ?_)
    exact ((schemePointsHomeomorph_symm_naturality B S hS j' z).trans
      ((congrArg _ hz).trans (Homeomorph.symm_apply_apply _ _)))
  · exact Examples.isIso_structureUnit_schemeSpaceMap π' hZ (isQuasiCompact_of_isProper hp)
      (isQuasiSeparated_of_isProper hp) h0 h

/-- **Lemma B.6** (`lem:cd2-toric-step`), the charts: every point of $X_Δ ×_{\mathrm{Spec}\,R} X$ is
in the image of an étale morphism from an affine scheme `Z` over which the morphism
$X_{Δ_u} ×_{\mathrm{Spec}\,R} X → X_Δ ×_{\mathrm{Spec}\,R} X$ is a morphism of schemes `W ⟶ Z` such
that the derived direct image of the structure sheaf of `W` is the structure sheaf of `Z`. -/
private theorem exists_chart (u : M) (hX : IsQuasiCompactSpace B S hS X.1)
    (x : Pts (toricProduct b Δ X)) :
    ∃ (V W : AlgebraicSpaces B S hS) (φ : V ⟶ toricProduct b Δ X)
      (ψ : W ⟶ toricProduct b (cutFan Δ u) X) (π : W ⟶ V), IsEtale B S hS φ.hom ∧
        x ∈ Set.range (ptsMap φ) ∧
        IsPullback ψ π (toricProductMap b (isRefinement_cutFan Δ u) X) φ ∧
        IsStructureUnitIso π := by
  obtain ⟨U, g, hU, hg, hgs⟩ := exists_isAffine_isEtale_isSurjective hX
  let t : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of R) := U.hom.hom ≫ b
  have hP : B.Contains (pullback (toricScheme.toSpec R Δ) t) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (pullback.snd _ t) U.left.property
  let P : BigFppfOver B S hS := Over.mk (⟨pullback.snd _ t⟩ ≫ U.hom : B.obj hP ⟶ B.obj hS)
  let c : P ⟶ U := Over.homMk ⟨pullback.snd _ t⟩ rfl
  have sq : IsPullback (pullback.fst (toricScheme.toSpec R Δ) t)
    ((BigFppfOver.toScheme B S hS).map c) (toricScheme.toSpec R Δ) (U.hom.hom ≫ b) :=
      .of_hasPullback _ _
  have sqP := isPullback_lift_toricProduct b g c sq
  obtain ⟨p, rfl⟩ := isSurjective_of_isPullback B S hS sqP hgs x
  obtain ⟨Z', W', j, π, k, hZ, hj, hjc, hz, sqW, h0, h⟩ :=
    toricScheme.exists_affine_chart R u t (schemePointsHomeomorph B S hS P p)
  exact exists_chart_of_isPullback b u sq (isEtale_of_isPullback B S hS _ _ _ _ sqP hg) p
    hZ hj hjc hz sqW h0 h

/-! ### The morphism of a cut fan -/

/-- **Lemma B.6** (`lem:cd2-toric-step`), properness: let `u` be an element of `M`.  The morphism
$g × \mathrm{id}_X : X_{Δ_u} ×_{\mathrm{Spec}\,R} X → X_Δ ×_{\mathrm{Spec}\,R} X$, for the morphism
`g` of the refinement $Δ_u$ of `Δ`, is proper.

Source statement: "Let $\Delta$ be a fan, $u \in M$, and $B$ be a Noetherian algebraic space.
Denote by $g\colon X_{\Delta_u} \to X_\Delta$ the morphism [...] for the refinement $\Delta_u$
[...]. Then [$g \times \operatorname{id}_B$] is a proper morphism of Noetherian algebraic spaces
[...]."

It is not needed that `X` is Noetherian; that source and target are is
`isNoetherianSpace_toricProduct`. -/
@[paper Lan26m "lem:cd2-toric-step" "(proper)"]
theorem isProperHom_toricProductMap_cutFan (u : M) :
    IsProperHom (toricProductMap b (isRefinement_cutFan Δ u) X) :=
  have := toricScheme.isProper_map_cutFan (Δ := Δ) R u
  isProperHom_toricProductMap_of_isProper b _

/-- **Lemma B.6** (`lem:cd2-toric-step`), the direct image of the structure sheaf: the
derived direct image of the structure sheaf under $g × \mathrm{id}_X$ is the structure sheaf.

Source statement: "[$g \times \operatorname{id}_B$] is a proper morphism of Noetherian algebraic
spaces which satisfies the condition of [Definition 2.7]."

It suffices that `X` is quasi-compact. -/
@[paper Lan26m "lem:cd2-toric-step" "(structure sheaf)"]
theorem isStructureUnitIso_toricProductMap_cutFan (u : M) (hX : IsQuasiCompactSpace B S hS X.1) :
    IsStructureUnitIso (toricProductMap b (isRefinement_cutFan Δ u) X) := by
  choose V W φ ψ π hφ hx sq h using exists_chart (Δ := Δ) b u hX
  have hf := isProperHom_toricProductMap_cutFan (Δ := Δ) (X := X) b u
  exact isStructureUnitIso_of_forall_isPullback hf hφ (fun x ↦ ⟨x, hx x⟩) sq h

/-- **Lemma B.6** (`lem:cd2-toric-step`), the dimension of the fibres of
$g × \mathrm{id}_X$ is at most one.

Source statement: "Moreover, the fibers of $g \times \operatorname{id}_B$ have dimension at most
one." -/
@[paper Lan26m "lem:cd2-toric-step"]
theorem fibreDimensionLE_toricProductMap_cutFan (u : M) (hX : IsNoetherianSpace X) :
    FibreDimensionLE (toricProductMap b (isRefinement_cutFan Δ u) X)
      (isNoetherianSpace_toricProduct b hX).2.1 1 := by
  intro x
  have hf := isProperHom_toricProductMap_cutFan (Δ := Δ) (X := X) b u
  have hp := toricScheme.isProper_map_cutFan (Δ := Δ) R u
  have sq := isPullback_map_toricObjectMap hS b (isRefinement_cutFan Δ u)
  have hg : IsProperHom (toricSpaceMap hS b (isRefinement_cutFan Δ u)) :=
    (isProper_yoneda_map_iff B S hS _).2 (MorphismProperty.of_isPullback (P := @IsProper) sq hp)
  rw [← fiberDimension_point_eq hf]
  refine (congrFun (fiberDimension_eq_comp_of_isPullback (((isPullback_toricProductMap b X
    (isRefinement_cutFan Δ u)).map (ObjectProperty.ι _)).flip) (toricSpace hS b _).2
      (toricSpace hS b Δ).2 (toricProduct b Δ X).2 hg.2.1) _).trans_le ?_
  change fiberDimension B S hS (toricSpaceMap hS b _).hom (ptsMap prod.fst _) ≤ _
  obtain ⟨p, hp'⟩ := Quot.exists_rep (ptsMap (prod.fst : toricProduct b Δ X ⟶ _)
    (Openness.residueRepresentative (isNoetherianSpace_toricProduct b hX).2.1 x).point)
  rw [← hp']
  exact ((fiberDimension_yoneda_map_class B S hS _ hg.2.1 p).trans
    (congrFun (Scheme.Hom.fiberDimension_eq_of_isPullback sq) _)).trans_le
      (toricScheme.fiberDimension_map_cutFan_le R u _)

end DCAG.Toric
