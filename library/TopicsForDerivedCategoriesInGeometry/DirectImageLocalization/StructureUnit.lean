/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FormalFunctionsGeometricStalk
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import Preliminaries.ModulesOnSites.RingedToposUnitStructureMap
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureUnitAffine
import TopicsForDerivedCategoriesInGeometry.Perfectness.Points.InvertibleSupport
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.DiagonalIdeal

/-!
# Morphisms with invertible unit at the structure sheaf

A morphism `f : Y ⟶ X` of algebraic spaces satisfies `𝒪_X ≅ Rf_*𝒪_Y` if the unit
`𝒪_X ⟶ Rf_*𝒪_Y` is an isomorphism; it is enough that the two objects are isomorphic.  If `f` is
moreover proper, then it is surjective and the unit `E ⟶ Rf_*Lf^*E` is an isomorphism for all
`E ∈ D_qc(X)`.  If `X` is also Noetherian, then `Rf_*` kills the cone of the counit `Lf^*Rf_*E ⟶ E`
for all `E ∈ D^-_coh(Y)`.

## Main results

* `DCAG.DirectImageLocalization.isStructureUnitIso_iff`: the condition in terms of `f_*𝒪_Y`
  and the higher direct images.
* `DCAG.DirectImageLocalization.isStructureUnitIso_of_iso`: any isomorphism
  `𝒪_X ≅ Rf_*𝒪_Y` suffices.
* `DCAG.DirectImageLocalization.IsStructureUnitIso.isIso_unit_app`,
  `DCAG.DirectImageLocalization.IsStructureUnitIso.surjective_ptsMap`: the unit on
  `D_qc(X)`, and surjectivity.
* `DCAG.DirectImageLocalization.IsStructureUnitIso.dminusCoh_and_isZero_push_cone_counit`,
  `DCAG.DirectImageLocalization.supp_cone_counit_subset`,
  `DCAG.DirectImageLocalization.exists_comp_eq_of_push_map_eq_zero`: the cone of the counit.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 2.7,
  Remark 2.8 and Lemma 2.9.

## Tags

derived direct image, structure sheaf, unit, counit, proper morphism
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-! ### The condition in terms of the higher direct images -/

/-- Let `L ⊣ R` be an adjunction.  If two morphisms `X ⟶ R Y` have invertible transposes and one of
them is an isomorphism, then so is the other. -/
private theorem isIso_of_isIso_transpose {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) {Z : C} {W : D} {x x' : Z ⟶ R.obj W} (hx' : IsIso x')
    (ht' : IsIso (L.map x' ≫ adj.counit.app W)) (ht : IsIso (L.map x ≫ adj.counit.app W)) :
    IsIso x := by
  have e : x = adj.unit.app Z ≫ R.map (asIso (L.map x ≫ adj.counit.app W)).hom := by simp
  exact IsIso.of_eq e (adj.isIso_unit_app_comp_map_of_isIso x' hx' ht' _)

section Criterion

variable (f : Y ⟶ X)

/-- The canonical morphism `𝒪_X[0] ⟶ (f_*𝒪_Y)[0] ⟶ Rf_*(𝒪_Y[0])` is an isomorphism if and only if
the unit `𝒪_X ⟶ Rf_*𝒪_Y` is: their transposes are isomorphisms. -/
private theorem isStructureUnitIso_iff_isIso_single :
    IsStructureUnitIso f ↔ IsIso ((singleFunctor _ 0).map
      (RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS f)) ≫
        (smallEtaleToposPushforwardSingleUnit B S hS f).app (SheafOfModules.unit _)) := by
  have hx := Examples.isIso_pull_map_structureMap_comp_counit f
  rw [Category.id_comp, Category.comp_id] at hx
  have hu : IsIso ((pull f).map (structureUnit f) ≫ (pullPushAdj f).counit.app _) := by
    have e : (pull f).map (structureUnit f) ≫ (pullPushAdj f).counit.app _ =
        (pullStructureIso f).hom := by
      simp [structureUnit]
    rw [e]
    infer_instance
  exact ⟨fun h ↦ isIso_of_isIso_transpose (pullPushAdj f) h hu hx,
    fun h ↦ isIso_of_isIso_transpose (pullPushAdj f) h hx hu⟩

/-- The higher direct images of `𝒪_Y` vanish if `Rf_*𝒪_Y ≅ 𝒪_X`. -/
private theorem isZero_moduleHigherPushforward_unit_of_iso
    (e : structureObj X ≅ (push f).obj (structureObj Y)) {i : ℕ} (hi : 0 < i) :
    IsZero (moduleHigherPushforward B S hS f (SheafOfModules.unit _) i) :=
  (isZero_of_isLE ((singleFunctor (Space.Modules B S hS X.1 X.2) 0).obj (SheafOfModules.unit _)) 0 i
    (by exact_mod_cast hi)).of_iso
    ((homologyDerivedModulePushforwardSingleIso B S hS f (SheafOfModules.unit _) 0 i i
      (sub_zero _)).symm ≪≫ ((homologyFunctor _ _).mapIso (e ≪≫
        (smallEtaleDerivedModulePushforwardIso B S hS f).app _)).symm)

/-- The structure map `𝒪_X ⟶ f_*𝒪_Y` for the direct image of small étale ringed topoi is an
isomorphism if and only if `structureMap f` is. -/
private theorem isIso_structureMap_iff : IsIso (structureMap f) ↔
    IsIso (RingedToposHom.unitStructureMap (smallEtaleRingedToposHom B S hS f)) :=
  have := NatIso.hom_app_isIso (pushforwardModulesIsoModulePushforward B S hS f)
    (SheafOfModules.unit _)
  isIso_comp_right_iff _ _

/-- **Definition 2.7** (`def:unit-condition`), second form: the unit `𝒪_X ⟶ Rf_*𝒪_Y` is an
isomorphism if and only if `𝒪_X ⟶ f_*𝒪_Y` is an isomorphism and `R^i f_*𝒪_Y = 0` for `i > 0`. -/
@[paper Lan26m "def:unit-condition" "(second form)"]
theorem isStructureUnitIso_iff : IsStructureUnitIso f ↔
    IsIso (structureMap f) ∧ ∀ i : ℕ, 0 < i →
      IsZero (moduleHigherPushforward B S hS f (SheafOfModules.unit _) i) := by
  rw [isIso_structureMap_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Examples.isIso_structureUnit_of_isZero_rightDerived f h.1 h.2⟩
  have hR (i : ℕ) (hi : 0 < i) :=
    isZero_moduleHigherPushforward_unit_of_iso f (@asIso _ _ _ _ _ h) hi
  have := Examples.isIso_smallEtaleToposPushforwardSingleUnit_app_unit f hR
  have := (isIso_comp_right_iff _ _).1 ((isStructureUnitIso_iff_isIso_single f).1 h)
  exact ⟨isIso_of_fully_faithful (singleFunctor _ 0) _, hR⟩

/-- **Remark 2.8**: if there is an isomorphism `𝒪_X ≅ Rf_*𝒪_Y`, then the unit is an isomorphism.
The step on sections is `AlgebraicGeometry.RingedToposHom.isIso_unitStructureMap_of_iso`.

Source statement: Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.  If
there exists an isomorphism $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$ in $D(X)$, then it
need not be the unit of the adjunction between $\mathbf{L}f^\ast$ and $\mathbf{R}f_\ast$.
Nevertheless, the unit is then an isomorphism.

It holds for every morphism of algebraic spaces. -/
@[paper Lan26m "2.8"]
theorem isStructureUnitIso_of_iso (e : structureObj X ≅ (push f).obj (structureObj Y)) :
    IsStructureUnitIso f := by
  have hR (i : ℕ) (hi : 0 < i) := isZero_moduleHigherPushforward_unit_of_iso f e hi
  have h := Examples.isIso_smallEtaleToposPushforwardSingleUnit_app_unit f hR
  let φ := smallEtaleRingedToposHom B S hS f
  let e' : (singleFunctor _ 0).obj (SheafOfModules.unit _) ≅
      (singleFunctor _ 0).obj (φ.pushforwardModules.obj (SheafOfModules.unit _)) :=
    e ≪≫ (@asIso _ _ _ _ _ h).symm
  exact Examples.isIso_structureUnit_of_isZero_rightDerived f
    (RingedToposHom.isIso_unitStructureMap_of_iso φ ((singleFunctor _ 0).preimageIso e')) hR

end Criterion

/-! ### The unit and surjectivity -/

variable {f : Y ⟶ X}

/-- **Lemma 2.9 (5)** (`lem:basic-unit`), first claim: let `f : Y ⟶ X` be a proper morphism that
satisfies `𝒪_X ≅ Rf_*𝒪_Y`.  Then the unit `E ⟶ Rf_*Lf^*E` is an isomorphism for every
`E ∈ D_qc(X)`, by the projection formula.

Source statement: Suppose that $f$ satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$.
Then the unit $\eta_E\colon E \to \mathbf{R}f_\ast\mathbf{L}f^\ast E$ is an isomorphism for every
$E \in D_{\operatorname{qc}}(X)$. -/
@[paper Lan26m "lem:basic-unit" "(unit)"]
theorem IsStructureUnitIso.isIso_unit_app (h : IsStructureUnitIso f) (hf : IsProperHom f)
    {E : D B S hS X} (hE : Dqc X E) : IsIso ((pullPushAdj f).unit.app E) :=
  SingularityCategory.isIso_pullPushAdj_unit_app f (isQuasiCompact_of_isProper hf)
    (isQuasiSeparated_of_isProper hf) h hE

/-- **Lemma 2.9 (5)** (`lem:basic-unit`), second claim: a proper morphism `f : Y ⟶ X` that satisfies
`𝒪_X ≅ Rf_*𝒪_Y` is surjective: `Rf_*𝒪_Y` is supported in the closed image of `f`, and the support of
`𝒪_X` is `|X|`.

Source statement: Moreover, $f$ is surjective. -/
@[paper Lan26m "lem:basic-unit" "(surjectivity)"]
theorem IsStructureUnitIso.surjective_ptsMap (h : IsStructureUnitIso f) (hf : IsProperHom f) :
    Function.Surjective (ptsMap f) := by
  have hc : IsClosed (Set.range (ptsMap f)) :=
    (BaseChange.isClosedMap_ptsMap_of_isProperHom f hf).isClosed_range
  have hs := (cohomologySupportedOn_iff_supp_subset X _ _).2
    (supp_push_subset f hc (E := structureObj Y) fun y _ ↦ Set.mem_range_self y)
  have hs' := (isClosedUnderIsomorphisms_cohomologySupportedOn X _).of_iso
    (@asIso _ _ _ _ _ h).symm hs
  rw [cohomologySupportedOn_iff_supp_subset, supp_structureObj] at hs'
  exact fun x ↦ hs' (Set.mem_univ x)

/-! ### The cone of the counit -/

section Counit

/-- In a distinguished triangle of `D(Z)` whose first two objects are supported in `T`, so is the
third. -/
private theorem supp_obj₃_subset {Z : AlgebraicSpaces B S hS} {T : Set (Pts Z)}
    {E₁ E₂ E₃ : D B S hS Z} {a : E₁ ⟶ E₂} {b : E₂ ⟶ E₃} {c : E₃ ⟶ E₁⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk a b c ∈ distTriang _) (h₁ : supp Z E₁ ⊆ T) (h₂ : supp Z E₂ ⊆ T) :
    supp Z E₃ ⊆ T := by
  let P : ObjectProperty (D B S hS Z) := Space.CohomologySupportedOn.{u, u} B S hS Z.1 Z.2 T
  have : P.IsTriangulated := isTriangulated_cohomologySupportedOn Z T
  have : P.IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_cohomologySupportedOn Z T
  have h₃ := P.ext_of_isTriangulatedClosed₃ (Triangle.mk a b c) hΔ
    ((cohomologySupportedOn_iff_supp_subset Z T E₁).2 h₁)
    ((cohomologySupportedOn_iff_supp_subset Z T E₂).2 h₂)
  exact (cohomologySupportedOn_iff_supp_subset Z T E₃).1 h₃

variable {E C : D B S hS Y} {p : E ⟶ C} {d : C ⟶ ((pull f).obj ((push f).obj E))⟦(1 : ℤ)⟧}

/-- **Lemma 2.9 (6)** (`lem:basic-factor`), first claim: let `f : Y ⟶ X` be a proper morphism to a
Noetherian algebraic space that satisfies `𝒪_X ≅ Rf_*𝒪_Y`, let `E ∈ D^-_coh(Y)`, and let `C` be a
cone of the counit `Lf^*Rf_*E ⟶ E`.  Then `C ∈ D^-_coh(Y)` and `Rf_*C = 0`.

Source statement: Suppose that $f$ satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$.
Let $B \in D^-_{\operatorname{coh}}(Y)$. Consider a distinguished triangle
$\mathbf{L}f^\ast\mathbf{R}f_\ast B \xrightarrow{\epsilon_B} B \to C_B \to
\mathbf{L}f^\ast\mathbf{R}f_\ast B[1]$. Then $C_B \in D^-_{\operatorname{coh}}(Y)$ and
$\mathbf{R}f_\ast C_B = 0$. -/
@[paper Lan26m "lem:basic-factor" "(coherence and direct image)"]
theorem IsStructureUnitIso.dminusCoh_and_isZero_push_cone_counit (h : IsStructureUnitIso f)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hE : DminusCoh Y E)
    (hC : Triangle.mk ((pullPushAdj f).counit.app E) p d ∈ distTriang _) :
    DminusCoh Y C ∧ IsZero ((push f).obj C) := by
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  have hq := BaseChange.dqc_of_dminusCoh (dminusCoh_push f hX hf E hE)
  constructor
  · exact (DminusCoh Y).ext_of_isTriangulatedClosed₃ _ hC
      (dminusCoh_pull f hY hX _ (dminusCoh_push f hX hf E hE)) hE
  · have hu := h.isIso_unit_app hf hq
    have := IsIso.of_isIso_fac_left ((pullPushAdj f).right_triangle_components E)
    exact (Triangle.isZero₃_iff_isIso₁ _ ((push f).map_distinguished _ hC)).2 this

/-- **Lemma 2.9 (6)** (`lem:basic-factor`), supports: if `E` is supported in `|f|⁻¹(T)` for a closed
subset `T ⊆ |X|`, then so is every cone of the counit `Lf^*Rf_*E ⟶ E`.  It holds for every morphism
`f` of algebraic spaces and every `E ∈ D(Y)`.

Source statement: Moreover, if $B$ is supported in $|f|^{-1}(T)$, then so is $C_B$. -/
@[paper Lan26m "lem:basic-factor" "(supports)"]
theorem supp_cone_counit_subset
    (hC : Triangle.mk ((pullPushAdj f).counit.app E) p d ∈ distTriang _)
    {T : Set (Pts X)} (hT : IsClosed T) (hs : supp Y E ⊆ ptsMap f ⁻¹' T) :
    supp Y C ⊆ ptsMap f ⁻¹' T := by
  have h := supp_push_subset f hT hs
  exact supp_obj₃_subset hC (supp_pull_subset f h) hs

/-- **Lemma 2.9 (6)** (`lem:basic-factor`), last claim: a morphism `α : E ⟶ E'` in `D(Y)` with
`Rf_*α = 0` factors through every cone `E ⟶ C` of the counit `Lf^*Rf_*E ⟶ E`.  It holds for every
morphism `f` of algebraic spaces and every `E ∈ D(Y)`.

Source statement: Furthermore, every morphism $\alpha\colon B \to D$ in $D(Y)$ with
$\mathbf{R}f_\ast(\alpha) = 0$ factors through $B \to C_B$. -/
@[paper Lan26m "lem:basic-factor" "(factorization)"]
theorem exists_comp_eq_of_push_map_eq_zero
    (hC : Triangle.mk ((pullPushAdj f).counit.app E) p d ∈ distTriang _) {E' : D B S hS Y}
    (α : E ⟶ E') (hα : (push f).map α = 0) : ∃ β : C ⟶ E', p ≫ β = α := by
  have h : (pullPushAdj f).counit.app E ≫ α = 0 :=
    ((pullPushAdj f).counit_naturality α).symm.trans (by rw [hα, Functor.map_zero, zero_comp])
  obtain ⟨β, hβ⟩ := Triangle.yoneda_exact₂ _ hC α h
  exact ⟨β, hβ.symm⟩

end Counit

end DCAG.DirectImageLocalization
