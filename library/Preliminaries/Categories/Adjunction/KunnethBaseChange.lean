/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/KunnethBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; the module
`KunnethBaseChangeComp` and the theorem of the module `KunnethIsomorphism` taken in; proofs divided.
-/
module

public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import AlgebraicSpaceTheory.AlgebraicSpaces.Sites.Continuous.PullbackOfRepresentable
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.CohomologyOnSites.DerivedTensor.ProjectionFormula

/-!
# Base change maps and the Künneth map

Let `Lf ⊣ Rf`, `Lg ⊣ Rg`, `Lf' ⊣ Rf'` and `Lg' ⊣ Rg'` be the adjunctions of a commutative square,
with bifunctors on the four corners that are compared along the four left adjoints. For `φ : Lg' E ⟶
K'` the map `Rf E ⊗ Rg N ⟶ Rf Rg'(K' ⊗ Lf' N) ≅ Rg Rf'(K' ⊗ Lf' N)` factors through `Rf (E ⊗ Lf Rg
N)` by the projection formula of `f`, and through `Rg (Lg Rf E ⊗ N)` by that of `g`. If the
projection formulas hold, then the map `E ⊗ Lf Rg N ⟶ Rg'(K' ⊗ Lf' N)` becomes an isomorphism under
`Rf` if and only if the base change map `Lg Rf E ⟶ Rf' Lg' E ⟶ Rf' K'` tensored with `N` becomes one
under `Rg`.

## Main results

* `DCAG.CategoryTheory.KunnethBaseChange.isIso_map_tensorBaseChangeCompMap_iff`: the equivalence
* `DCAG.CategoryTheory.KunnethBaseChange.isIso_map_tensor_baseChange_of_isIso`: `Rg` of the
  base change map `Lg Rf E ⟶ Rf' Lg' E` tensored with `N` is an isomorphism, if moreover the
  projection formula of `g'` and the base change map at `N` are isomorphisms

## References

* [Stacks Project, Tag 08IR](https://stacks.math.columbia.edu/tag/08IR)
* [Stacks Project, Tag 0FLQ](https://stacks.math.columbia.edu/tag/0FLQ)
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Prod

namespace DCAG.CategoryTheory.KunnethBaseChange

/-- Transposes, under two adjunctions with isomorphic left adjoints, of maps differing by that
isomorphism are invertible together. -/
theorem isIso_homEquiv_iff_of_iso {C D : Type*} [Category C] [Category D] {L₁ L₂ : C ⥤ D}
    {R₁ R₂ : D ⥤ C} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (θ : L₁ ≅ L₂) {X : C} {Z : D}
    (u : L₂.obj X ⟶ Z) :
    IsIso (a₁.homEquiv X Z (θ.hom.app X ≫ u)) ↔ IsIso (a₂.homEquiv X Z u) := by
  have h : a₁.homEquiv X Z (θ.hom.app X ≫ u) =
      a₂.homEquiv X Z u ≫ (conjugateEquiv a₂ a₁ θ.hom).app Z := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
      (conjugateEquiv a₂ a₁ θ.hom).naturality, reassoc_of% (unit_conjugateEquiv a₂ a₁ θ.hom X),
      R₁.map_comp]
  rw [h]
  exact isIso_comp_right_iff _ _

/-- Under two composable adjunctions the transpose of `L₂(α₁) ≫ α₂ ≫ (L₂(ε₁) ⊗ v)` is the composite
of the projection formula map of the first one, the transpose of `v` in the second factor, and the
projection formula map of the second one. This is the step of the first proof of
[Stacks, Tag 0FLQ] that the Künneth map is composed of projection formulas and a base change map. -/
theorem homEquiv_comp_bitensor_eq {C D E : Type*} [Category C] [Category D] [Category E]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (TA : C × C ⥤ C) (TD : D × D ⥤ D) (TE : E × E ⥤ E)
    (α₁ : TA ⋙ L₁ ⟶ L₁.prod L₁ ⋙ TD) (α₂ : TD ⋙ L₂ ⟶ L₂.prod L₂ ⋙ TE)
    (K : D) (N : C) (G : E) (v : L₂.obj (L₁.obj N) ⟶ G) :
    adj₁.homEquiv (TA.obj (R₁.obj K, N)) (R₂.obj (TE.obj (L₂.obj K, G)))
        (adj₂.homEquiv (L₁.obj (TA.obj (R₁.obj K, N))) (TE.obj (L₂.obj K, G))
        (L₂.map (α₁.app (R₁.obj K, N)) ≫
          α₂.app (L₁.obj (R₁.obj K), L₁.obj N) ≫
            TE.map (L₂.map (adj₁.counit.app K) ×ₘ v))) =
      adjunctionTensorMap adj₁ TA TD α₁ K N ≫
        R₁.map (TD.map (𝟙 K ×ₘ adj₂.homEquiv _ _ v)) ≫
          R₁.map (adjunctionTensorMapSnd adj₂ TD TE α₂ K G) := by
  have hv : L₂.map (adj₂.homEquiv _ _ v) ≫ adj₂.counit.app G = v :=
    (adj₂.homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)
  have key : adj₂.homEquiv (TD.obj (L₁.obj (R₁.obj K), L₁.obj N)) (TE.obj (L₂.obj K, G))
        (α₂.app (L₁.obj (R₁.obj K), L₁.obj N) ≫ TE.map (L₂.map (adj₁.counit.app K) ×ₘ v)) =
      TD.map (adj₁.counit.app K ×ₘ adj₂.homEquiv (L₁.obj N) G v) ≫
          adjunctionTensorMapSnd adj₂ TD TE α₂ K G := by
    refine (congrArg _ ?_).trans (adj₂.homEquiv_naturality_left _ _)
    refine .trans ?_ ((congrArg (· ≫ TE.map (𝟙 (L₂.obj K) ×ₘ adj₂.counit.app G))
      (bifunctor_comparison_naturality TD TE α₂ (adj₁.counit.app K)
        (adj₂.homEquiv (L₁.obj N) G v)).symm).trans (Category.assoc _ _ _))
    rw [Category.assoc, ← TE.map_comp]
    congr 2
    exact CategoryTheory.Prod.hom_ext (by simp) hv.symm
  rw [Adjunction.homEquiv_naturality_left, adjunctionTensorMap, ← R₁.map_comp,
    ← Adjunction.homEquiv_naturality_right, Category.assoc, ← TD.map_comp_assoc]
  exact congrArg _ (congrArg _ (key.trans (by simp)))

/-- The bifunctor with its two arguments interchanged. Reducible, so that the lemmas on composites
apply. -/
abbrev flipBifunctor {C : Type*} [Category C] (T : C × C ⥤ C) : C × C ⥤ C :=
  CategoryTheory.Prod.swap C C ⋙ T

/-- A comparison of bifunctors along a functor, read for the bifunctors with interchanged
arguments. -/
def flipComparison {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {A : C × C ⥤ C}
    {B : D × D ⥤ D} (α : A ⋙ L ⟶ L.prod L ⋙ B) :
    flipBifunctor A ⋙ L ⟶ L.prod L ⋙ flipBifunctor B where
  app p := α.app (p.2, p.1)
  naturality _ _ φ := α.naturality ((CategoryTheory.Prod.swap C C).map φ)

section Square

variable {CY CX CY' CX' : Type*} [Category CY] [Category CX] [Category CY'] [Category CX']
  {Lf : CY ⥤ CX} {Rf : CX ⥤ CY} {Lg : CY ⥤ CY'} {Rg : CY' ⥤ CY}
  {Lf' : CY' ⥤ CX'} {Rf' : CX' ⥤ CY'} {Lg' : CX ⥤ CX'} {Rg' : CX' ⥤ CX} {Lc : CY ⥤ CX'}
  (af : Lf ⊣ Rf) (ag : Lg ⊣ Rg) (af' : Lf' ⊣ Rf') (ag' : Lg' ⊣ Rg')
  (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
  (TY : CY × CY ⥤ CY) (TY' : CY' × CY' ⥤ CY') (TX : CX × CX ⥤ CX) (TX' : CX' × CX' ⥤ CX')
  (αf : TY ⋙ Lf ⟶ Lf.prod Lf ⋙ TX) (αf' : TY' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ TX')
  (αg : TY ⋙ Lg ⟶ Lg.prod Lg ⋙ TY') (αg' : TX ⋙ Lg' ⟶ Lg'.prod Lg' ⋙ TX')

/-- The map `E ⊗ Lf Rg N ⟶ E ⊗ Rg' Lf' N ⟶ Rg'(Lg' E ⊗ Lf' N) ⟶ Rg'(K' ⊗ Lf' N)` given by the base
change map at `N`, the projection formula map of `g'` and `φ`. -/
def tensorBaseChangeCompMap (E : CX) (N : CY') {K' : CX'} (φ : Lg'.obj E ⟶ K') :
    TX.obj (E, Lf.obj (Rg.obj N)) ⟶ Rg'.obj (TX'.obj (K', Lf'.obj N)) :=
  TX.map (𝟙 E ×ₘ DCAG.CategoryTheory.BaseChange.map ag ag' ef eg N) ≫
    adjunctionTensorMapSnd ag' TX TX' αg' E (Lf'.obj N) ≫
      Rg'.map (TX'.map (φ ×ₘ 𝟙 (Lf'.obj N)))

/-- Under the compatibility of the four comparisons, the transposes of the two factorizations of the
Künneth map agree up to the identification of the two composites around the square. -/
private theorem map_comparison_comp_eq (E : CX) (N : CY')
    (hsq : DCAG.AffineProjectionFormula.TensorComparisonCompatible eg ef TY TY' TX TX'
      αf αf' αg αg' (Rf.obj E) (Rg.obj N)) :
    Lf'.map (αg.app (Rf.obj E, Rg.obj N)) ≫ αf'.app (Lg.obj (Rf.obj E), Lg.obj (Rg.obj N)) ≫
        TX'.map ((eg.hom.app (Rf.obj E) ≫ ef.inv.app (Rf.obj E) ≫ Lg'.map (af.counit.app E)) ×ₘ
          Lf'.map (ag.counit.app N)) =
      (DCAG.AffineProjectionFormula.squareCompositeIso eg ef).hom.app _ ≫
        Lg'.map (αf.app (Rf.obj E, Rg.obj N)) ≫ αg'.app (Lf.obj (Rf.obj E), Lf.obj (Rg.obj N)) ≫
          TX'.map (Lg'.map (af.counit.app E) ×ₘ
            (ef.hom.app (Rg.obj N) ≫ eg.inv.app (Rg.obj N) ≫ Lf'.map (ag.counit.app N))) := by
  unfold DCAG.AffineProjectionFormula.TensorComparisonCompatible at hsq
  rw [← reassoc_of% hsq, ← TX'.map_comp, prod_comp]
  simp only [DCAG.AffineProjectionFormula.squareCompositeIso_hom_app, Category.assoc,
    Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]

/-- Naturality of the projection formula of `f'` along `φ`, after the base change map at `E`. -/
private theorem map_baseChange_comp_tensorMapRight (E : CX) (N : CY') {K' : CX'}
    (φ : Lg'.obj E ⟶ K') :
    (flipBifunctor TY').map (𝟙 N ×ₘ DCAG.CategoryTheory.BaseChange.map af af' eg ef E) ≫
      adjunctionTensorMapSnd af' (flipBifunctor TY')
        (flipBifunctor TX') (flipComparison αf') N (Lg'.obj E) ≫
        Rf'.map (TX'.map (φ ×ₘ 𝟙 (Lf'.obj N))) =
      TY'.map ((DCAG.CategoryTheory.BaseChange.map af af' eg ef E ≫ Rf'.map φ) ×ₘ 𝟙 N) ≫
        adjunctionTensorMap af' TY' TX' αf' K' N := by
  have hn := CategoryTheory.adjunctionTensorMap_natural af' TY' TX' αf' φ (𝟙 N)
  rw [CategoryTheory.Functor.map_id] at hn
  refine (congrArg (_ ≫ ·) hn.symm).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((TY'.map_comp _ _).symm.trans (congrArg TY'.map ?_))))
  exact (prod_comp _ _).trans (congrArg (_ ×ₘ ·) (Category.comp_id (𝟙 N)))

/-- Suppose that the projection formula maps of `f` at `(E, Rg N)`, of `g` at `(Rf E, N)` and of
`f'` at `(K', N)` are isomorphisms and that the four comparisons are compatible at `(Rf E, Rg N)`.
Then `Rf` of the map `E ⊗ Lf Rg N ⟶ Rg'(K' ⊗ Lf' N)` is an isomorphism if and only if `Rg` of the
map `Lg Rf E ⟶ Rf' K'` tensored with `N` is. -/
theorem isIso_map_tensorBaseChangeCompMap_iff (E : CX) (N : CY') {K' : CX'}
    (φ : Lg'.obj E ⟶ K')
    (hsq : DCAG.AffineProjectionFormula.TensorComparisonCompatible eg ef TY TY' TX TX'
      αf αf' αg αg' (Rf.obj E) (Rg.obj N))
    (h₁ : IsIso (adjunctionTensorMap af TY TX αf E (Rg.obj N)))
    (h₄ : IsIso (adjunctionTensorMapSnd ag TY TY' αg
      (Rf.obj E) N))
    (h₅ : IsIso (adjunctionTensorMap af' TY' TX' αf' K' N)) :
    IsIso (Rf.map (tensorBaseChangeCompMap ag ag' eg ef TX TX' αg' E N φ)) ↔
      IsIso (Rg.map (TY'.map ((DCAG.CategoryTheory.BaseChange.map af af' eg ef E ≫
        Rf'.map φ) ×ₘ 𝟙 N))) := by
  let v₁ : Lg'.obj (Lf.obj (Rg.obj N)) ⟶ Lf'.obj N :=
    ef.hom.app (Rg.obj N) ≫ eg.inv.app (Rg.obj N) ≫ Lf'.map (ag.counit.app N)
  let v₂ : Lf'.obj (Lg.obj (Rf.obj E)) ⟶ Lg'.obj E :=
    eg.hom.app (Rf.obj E) ≫ ef.inv.app (Rf.obj E) ≫ Lg'.map (af.counit.app E)
  have c₁ := homEquiv_comp_bitensor_eq af ag' TY TX TX' αf αg'
    E (Rg.obj N) (Lf'.obj N) v₁
  have c₂ := homEquiv_comp_bitensor_eq ag af'
    (flipBifunctor TY) (flipBifunctor TY') (flipBifunctor TX') (flipComparison αg)
    (flipComparison αf') N (Rf.obj E) (Lg'.obj E) v₂
  rw [← DCAG.CategoryTheory.BaseChange.map_eq] at c₁ c₂
  let m := TX'.map (φ ×ₘ 𝟙 (Lf'.obj N))
  let u₁ : (Lf ⋙ Lg').obj (TY.obj (Rf.obj E, Rg.obj N)) ⟶ TX'.obj (Lg'.obj E, Lf'.obj N) :=
    Lg'.map (αf.app (Rf.obj E, Rg.obj N)) ≫ αg'.app (Lf.obj (Rf.obj E), Lf.obj (Rg.obj N)) ≫
      TX'.map (Lg'.map (af.counit.app E) ×ₘ v₁)
  have k₁ : IsIso ((af.comp ag').homEquiv _ _ (u₁ ≫ m)) ↔
      IsIso (Rf.map (tensorBaseChangeCompMap ag ag' eg ef TX TX' αg' E N φ)) := by
    rw [Adjunction.homEquiv_naturality_right, Adjunction.comp_homEquiv, Equiv.trans_apply, c₁]
    simp only [tensorBaseChangeCompMap, Functor.comp_map, Functor.map_comp, Category.assoc, m]
    exact isIso_comp_left_iff _ _
  have k := (isIso_homEquiv_iff_of_iso (ag.comp af') (af.comp ag')
    (DCAG.AffineProjectionFormula.squareCompositeIso eg ef) (u₁ ≫ m)).trans k₁
  rw [← Category.assoc, ← map_comparison_comp_eq af ag eg ef TY TY' TX TX' αf αf' αg αg' E N hsq,
    Adjunction.homEquiv_naturality_right, Adjunction.comp_homEquiv, Equiv.trans_apply] at k
  refine k.symm.trans ((Iff.of_eq (congrArg (fun x ↦ IsIso (x ≫ (Rf' ⋙ Rg).map m)) c₂)).trans ?_)
  have j₁ : IsIso (adjunctionTensorMap ag (flipBifunctor TY) (flipBifunctor TY')
      (flipComparison αg) N (Rf.obj E)) := h₄
  have e₃ := congrArg Rg.map (map_baseChange_comp_tensorMapRight af af' eg ef TY' TX' αf' E N φ)
  rw [Rg.map_comp, Rg.map_comp, Rg.map_comp] at e₃
  rw [Category.assoc, Category.assoc, isIso_comp_left_iff]
  exact (Iff.of_eq (congrArg (fun x ↦ IsIso x) e₃)).trans (isIso_comp_right_iff _ _)

/-- Under the hypotheses of `isIso_map_tensorBaseChangeCompMap_iff`, if `Rf` of the map
`E ⊗ Lf Rg N ⟶ Rg'(K' ⊗ Lf' N)` is an isomorphism, then so is `Rg` of the map `Lg Rf E ⟶ Rf' K'`
tensored with `N`. -/
theorem isIso_map_tensor_baseChange_comp_of_isIso (E : CX) (N : CY') {K' : CX'}
    (φ : Lg'.obj E ⟶ K')
    (hsq : DCAG.AffineProjectionFormula.TensorComparisonCompatible eg ef TY TY' TX TX'
      αf αf' αg αg' (Rf.obj E) (Rg.obj N))
    (h₁ : IsIso (adjunctionTensorMap af TY TX αf E (Rg.obj N)))
    (hψ : IsIso (Rf.map (tensorBaseChangeCompMap ag ag' eg ef TX TX' αg' E N φ)))
    (h₄ : IsIso (adjunctionTensorMapSnd ag TY TY' αg
      (Rf.obj E) N))
    (h₅ : IsIso (adjunctionTensorMap af' TY' TX' αf' K' N)) :
    IsIso (Rg.map (TY'.map ((DCAG.CategoryTheory.BaseChange.map af af' eg ef E ≫
      Rf'.map φ) ×ₘ 𝟙 N))) :=
  (isIso_map_tensorBaseChangeCompMap_iff af ag af' ag' eg ef TY TY' TX TX' αf αf' αg αg' E N φ
    hsq h₁ h₄ h₅).mp hψ

/-- Suppose that the projection formula maps of `f` at `(E, Rg N)`, of `g'` at `(E, Lf' N)`, of `g`
at `(Rf E, N)` and of `f'` at `(Lg' E, N)` and the base change map `Lf Rg N ⟶ Rg' Lf' N` are
isomorphisms, and that the four comparisons are compatible at `(Rf E, Rg N)`. Then `Rg` of the base
change map `Lg Rf E ⟶ Rf' Lg' E` tensored with `N` is an isomorphism. -/
theorem isIso_map_tensor_baseChange_of_isIso (E : CX) (N : CY')
    (hsq : DCAG.AffineProjectionFormula.TensorComparisonCompatible eg ef TY TY' TX TX'
      αf αf' αg αg' (Rf.obj E) (Rg.obj N))
    (h₁ : IsIso (adjunctionTensorMap af TY TX αf E (Rg.obj N)))
    (h₂ : IsIso (DCAG.CategoryTheory.BaseChange.map ag ag' ef eg N))
    (h₃ : IsIso (adjunctionTensorMapSnd ag' TX TX' αg' E
      (Lf'.obj N)))
    (h₄ : IsIso (adjunctionTensorMapSnd ag TY TY' αg
      (Rf.obj E) N))
    (h₅ : IsIso (adjunctionTensorMap af' TY' TX' αf' (Lg'.obj E) N)) :
    IsIso (Rg.map (TY'.map (DCAG.CategoryTheory.BaseChange.map af af' eg ef E ×ₘ 𝟙 N))) := by
  have : IsIso (𝟙 E ×ₘ DCAG.CategoryTheory.BaseChange.map ag ag' ef eg N) :=
    (isIso_prod_iff _ _).mpr ⟨inferInstance, h₂⟩
  have h : IsIso (tensorBaseChangeCompMap ag ag' eg ef TX TX' αg' E N (𝟙 (Lg'.obj E))) := by
    rw [tensorBaseChangeCompMap]
    have : IsIso (𝟙 (Lg'.obj E) ×ₘ 𝟙 (Lf'.obj N)) :=
      (isIso_prod_iff _ _).mpr ⟨inferInstance, inferInstance⟩
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' h₃ inferInstance)
  have := (isIso_map_tensorBaseChangeCompMap_iff af ag af' ag' eg ef TY TY' TX TX' αf αf' αg αg'
    E N (𝟙 _) hsq h₁ h₄ h₅).1 inferInstance
  rwa [CategoryTheory.Functor.map_id, Category.comp_id] at this

end Square

/-- A morphism `c` is invertible as soon as `c` tensored with an object `N` whose tensoring
functor is isomorphic to the identity is. -/
theorem isIso_of_isIso_uncurry_map_prod_id {C : Type*} [Category C] (T : C ⥤ C ⥤ C) (N : C)
    (e : T.flip.obj N ≅ 𝟭 C) {a b : C} (c : a ⟶ b)
    (h : IsIso ((Functor.uncurry.obj T).map (c ×ₘ 𝟙 N))) : IsIso c := by
  have h' : IsIso ((T.flip.obj N).map c) := by
    have hc : (Functor.uncurry.obj T).map (c ×ₘ 𝟙 N) = (T.flip.obj N).map c := by
      simp
    rwa [hc] at h
  exact (NatIso.isIso_map_iff e c).1 h'

end DCAG.CategoryTheory.KunnethBaseChange

end
