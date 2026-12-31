/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.Module.EquivArrowCongr
public import SchemeTheory.Schemes.OpenImmersionSpec
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.HochschildLocalization
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SheafExtGradedModule.Defs

/-!
# The action of the sections of $\mathcal{V}$ on the sheaves Ext over an affine open subset

Let $f \colon X \to \operatorname{Spec}(k)$ be separated and locally of finite type over a
Noetherian ring, $\mathcal{V}$ the module of [Lan26l, Lemma 5.2] (`lem:global_hoch`) and $E, F \in
D^b_{\mathrm{coh}}(X)$.  Over an affine open subset $U$, the sections of $\mathcal{V}$ act on those
of $\mathcal{E}xt^q(E, F)$ with values in those of $\mathcal{E}xt^{q + 2}(E, F)$, through the
isomorphisms (5.1), (2.3) and the action of [Lan26l, Lemma 4.2] (`lem:central`).  If
$\mathcal{O}(U)$ is flat over `k`, these actions are compatible with restriction.

## Main definitions

* `DCAG.CompleteIntersection.sheafExtChartSMul`: the action.

## Main results

* `DCAG.CompleteIntersection.sectionsChartRestrict_sheafExtChartSMul`: its compatibility
  with restriction.

## References

* [Lan26l], Lemma 5.2 (`lem:global_hoch`)
-/

@[expose] public section

open CochainComplex.DerivedExtensionScalars
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TensorProduct

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat.Algebra

section Chart

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))
  [IsNoetherianRing k] [LocallyOfFiniteType f] [IsSeparated f]
  (E F : DerivedCategory X.Modules)
  (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
  (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)

/-- Let $U = \operatorname{Spec}(R)$ be open in $X$ and $E, F \in D^b_{\mathrm{coh}}(X)$.  A section
$v$ of $\mathcal{V}$ over $U$ and a section $\sigma$ of $\mathcal{E}xt^q(E, F)$ over $U$ correspond
to a class $\xi \in \operatorname{Ext}^2_{R \otimes_k R}(R, R)$ by (5.1) and to $u \colon E_U \to
F_U[q]$ by (2.3).  This is the bilinear map which sends $(v, \sigma)$ to the section of
$\mathcal{E}xt^{q + 2}(E, F)$ corresponding to $\xi \cdot u = u[2] \circ (\xi \otimes^{\mathbf{L}}_R
E_U)$ ([Lan26l, Lemma 4.2], `lem:central`). -/
def sheafExtChartSMul (q : ℤ) : (sectionsChart j).obj (hochschildSheaf f) →ₗ[R]
    (sectionsChart j).obj (sheafExtModule E F q) →ₗ[R]
      (sectionsChart j).obj (sheafExtModule E F (q + 2)) :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian f
  ((sectionsHochschildSheafEquiv f j hj).arrowCongr
    ((globalSectionsDerivedSheafExtLinearEquiv E F hE hF (.of R) j q).arrowCongr
      (globalSectionsDerivedSheafExtLinearEquiv E F hE hF (.of R) j (q + 2)))).symm
    (diagonalExtSMul (k := k) (R := R) ((derivedSectionsChart j).obj E)
      ((derivedSectionsChart j).obj F) q)

/-- The morphism $E_U \to F_U[q + 2]$ of the section `sheafExtChartSMul` is $\xi \cdot u$. -/
theorem equiv_sheafExtChartSMul (q : ℤ) (v σ) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian f
    globalSectionsDerivedSheafExtLinearEquiv E F hE hF (.of R) j (q + 2)
        (sheafExtChartSMul f j hj E F hE hF q v σ) =
      diagonalExtSMul (k := k) (R := R) ((derivedSectionsChart j).obj E)
        ((derivedSectionsChart j).obj F) q (sectionsHochschildSheafEquiv f j hj v)
        (globalSectionsDerivedSheafExtLinearEquiv E F hE hF (.of R) j q σ) := by
  rw [sheafExtChartSMul, LinearEquiv.apply_arrowCongr_arrowCongr_symm]

/-- The actions of two sections of $\mathcal{V}$ commute. -/
theorem sheafExtChartSMul_comm (q : ℤ) (v w σ) :
    sheafExtChartSMul f j hj E F hE hF (q + 2) v (sheafExtChartSMul f j hj E F hE hF q w σ) =
      sheafExtChartSMul f j hj E F hE hF (q + 2) w (sheafExtChartSMul f j hj E F hE hF q v σ) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  apply (globalSectionsDerivedSheafExtLinearEquiv E F hE hF (.of R) j (q + 2 + 2)).injective
  rw [equiv_sheafExtChartSMul, equiv_sheafExtChartSMul, equiv_sheafExtChartSMul,
    equiv_sheafExtChartSMul]
  exact diagonalExtSMul_comm _ _ q _ _ _

end Chart

section Restrict

/-- The diagram chase in the proof of `sectionsChartRestrict_sheafExtChartSMul`. -/
private lemma restrict_action_diagram {C D : Type*} [Category C] [Category D] [HasShift C ℤ]
    [HasShift D ℤ] (L : C ⥤ D) [L.CommShift ℤ] (n : ℤ) {E₁ F₁ : C} {E' F' : D}
    {bE : L.obj E₁ ⟶ E'} {bF : L.obj F₁ ⟶ F'} {x : E₁ ⟶ E₁⟦(2 : ℤ)⟧} {u : E₁ ⟶ F₁⟦n⟧}
    {y : L.obj E₁ ⟶ (L.obj E₁)⟦(2 : ℤ)⟧} {y' : E' ⟶ E'⟦(2 : ℤ)⟧} {u' : E' ⟶ F'⟦n⟧}
    (hx : L.map x ≫ (L.commShiftIso (2 : ℤ)).hom.app E₁ = y)
    (hy : bE ≫ y' = y ≫ bE⟦(2 : ℤ)⟧')
    (hu : bE ≫ u' = L.map u ≫ (L.commShiftIso n).hom.app F₁ ≫ bF⟦n⟧') :
    bE ≫ y' ≫ u'⟦(2 : ℤ)⟧' ≫ (shiftFunctorAdd' D n 2 (n + 2) rfl).inv.app F' =
      L.map (x ≫ u⟦(2 : ℤ)⟧' ≫ (shiftFunctorAdd' C n 2 (n + 2) rfl).inv.app F₁) ≫
        (L.commShiftIso (n + 2)).hom.app F₁ ≫ bF⟦n + 2⟧' := by
  have h₁ := (L.commShiftIso (2 : ℤ)).hom.naturality u
  have h₂ := (shiftFunctorAdd' D n 2 (n + 2) rfl).inv.naturality bF
  have h₄ : L.map ((shiftFunctorAdd' C n 2 (n + 2) rfl).inv.app F₁) ≫
      (L.commShiftIso (n + 2)).hom.app F₁ = (L.commShiftIso (2 : ℤ)).hom.app (F₁⟦n⟧) ≫
        ((L.commShiftIso n).hom.app F₁)⟦(2 : ℤ)⟧' ≫
          (shiftFunctorAdd' D n 2 (n + 2) rfl).inv.app (L.obj F₁) := by
    rw [L.commShiftIso_add' (rfl : n + 2 = n + 2), Functor.CommShift.isoAdd'_hom_app,
      ← L.map_comp_assoc, Iso.inv_hom_id_app, L.map_id, Category.id_comp]
  simp only [Functor.comp_map] at h₁ h₂
  have h₅ := congrArg (fun z ↦ z⟦(2 : ℤ)⟧') hu
  simp only [Functor.map_comp] at h₅
  rw [reassoc_of% hy, reassoc_of% h₅, ← hx, h₂]
  simp only [L.map_comp, Category.assoc]
  rw [reassoc_of% h₄, reassoc_of% h₁]

variable {k R R' : Type u} [CommRing k] [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R']
  [Algebra R R'] [IsScalarTower k R R'] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))) (j' : Spec (.of R') ⟶ X)
  [IsOpenImmersion j'] (hj' : j' ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R')))
  (ha : Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ j = j')
  [IsNoetherianRing k] [LocallyOfFiniteType f] [IsSeparated f]
  [Module.Flat k R] (E F : DerivedCategory X.Modules)
  (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
  (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)

/-- Let $R$ be flat over $k$.  The action of the sections of $\mathcal{V}$ on those of the sheaves
$\mathcal{E}xt^q(E, F)$ is compatible with the restriction from $U = \operatorname{Spec}(R)$ to a
smaller affine open subset $U' = \operatorname{Spec}(R')$, for example $R' = R_s$: the localization
of $\xi \otimes^{\mathbf{L}}_R E_U$ is the action of the localized class
(`extendScalars_map_diagonalOperator_localizedMorphism`), and the restriction of sections of
$\mathcal{E}xt^q(E, F)$ is base change (`globalSectionsDerivedSheafExtLinearEquiv_restrict`). -/
theorem sectionsChartRestrict_sheafExtChartSMul (q : ℤ) (v σ) :
    sectionsChartRestrict j j' (CommRingCat.ofHom (algebraMap R R')) ha (sheafExtModule E F (q + 2))
        (sheafExtChartSMul f j hj E F hE hF q v σ) =
      sheafExtChartSMul f j' hj' E F hE hF q
        (sectionsChartRestrict j j' (CommRingCat.ofHom (algebraMap R R')) ha (hochschildSheaf f) v)
        (sectionsChartRestrict j j' (CommRingCat.ofHom (algebraMap R R')) ha
          (sheafExtModule E F q) σ) := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  apply (globalSectionsDerivedSheafExtLinearEquiv E F hE hF (.of R') j' (q + 2)).injective
  rw [equiv_sheafExtChartSMul]
  have := isIso_derivedSectionsChartBaseChange_app j j' (CommRingCat.ofHom (algebraMap R R')) ha E
    (isQuasicoherent_homology_of_derivedCategoryB_isCoherent hE.2)
  rw [← cancel_epi ((derivedSectionsChartBaseChange j j' (CommRingCat.ofHom (algebraMap R R'))
    ha).app E), globalSectionsDerivedSheafExtLinearEquiv_restrict, equiv_sheafExtChartSMul,
    diagonalExtSMul_apply, diagonalExtSMul_apply]
  have := flat_of_specMap_comp_eq j j' ha
  have := epi_of_specMap_comp_eq j j' ha
  rw [diagonalExtOperator_eq, diagonalExtOperator_eq]
  exact (restrict_action_diagram (derivedExtend R R') q
    ((extendScalars_map_diagonalOperator_localizedMorphism k R' _ _).trans
      (congrArg (diagonalOperator · _) (eq_localizedMorphism k R' _ _
        (sectionsHochschildSheafEquiv_restrict f j hj j' hj' ha v)).symm))
    (diagonalOperator_naturality _ _)
    (globalSectionsDerivedSheafExtLinearEquiv_restrict j j' _ ha E F hE hF q σ)).symm

end Restrict

end DCAG.CompleteIntersection
