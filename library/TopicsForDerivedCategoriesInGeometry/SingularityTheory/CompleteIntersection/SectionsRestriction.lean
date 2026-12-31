/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde.BaseChangeSections
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.AssociatedShiftFunctionRestrict
public import Preliminaries.DerivedCategories.Functors.TwoStepTriangleExactFunctor
public import Preliminaries.DerivedCategories.Shift.AdjunctionHomEquiv
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedExtensionScalarsAdjunction
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SectionsRestriction.Defs
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SheafExtBaseChange

/-!
# Restriction of derived sections to a smaller affine open subset

For affine open subsets $U' = \operatorname{Spec}(R') \subseteq U = \operatorname{Spec}(R)$ of a
scheme $X$ and $E \in D(X)$, write $E_U = R\Gamma(U, E|_U)$ in $D(R)$.  This file studies the
restriction $E_U \to E_{U'}$ (`derivedSectionsChartRestrict`).  On a complex of modules it is the
restriction of sections, and it commutes with the morphisms $E_U \to F_U[q]$ given by sections of
$\mathcal{E}xt^q(E, F)$ ([Lan26l, §2.6]).

## Main definitions

* `DCAG.CompleteIntersection.derivedSectionsChartSingleHom`: the morphism from
  $\Gamma(U, N)$ in degree zero to $N_U$, for a module $N$.

## Main results

* `DCAG.CompleteIntersection.derivedSectionsChartRestrict_comp_map_sheafExt`: the
  restriction and sections of $\mathcal{E}xt^q(E, F)$.
* `DCAG.CompleteIntersection.derivedSectionsChartComparison_comp_restrict`: the restriction
  on complexes of sections.
* `DCAG.CompleteIntersection.derivedSectionsChartSingleHom_comp_restrict`: the restriction
  for a module in degree zero.

## References

* [Lan26l], §2.6
* [Stacks, Tags 01XB, 06Z0]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars AlgebraicGeometry
open DCAG.Duality (restrictComplex)
open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

variable {X : Scheme.{u}} {R R' : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
  (j' : Spec R' ⟶ X) [IsOpenImmersion j'] (a : R ⟶ R') (ha : Spec.map a ≫ j = j')

/-- The restriction is the transpose of the base change morphism. -/
theorem derivedSectionsChartRestrict_eq (E : DerivedCategory X.Modules) :
    derivedSectionsChartRestrict j j' a ha E =
      (totalDerivedExtensionScalarsAdjunction a.hom).homEquiv _ _
      ((derivedSectionsChartBaseChange j j' a ha).app E) :=
  rfl

/-- For a complex $K$ of modules on $X$ and $U = \operatorname{Spec}(R)$ open in $X$, the comparison
$\Gamma(U, K) \to R\Gamma(U, K|_U)$ of the complex of sections with $K_U$. -/
def derivedSectionsChartComparison (K : CochainComplex X.Modules ℤ) :
    DerivedCategory.Q.obj (sectionsComplex R j K) ⟶
      (derivedSectionsChart j).obj (DerivedCategory.Q.obj K) :=
  globalSectionsComplexComparison (𝟙 (Spec R)) (restrictComplex j K) ≫
    (derivedGlobalSectionsOver (𝟙 (Spec R))).map
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategoryFactors.inv.app K)

/-- For affine open subsets $U' = \operatorname{Spec}(R') \subseteq U = \operatorname{Spec}(R)$ of
$X$ and a module $N$ on $X$, the map $R' \otimes_R \Gamma(U, N) \to \Gamma(U', N)$ given by the
restriction of sections. -/
def sectionsChartBaseChange (N : X.Modules) :
    (ModuleCat.extendScalars.{u, u, u} a.hom).obj ((sectionsChart j).obj N) ⟶
      (sectionsChart j').obj N :=
  haveI := CommRingCat.isOpenImmersion_specMap_of_comp_eq j j' a ha
  (globalSectionsBaseChange a).app ((Scheme.Modules.restrictFunctor j).obj N) ≫
    (globalSectionsOver (𝟙 (Spec R'))).map ((restrictFunctorChartHom j j' a ha).app N)

/-- The map `sectionsChartBaseChange` is natural in the module. -/
theorem sectionsChartBaseChange_naturality {N N' : X.Modules} (f : N ⟶ N') :
    (ModuleCat.extendScalars.{u, u, u} a.hom).map ((sectionsChart j).map f) ≫
        sectionsChartBaseChange j j' a ha N' =
      sectionsChartBaseChange j j' a ha N ≫ (sectionsChart j').map f := by
  have := CommRingCat.isOpenImmersion_specMap_of_comp_eq j j' a ha
  have h1 := (globalSectionsBaseChange a).naturality ((Scheme.Modules.restrictFunctor j).map f)
  have h2 := congrArg (globalSectionsOver (𝟙 (Spec R'))).map
    ((restrictFunctorChartHom j j' a ha).naturality f)
  rw [Functor.map_comp, Functor.map_comp] at h2
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker h1 _).trans ?_)
  exact (Category.assoc _ _ _).trans ((whisker_eq _ h2).trans (Category.assoc _ _ _).symm)

/-- The map `sectionsChartBaseChange` for a complex of modules, term by term. -/
def sectionsChartComplexBaseChange (K : CochainComplex X.Modules ℤ) :
    ((ModuleCat.extendScalars.{u, u, u} a.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (sectionsComplex R j K) ⟶ sectionsComplex R' j' K where
  f i := sectionsChartBaseChange j j' a ha (K.X i)
  comm' i i' _ := (sectionsChartBaseChange_naturality j j' a ha (K.d i i')).symm

/-- The diagram chase in the proof of `map_derivedSectionsChartComparison_comp_baseChange`. -/
private lemma baseChange_diagram {M M' E E' : Type*} [Category M] [Category M'] [Category E]
    [Category E'] {Γ : E ⥤ M} {Γ' : E' ⥤ M'} {L : M ⥤ M'} {J : E ⥤ E'} (β : Γ ⋙ L ⟶ J ⋙ Γ')
    {N : M} {A B : E} {κ : N ⟶ Γ.obj A} {f : A ⟶ B} {A₁ A₂ C : E'} {ch : J.obj B ⟶ C}
    {N₁ N₂ : M'} {c : L.obj N ⟶ N₁} {κ₁ : N₁ ⟶ Γ'.obj A₁} {g : A₁ ⟶ J.obj A} {g' : J.obj A ⟶ A₁}
    (hg : g ≫ g' = 𝟙 _) (h₁ : L.map κ ≫ β.app A = c ≫ κ₁ ≫ Γ'.map g) {q : A₁ ⟶ A₂} {f' : A₂ ⟶ C}
    (h₃ : J.map f ≫ ch = g' ≫ q ≫ f') {e : N₁ ⟶ N₂} {κ₂ : N₂ ⟶ Γ'.obj A₂}
    (h₄ : e ≫ κ₂ = κ₁ ≫ Γ'.map q) :
    L.map (κ ≫ Γ.map f) ≫ β.app B ≫ Γ'.map ch = (c ≫ e) ≫ κ₂ ≫ Γ'.map f' := by
  have h₂ := β.naturality_assoc f (Γ'.map ch)
  simp only [Functor.comp_map] at h₂
  rw [L.map_comp, Category.assoc, h₂, reassoc_of% h₁, ← Γ'.map_comp, ← Γ'.map_comp, h₃,
    reassoc_of% hg, Γ'.map_comp, Category.assoc, reassoc_of% h₄]

/-- For a complex $K$ of modules on $X$, the base change map $R' \otimes^{\mathbf{L}}_R K_U \to
K_{U'}$ is induced by the restriction of sections, through the comparisons of
`derivedSectionsChartComparison`. -/
theorem map_derivedSectionsChartComparison_comp_baseChange (K : CochainComplex X.Modules ℤ) :
    (totalDerivedExtensionScalars.{u, u, u} a.hom).functor.map
          (derivedSectionsChartComparison j K) ≫
        (derivedSectionsChartBaseChange j j' a ha).app (DerivedCategory.Q.obj K) =
      ((totalDerivedExtensionScalars.{u, u, u} a.hom).comparison.app _ ≫
          DerivedCategory.Q.map (sectionsChartComplexBaseChange j j' a ha K)) ≫
        derivedSectionsChartComparison j' K := by
  have := CommRingCat.isOpenImmersion_specMap_of_comp_eq j j' a ha
  have h1 := map_globalSectionsComplexComparison_comp_baseChange a (restrictComplex j K)
  have h3 := Functor.mapDerivedCategoryModelIso_hom_comp_compHom
    (restrictFunctorChartHom j j' a ha) (Iso.refl (DerivedCategory.Q.obj K))
  have h4 := globalSectionsComplexComparison_naturality (𝟙 (Spec R'))
    (Functor.mapHomologicalComplexCompHom (restrictFunctorChartHom j j' a ha) K)
  have hg := (Scheme.Modules.restrictFunctor
    (Spec.map a)).mapDerivedCategoryFactors.inv_hom_id_app (restrictComplex j K)
  have hc : sectionsChartComplexBaseChange j j' a ha K =
      sectionsComplexBaseChange a (restrictComplex j K) ≫
        ((globalSectionsOver (𝟙 (Spec R'))).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Functor.mapHomologicalComplexCompHom (restrictFunctorChartHom j j' a ha) K) := by
    ext i : 1
    refine Eq.trans ?_ (HomologicalComplex.comp_f _ _ i).symm
    rw [Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplexCompHom_f]
    exact eq_whisker (sectionsComplexBaseChange_f a (restrictComplex j K) i).symm _
  simp only [Functor.mapDerivedCategoryModelIso_hom, Iso.refl_hom,
    CategoryTheory.Functor.map_id] at h3
  rw [derivedSectionsChartBaseChange_app, hc, Functor.map_comp]
  refine (baseChange_diagram (derivedGlobalSectionsBaseChange a) hg h1 ?_ h4).trans
    (eq_whisker (Category.assoc _ _ _) _)
  refine Eq.trans ?_ (h3.trans (whisker_eq _ (whisker_eq _ (Category.comp_id _))))
  exact eq_whisker (congrArg _ (Category.comp_id _).symm) _

/-- The restriction $E_U \to E_{U'}$ is natural in $E$. -/
theorem derivedSectionsChartRestrict_naturality {E F : DerivedCategory X.Modules} (f : E ⟶ F) :
    (derivedSectionsChart j).map f ≫ derivedSectionsChartRestrict j j' a ha F =
      derivedSectionsChartRestrict j j' a ha E ≫
        (ModuleCat.restrictScalars.{u, u, u} a.hom).mapDerivedCategory.map
          ((derivedSectionsChart j').map f) := by
  rw [derivedSectionsChartRestrict_eq, derivedSectionsChartRestrict_eq]
  exact ((totalDerivedExtensionScalarsAdjunction a.hom).homEquiv_naturality_left _ _).symm.trans
    ((congrArg _ ((derivedSectionsChartBaseChange j j' a ha).naturality f)).trans
      ((totalDerivedExtensionScalarsAdjunction a.hom).homEquiv_naturality_right _ _))

/-- Let $X$ be locally Noetherian and $E, F \in D^b_{\mathrm{coh}}(X)$.  If $\sigma \in \Gamma(U,
\mathcal{E}xt^q(E, F))$ corresponds to $u \colon E_U \to F_U[q]$, and its restriction to $U'$ to $u'
\colon E_{U'} \to F_{U'}[q]$, then $u$ and $u'$ commute with the restrictions $E_U \to E_{U'}$ and
$F_U \to F_{U'}$. -/
theorem derivedSectionsChartRestrict_comp_map_sheafExt [IsLocallyNoetherian X]
    (E F : DerivedCategory X.Modules)
    (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
    (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F) (q : ℤ)
    (σ : (sectionsChart j).obj (DCAG.SheafOfModules.derivedSheafExt X.sheaf E F q)) :
    derivedSectionsChartRestrict j j' a ha E ≫
        (ModuleCat.restrictScalars.{u, u, u} a.hom).mapDerivedCategory.map
          (globalSectionsDerivedSheafExtLinearEquiv E F hE hF R' j' q
            (sectionsChartRestrict j j' a ha _ σ)) ≫
        ((ModuleCat.restrictScalars.{u, u, u} a.hom).mapDerivedCategory.commShiftIso q).hom.app _ =
      globalSectionsDerivedSheafExtLinearEquiv E F hE hF R j q σ ≫
        (derivedSectionsChartRestrict j j' a ha F)⟦q⟧' := by
  rw [derivedSectionsChartRestrict_eq, derivedSectionsChartRestrict_eq]
  exact (totalDerivedExtensionScalarsAdjunction a.hom).homEquiv_comp_map_comp_commShiftIso q _ _ _ _
    (globalSectionsDerivedSheafExtLinearEquiv_restrict j j' a ha E F hE hF q σ)

/-- The restriction of sections $\Gamma(U, N) \to \Gamma(U', N)$ as a map of $R$-modules
(`sectionsChartRestrictHom_apply`): the transpose of `sectionsChartBaseChange`. -/
def sectionsChartRestrictHom (N : X.Modules) : (sectionsChart j).obj N ⟶
    (ModuleCat.restrictScalars.{u, u, u} a.hom).obj ((sectionsChart j').obj N) :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} a.hom).homEquiv _ _
    (sectionsChartBaseChange j j' a ha N)

/-- The map `sectionsChartRestrictHom` is natural in the module. -/
theorem sectionsChartRestrictHom_naturality {N N' : X.Modules} (f : N ⟶ N') :
    (sectionsChart j).map f ≫ sectionsChartRestrictHom j j' a ha N' =
      sectionsChartRestrictHom j j' a ha N ≫
        (ModuleCat.restrictScalars.{u, u, u} a.hom).map ((sectionsChart j').map f) :=
  ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} a.hom).homEquiv_naturality_left _ _).symm.trans
    ((congrArg _ (sectionsChartBaseChange_naturality j j' a ha f)).trans
      ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} a.hom).homEquiv_naturality_right _ _))

/-- The map `sectionsChartRestrictHom` is the restriction of sections. -/
theorem sectionsChartRestrictHom_apply (N : X.Modules) (s : (sectionsChart j).obj N) :
    sectionsChartRestrictHom j j' a ha N s = sectionsChartRestrict j j' a ha N s := by
  have := CommRingCat.isOpenImmersion_specMap_of_comp_eq j j' a ha
  have h : sectionsChartRestrictHom j j' a ha N =
      (globalSectionsRestrict a).app ((Scheme.Modules.restrictFunctor j).obj N) ≫
        (ModuleCat.restrictScalars.{u, u, u} a.hom).map
          ((globalSectionsOver (𝟙 (Spec R'))).map ((restrictFunctorChartHom j j' a ha).app N)) :=
    ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} a.hom).homEquiv_naturality_right _ _).trans
      (eq_whisker (homEquiv_globalSectionsBaseChange_app a _) _)
  rw [h, sectionsChartRestrict_apply]
  have h₁ : (globalSectionsRestrict a).app ((Scheme.Modules.restrictFunctor j).obj N) s =
      N.presheaf.map (homOfLE (j.image_mono (le_top : Spec.map a ''ᵁ ⊤ ≤ ⊤))).op s :=
    globalSectionsRestrict_app_apply a _ s
  refine (restrictFunctorChartHom_app_app j j' a ha N ⊤ _).trans
    ((congrArg (N.presheaf.map _) h₁).trans ?_)
  exact ConcreteCategory.congr_hom (N.presheaf.map_comp _ _).symm s

/-- The restriction of sections for a complex of modules, term by term. -/
def sectionsComplexRestrict (K : CochainComplex X.Modules ℤ) : sectionsComplex R j K ⟶
    ((ModuleCat.restrictScalars.{u, u, u} a.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (sectionsComplex R' j' K) where
  f i := sectionsChartRestrictHom j j' a ha (K.X i)
  comm' i i' _ := (sectionsChartRestrictHom_naturality j j' a ha (K.d i i')).symm

/-- For a complex $K$ of modules on $X$, the restriction $K_U \to K_{U'}$ is the restriction of
sections on the complexes $\Gamma(U, K)$ and $\Gamma(U', K)$. -/
theorem derivedSectionsChartComparison_comp_restrict (K : CochainComplex X.Modules ℤ) :
    derivedSectionsChartComparison j K ≫ derivedSectionsChartRestrict j j' a ha _ =
      (DerivedCategory.Q.map (sectionsComplexRestrict j j' a ha K) ≫
        (ModuleCat.restrictScalars.{u, u, u} a.hom).mapDerivedCategoryFactors.inv.app _) ≫
          (ModuleCat.restrictScalars.{u, u, u} a.hom).mapDerivedCategory.map
            (derivedSectionsChartComparison j' K) := by
  have h := congrArg ((totalDerivedExtensionScalarsAdjunction a.hom).homEquiv _ _)
    (map_derivedSectionsChartComparison_comp_baseChange j j' a ha K)
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at h
  rw [derivedSectionsChartRestrict_eq]
  refine h.trans (eq_whisker ?_ _)
  have h1 := totalDerivedExtensionScalarsAdjunction_unit_app_Q a.hom (sectionsComplex R j K)
  have h2 := (ModuleCat.restrictScalars.{u, u, u} a.hom).mapDerivedCategoryFactors.inv.naturality
    (sectionsChartComplexBaseChange j j' a ha K)
  have h3 : sectionsComplexRestrict j j' a ha K =
      ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} a.hom).mapHomologicalComplex
        (ComplexShape.up ℤ)).unit.app (sectionsComplex R j K) ≫
        ((ModuleCat.restrictScalars.{u, u, u} a.hom).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (sectionsChartComplexBaseChange j j' a ha K) := by
    ext i : 1
    exact (Adjunction.homEquiv_unit _ _ _ _).trans rfl
  have h4 := (ModuleCat.restrictScalars.{u, u, u} a.hom).mapDerivedCategory.map_comp
    ((totalDerivedExtensionScalars.{u, u, u} a.hom).comparison.app (sectionsComplex R j K))
    (DerivedCategory.Q.map (sectionsChartComplexBaseChange j j' a ha K))
  rw [Adjunction.homEquiv_unit, h3, Functor.map_comp]
  refine (whisker_eq _ h4).trans ((Category.assoc _ _ _).symm.trans ((eq_whisker h1 _).trans ?_))
  exact (Category.assoc _ _ _).trans ((whisker_eq _ h2.symm).trans (Category.assoc _ _ _).symm)

/-! ### Modules in degree zero -/

/-- For a module $N$ on $X$ in degree zero, the complex of sections over $U$ is $\Gamma(U, N)$ in
degree zero. -/
def sectionsComplexSingleIso (N : X.Modules) :
    (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj ((sectionsChart j).obj N) ≅
      sectionsComplex R j ((CochainComplex.singleFunctor X.Modules 0).obj N) :=
  ((globalSectionsOver (𝟙 (Spec R))).mapCochainComplexSingleFunctor 0).symm.app _ ≪≫
    ((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (((Scheme.Modules.restrictFunctor j).mapCochainComplexSingleFunctor 0).symm.app N)

/-- The isomorphism `sectionsComplexSingleIso` in degree zero. -/
theorem singleObjXSelf_inv_comp_sectionsComplexSingleIso_hom_f (N : X.Modules) :
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
        ((sectionsChart j).obj N)).inv ≫ (sectionsComplexSingleIso j N).hom.f 0 =
      (sectionsChart j).map
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) N).inv := by
  simp [sectionsComplexSingleIso, Functor.mapCochainComplexSingleFunctor]

/-- The diagram chase in the proof of `sectionsComplexSingleIso_hom_comp_restrict`. -/
private lemma single_f_diagram {D D' : Type*} [Category D] [Category D'] (F : D' ⥤ D)
    {A₀ A A₁ A₂ : D} {B₀ B B₁ : D'} {s : A₀ ⟶ A} {c : A ⟶ A₁} {e : A₀ ⟶ A₁} (hc : s ≫ c = e)
    {ρ : A₁ ⟶ F.obj B₁} {r : A₀ ⟶ F.obj B₀} {e' : B₀ ⟶ B₁} (h : e ≫ ρ = r ≫ F.map e')
    {r' : A ⟶ A₂} {s₁ : F.obj B₀ ⟶ A₂} (h₃ : s ≫ r' = r ≫ s₁) {t : A₂ ⟶ F.obj B} {s' : B₀ ⟶ B}
    (h₄ : s₁ ≫ t = F.map s') {c' : B ⟶ B₁} (h₁ : F.map s' ≫ F.map c' = F.map e') :
    s ≫ c ≫ ρ = s ≫ r' ≫ t ≫ F.map c' := by
  rw [reassoc_of% hc, reassoc_of% h₃, reassoc_of% h₄, h₁, h]

/-- The isomorphism `sectionsComplexSingleIso` is compatible with the restriction of sections. -/
theorem sectionsComplexSingleIso_hom_comp_restrict (N : X.Modules) :
    (sectionsComplexSingleIso j N).hom ≫ sectionsComplexRestrict j j' a ha _ =
      (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).map
          (sectionsChartRestrictHom j j' a ha N) ≫
        ((ModuleCat.restrictScalars.{u, u, u} a.hom).mapCochainComplexSingleFunctor 0).inv.app _ ≫
          ((ModuleCat.restrictScalars.{u, u, u} a.hom).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (sectionsComplexSingleIso j' N).hom := by
  apply HomologicalComplex.from_single_hom_ext
  let F := ModuleCat.restrictScalars.{u, u, u} a.hom
  rw [← cancel_epi (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
        ((sectionsChart j).obj N)).inv]
  have h₁ := congrArg F.map (singleObjXSelf_inv_comp_sectionsComplexSingleIso_hom_f j' N)
  have h₂ := sectionsChartRestrictHom_naturality j j' a ha
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) N).inv
  have h₃ : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
        ((sectionsChart j).obj N)).inv ≫ ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).map
          (sectionsChartRestrictHom j j' a ha N)).f 0 = sectionsChartRestrictHom j j' a ha N ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) _).inv := by
    exact (whisker_eq _ (HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) (0 : ℤ) _)).trans
      (Iso.inv_hom_id_assoc _ _)
  have h₄ : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) _).inv ≫
      ((F.mapCochainComplexSingleFunctor 0).inv.app ((sectionsChart j').obj N)).f 0 =
      F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) _).inv := by
    simp [Functor.mapCochainComplexSingleFunctor]
  exact single_f_diagram F (singleObjXSelf_inv_comp_sectionsComplexSingleIso_hom_f j N) h₂ h₃ h₄
    ((F.map_comp _ _).symm.trans h₁)

/-- For a module $N$ on $X$, the morphism from $\Gamma(U, N)$ in degree zero to $N_U = R\Gamma(U,
N|_U)$. -/
def derivedSectionsChartSingleHom (N : X.Modules) :
    (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj ((sectionsChart j).obj N) ⟶
      (derivedSectionsChart j).obj ((DerivedCategory.singleFunctor X.Modules 0).obj N) :=
  DerivedCategory.Q.map (sectionsComplexSingleIso j N).hom ≫ derivedSectionsChartComparison j _

/-- The diagram chase in the proof of `derivedSectionsChartSingleHom_comp_restrict`. -/
private lemma single_diagram {D D' : Type*} [Category D] [Category D'] (F : D' ⥤ D)
    {A₀ A₁ A₂ A₃ A₄ A₅ : D} {B₀ B₁ B₂ : D'} {c : A₀ ⟶ A₁} {κ : A₁ ⟶ A₂} {θ : A₂ ⟶ F.obj B₂}
    {ρ : A₁ ⟶ A₃} {f : A₃ ⟶ F.obj B₁} {κ' : B₁ ⟶ B₂} (h₂ : κ ≫ θ = (ρ ≫ f) ≫ F.map κ')
    {r : A₀ ⟶ A₄} {s : A₄ ⟶ A₅} {t : A₅ ⟶ A₃} (h₁ : c ≫ ρ = r ≫ s ≫ t) {g : A₅ ⟶ F.obj B₀}
    {c' : B₀ ⟶ B₁} (h₃ : t ≫ f = g ≫ F.map c') {p : A₄ ⟶ F.obj B₀} {q : F.obj B₀ ⟶ A₅}
    (h₄ : p ≫ q = s) (h₅ : q ≫ g = 𝟙 _) :
    (c ≫ κ) ≫ θ = (r ≫ p) ≫ F.map (c' ≫ κ') := by
  subst h₄
  simp only [Category.assoc] at h₁ h₂ ⊢
  rw [h₂, reassoc_of% h₁, reassoc_of% h₃, reassoc_of% h₅, F.map_comp]

/-- For a module $N$ on $X$, the restriction $N_U \to N_{U'}$ is the restriction of sections
$\Gamma(U, N) \to \Gamma(U', N)$. -/
theorem derivedSectionsChartSingleHom_comp_restrict (N : X.Modules) :
    derivedSectionsChartSingleHom j N ≫ derivedSectionsChartRestrict j j' a ha _ =
      (ModuleCat.restrictScalars.{u, u, u} a.hom).singleToMapSingle
          (sectionsChartRestrictHom j j' a ha N) 0 ≫
        (ModuleCat.restrictScalars.{u, u, u} a.hom).mapDerivedCategory.map
          (derivedSectionsChartSingleHom j' N) := by
  have h₁ := congrArg DerivedCategory.Q.map
    (sectionsComplexSingleIso_hom_comp_restrict j j' a ha N)
  have h₂ := derivedSectionsChartComparison_comp_restrict j j' a ha
    ((CochainComplex.singleFunctor X.Modules 0).obj N)
  let F := ModuleCat.restrictScalars.{u, u, u} a.hom
  have h₃ := F.mapDerivedCategoryFactors.inv.naturality (sectionsComplexSingleIso j' N).hom
  have h₄ := F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app
    ((sectionsChart j').obj N)
  have h₅ := F.mapDerivedCategoryFactors.hom_inv_id_app
    ((CochainComplex.singleFunctor (ModuleCat.{u} R') 0).obj ((sectionsChart j').obj N))
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h₁
  rw [Functor.singleToMapSingle_eq]
  exact single_diagram F.mapDerivedCategory h₂ h₁ h₃ h₄ h₅

/-- For a quasi-coherent module $N$ on $X$, the object $N_U$ is $\Gamma(U, N)$ in degree zero, as
$U$ is affine (`AlgebraicGeometry.isIso_globalSectionsComplexComparison_of_plus_of_isQuasicoherent`,
[Stacks, Tag 01XB]). -/
instance instIsIsoDerivedSectionsChartSingleHom (N : X.Modules) [N.IsQuasicoherent] :
    IsIso (derivedSectionsChartSingleHom j N) := by
  have h : IsIso (globalSectionsComplexComparison (𝟙 (Spec R))
      (restrictComplex j ((CochainComplex.singleFunctor X.Modules 0).obj N))) := by
    refine isIso_globalSectionsComplexComparison_of_plus_of_isQuasicoherent (𝟙 (Spec R)) _
      ⟨0, ?_⟩ fun n ↦ ?_
    · exact (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn ↦
        (Scheme.Modules.restrictFunctor j).map_isZero
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N n hn.ne)
    · by_cases hn : n = 0
      · subst hn
        have : N.IsQuasicoherent := inferInstance
        have h1 := Scheme.Modules.isQuasicoherent_restrictFunctor j N
        exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
          ((Scheme.Modules.restrictFunctor j).mapIso
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) N)).symm h1
      · exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_isZero
          ((Scheme.Modules.restrictFunctor j).map_isZero
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N n hn))
  unfold derivedSectionsChartSingleHom derivedSectionsChartComparison
  infer_instance

end DCAG.CompleteIntersection
