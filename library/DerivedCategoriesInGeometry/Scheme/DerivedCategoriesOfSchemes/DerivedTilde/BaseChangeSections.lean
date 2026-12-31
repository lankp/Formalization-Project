/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde.BaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde.GlobalSectionsCocycle
public import Preliminaries.Categories.Adjunction.MatesHomEquiv

/-!
# The base change map on derived global sections and the restriction of sections

For an open immersion $\operatorname{Spec}(R') \to \operatorname{Spec}(R)$ and a complex $K$ of
modules on $\operatorname{Spec}(R)$, the base change map $R' \otimes^{\mathbf{L}}_R
R\Gamma(\operatorname{Spec} R, K) \to R\Gamma(\operatorname{Spec} R', K)$ is computed on the
complexes of sections: there it is the restriction of sections.

## Main definitions

* `AlgebraicGeometry.globalSectionsRestrict`: the restriction of sections, as a map of $R$-modules.
* `AlgebraicGeometry.globalSectionsBaseChange`: the induced map
  $R' \otimes_R \Gamma(\operatorname{Spec} R, N) \to \Gamma(\operatorname{Spec} R', N)$.

## Main results

* `AlgebraicGeometry.homEquiv_tildeSectionsHom`: the comparison $\Gamma \to R\Gamma$ on
  $\operatorname{Spec}(R)$ is the transpose of the counits $\Gamma(K)^{\sim} \to K$.
* `AlgebraicGeometry.map_globalSectionsComplexComparison_comp_baseChange`: the base change map on
  complexes of sections.

## References

* [Stacks, Tags 06Z0, 01I8]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry

section Counit

variable (R : CommRingCat.{u})

/-- The diagram chase in the proof of `homEquiv_tildeSectionsHom`. -/
private lemma comp_map_comp_eq {C D : Type*} [Category C] [Category D] (G : C ⥤ D)
    {A B : D} {X Y Z : C} {u : A ⟶ G.obj X} {f : X ⟶ Y} {g : Y ⟶ Z} {q : A ⟶ B}
    {κ : B ⟶ G.obj Y} {p : B ⟶ A} {κ' : A ⟶ G.obj Z} (h : u ≫ G.map f = q ≫ κ)
    (h2 : p ≫ κ' = κ ≫ G.map g) (h3 : q ≫ p = 𝟙 _) : u ≫ G.map (f ≫ g) = κ' := by
  rw [G.map_comp, reassoc_of% h, ← h2, reassoc_of% h3]

/-- For a complex $K$ of modules on $\operatorname{Spec} R$, the morphism from the derived
sheafification of $\Gamma(\operatorname{Spec} R, K)$ to $K$ given by the counit in each degree. -/
def tildeSectionsHom (K : CochainComplex (Spec R).Modules ℤ) :
    (derivedTilde R ⋙ (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
          (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).ι).obj (DerivedCategory.Q.obj
      (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ⟶
      DerivedCategory.Q.obj K :=
  (derivedTildeFactors R).hom.app _ ≫
    DerivedCategory.Q.map ((tildeSectionsComplexAdjunction R).counit.app K)

/-- The comparison $\Gamma(\operatorname{Spec} R, K) \to R\Gamma(\operatorname{Spec} R, K)$ is the
transpose of `tildeSectionsHom`. -/
theorem homEquiv_tildeSectionsHom (K : CochainComplex (Spec R).Modules ℤ) :
    (tildeSectionsAdjunction R).homEquiv _ _ (tildeSectionsHom R K) =
      globalSectionsComplexComparison (𝟙 (Spec R)) K := by
  have h3 := congrArg DerivedCategory.Q.map
    ((tildeSectionsComplexAdjunction R).right_triangle_components K)
  rw [DerivedCategory.Q.map_comp, DerivedCategory.Q.map_id] at h3
  rw [Adjunction.homEquiv_unit]
  exact comp_map_comp_eq _ (tildeSectionsAdjunction_unit_app_Q R _)
    (globalSectionsComplexComparison_naturality (𝟙 (Spec R)) _) h3

end Counit

variable {R R' : CommRingCat.{u}} (a : R ⟶ R') [IsOpenImmersion (Spec.map a)]

/-- For an open immersion $\operatorname{Spec}(R') \to \operatorname{Spec}(R)$, the restriction of
sections $\Gamma(\operatorname{Spec} R, N) \to \Gamma(\operatorname{Spec} R', N)$ as a map of
$R$-modules, natural in $N$. -/
def globalSectionsRestrict : globalSectionsOver (𝟙 (Spec R)) ⟶
    Scheme.Modules.restrictFunctor (Spec.map a) ⋙ globalSectionsOver (𝟙 (Spec R')) ⋙
      ModuleCat.restrictScalars a.hom :=
  Functor.whiskerRight (Scheme.Modules.restrictAdjunction (Spec.map a)).unit
      (globalSectionsOver (𝟙 (Spec R))) ≫
    Functor.whiskerLeft (Scheme.Modules.restrictFunctor (Spec.map a))
      (DCAG.AffineTilde.pushforwardGammaIso a).hom

/-- The map `globalSectionsRestrict` is the restriction map of the presheaf $N$. -/
theorem globalSectionsRestrict_app_apply (N : (Spec R).Modules)
    (s : (globalSectionsOver (𝟙 (Spec R))).obj N) :
    (globalSectionsRestrict a).app N s =
      N.presheaf.map (homOfLE (le_top : Spec.map a ''ᵁ ⊤ ≤ ⊤)).op s :=
  rfl

/-- For an open immersion $\operatorname{Spec}(R') \to \operatorname{Spec}(R)$, the map $R'
\otimes_R \Gamma(\operatorname{Spec} R, N) \to \Gamma(\operatorname{Spec} R', N)$ given by the
restriction of sections. -/
def globalSectionsBaseChange : globalSectionsOver (𝟙 (Spec R)) ⋙
      ModuleCat.extendScalars.{u, u, u} a.hom ⟶
    Scheme.Modules.restrictFunctor (Spec.map a) ⋙ globalSectionsOver (𝟙 (Spec R')) where
  app N := ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} a.hom).homEquiv _ _).symm
    ((globalSectionsRestrict a).app N)
  naturality _ _ f :=
    ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} a.hom).homEquiv_naturality_left_symm
      _ _).symm.trans ((congrArg _ ((globalSectionsRestrict a).naturality f)).trans
    ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} a.hom).homEquiv_naturality_right_symm _ _))

/-- The transpose of `globalSectionsBaseChange` is the restriction of sections. -/
theorem homEquiv_globalSectionsBaseChange_app (N : (Spec R).Modules) :
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} a.hom).homEquiv _ _
      ((globalSectionsBaseChange a).app N) = (globalSectionsRestrict a).app N :=
  Equiv.apply_symm_apply _ _

/-- For a module $N$ on $\operatorname{Spec}(R)$ and $M = \Gamma(\operatorname{Spec} R, N)$, the
restriction to $\operatorname{Spec}(R')$ of $\widetilde{M} \to N$ is $(R' \otimes_R M)^{\sim} \to
\Gamma(\operatorname{Spec} R', N)^{\sim} \to N|_{\operatorname{Spec} R'}$. -/
theorem tildeRestrictIso_inv_comp_map_counit (N : (Spec R).Modules) :
    (DCAG.AffineTilde.tildeRestrictIso a).inv.app
          ((globalSectionsOver (𝟙 (Spec R))).obj N) ≫
        (Scheme.Modules.restrictFunctor (Spec.map a)).map
          ((tildeGlobalSectionsOverAdjunction R).counit.app N) =
      (tilde.functor R').map ((globalSectionsBaseChange a).app N) ≫
        (tildeGlobalSectionsOverAdjunction R').counit.app
          ((Scheme.Modules.restrictFunctor (Spec.map a)).obj N) := by
  have h : DCAG.AffineTilde.tildeRestrictIso a = Adjunction.leftAdjointUniq
      ((tildeGlobalSectionsOverAdjunction R).comp
        (Scheme.Modules.restrictAdjunction (Spec.map a)))
      (((ModuleCat.extendRestrictScalarsAdj.{u, u, u} a.hom).comp
        (tildeGlobalSectionsOverAdjunction R')).ofNatIsoRight
          (DCAG.AffineTilde.pushforwardGammaIso a).symm) := rfl
  rw [h]
  exact Adjunction.leftAdjointUniq_inv_app_comp_map_counit (tildeGlobalSectionsOverAdjunction R)
    (tildeGlobalSectionsOverAdjunction R') (Scheme.Modules.restrictAdjunction (Spec.map a))
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} a.hom)
    (DCAG.AffineTilde.pushforwardGammaIso a) N

/-- The map `globalSectionsBaseChange` for a complex of modules, term by term. -/
def sectionsComplexBaseChange (K : CochainComplex (Spec R).Modules ℤ) :
    ((ModuleCat.extendScalars.{u, u, u} a.hom).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶
    ((globalSectionsOver (𝟙 (Spec R'))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((Scheme.Modules.restrictFunctor (Spec.map a)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) where
  f i := (globalSectionsBaseChange a).app (K.X i)
  comm' i j _ := ((globalSectionsBaseChange a).naturality (K.d i j)).symm

/-- The terms of `sectionsComplexBaseChange`. -/
@[simp]
theorem sectionsComplexBaseChange_f (K : CochainComplex (Spec R).Modules ℤ) (i : ℤ) :
    (sectionsComplexBaseChange a K).f i = (globalSectionsBaseChange a).app (K.X i) := rfl

/-- The diagram chase in the proof of `extensionTildeHom_app_comp_map_tildeSectionsHom`. -/
private lemma extensionTilde_diagram {D₀ E E' : Type*} [Category D₀] [Category E]
    [Category E']
    {T' T'd : D₀ ⥤ E'} {Jd : E ⥤ E'} (u : T' ⟶ T'd) {LM X₁ X₂ : D₀} {fl : LM ⟶ X₁}
    {Ef : X₁ ⟶ X₂} {cmp : LM ⟶ X₂} (hfl : fl ≫ Ef = cmp) {A B C C' : E}
    {v : T'd.obj X₁ ⟶ Jd.obj A} {ci : A ⟶ B} {c : B ⟶ A} (hc : ci ≫ c = 𝟙 _) {f : A ⟶ C}
    {ct : C ⟶ C'} {Y₁ Y₂ Y₃ Y₄ : E'} {Jf : Jd.obj C ⟶ Y₁} {T'f : T'd.obj X₂ ⟶ Y₂} {sq : Y₂ ⟶ Y₁}
    (hD : v ≫ Jd.map f ≫ Jf = T'd.map Ef ≫ T'f ≫ sq) {X₃ : D₀} {ε : X₂ ⟶ X₃}
    {T'f' : T'd.obj X₃ ⟶ Y₃} {Tε : Y₂ ⟶ Y₃} (hT : T'd.map ε ≫ T'f' = T'f ≫ Tε)
    {Jct : Y₁ ⟶ Y₄} {ct' : Y₃ ⟶ Y₄} (hs : sq ≫ Jct = Tε ≫ ct') {Jf' : Jd.obj C' ⟶ Y₄}
    {Jfi : Y₄ ⟶ Jd.obj C'} (hJ' : Jf' ≫ Jfi = 𝟙 _) (hJ : Jd.map ct ≫ Jf' = Jf ≫ Jct) :
    (T'.map fl ≫ u.app X₁ ≫ v ≫ Jd.map ci) ≫ Jd.map ((c ≫ f) ≫ ct) =
      T'.map (cmp ≫ ε) ≫ (((u.app X₃ ≫ T'f') ≫ ct') ≫ Jfi) := by
  have h1 : Jd.map ct = Jf ≫ Jct ≫ Jfi := by
    rw [← reassoc_of% hJ, hJ', Category.comp_id]
  have h2 : Jd.map ci ≫ Jd.map c = 𝟙 _ := by rw [← Jd.map_comp, hc, Jd.map_id]
  subst hfl
  simp only [Functor.map_comp, Category.assoc]
  simp only [u.naturality_assoc]
  rw [reassoc_of% h2, h1, reassoc_of% hD, reassoc_of% hs, reassoc_of% hT]

/-- The statement of `tildeRestrictIso_inv_comp_map_counit` for a complex of modules. -/
theorem squareHom_comp_map_counit_app (K : CochainComplex (Spec R).Modules ℤ) :
    Functor.mapHomologicalComplexSquareHom (DCAG.AffineTilde.tildeRestrictIso a).inv
        (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      ((Scheme.Modules.restrictFunctor (Spec.map a)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map ((tildeSectionsComplexAdjunction R).counit.app K) =
      ((tilde.functor R').mapHomologicalComplex
          (ComplexShape.up ℤ)).map (sectionsComplexBaseChange a K) ≫
        (tildeSectionsComplexAdjunction R').counit.app _ := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ?_
  have h := tildeRestrictIso_inv_comp_map_counit a (K.X i)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  refine (whisker_eq _ (congrArg (Scheme.Modules.restrictFunctor (Spec.map a)).map
    (tildeSectionsComplexAdjunction_counit_app_f R K i))).trans ?_
  refine Eq.trans ?_ (whisker_eq
    ((((tilde.functor R').mapHomologicalComplex (ComplexShape.up ℤ)).map
      (sectionsComplexBaseChange a K)).f i)
    (tildeSectionsComplexAdjunction_counit_app_f R'
      (((Scheme.Modules.restrictFunctor (Spec.map a)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) i)).symm
  exact h

/-- For a complex $K$ of modules on $\operatorname{Spec}(R)$, the restriction to
$\operatorname{Spec}(R')$ of `tildeSectionsHom R K` corresponds to `tildeSectionsHom R'` for the
restriction of $K$, through the map $R' \otimes_R \Gamma(\operatorname{Spec} R, K) \to
\Gamma(\operatorname{Spec} R', K)$. -/
theorem extensionTildeHom_app_comp_map_tildeSectionsHom (K : CochainComplex (Spec R).Modules ℤ) :
    (extensionTildeHom a).app _ ≫
        (Scheme.Modules.restrictFunctor (Spec.map a)).mapDerivedCategory.map
          (tildeSectionsHom R K) =
      (derivedTilde R' ⋙ (DerivedCategoryB.derivedCategoryB (A := (Spec R').Modules)
          (SheafOfModules.isQuasicoherent (Spec R').ringCatSheaf)).ι).map
        ((totalDerivedExtensionScalars.{u, u, u} a.hom).comparison.app _ ≫
          DerivedCategory.Q.map (sectionsComplexBaseChange a K)) ≫
        (tildeSectionsHom R' _ ≫
          (Scheme.Modules.restrictFunctor (Spec.map a)).mapDerivedCategoryFactors.inv.app K) := by
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    (CommRingCat.flat_of_isOpenImmersion_specMap a)
  let P := ((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  have hD := Functor.mapDerivedCategoryCompHom_app_Q_comp_factors
    (DCAG.AffineTilde.tildeRestrictIso a).inv P
  have hfl := flatDerivedExtensionScalarsIso_hom_app_Q a.hom
    (CommRingCat.flat_of_isOpenImmersion_specMap a) P
  have hc := (derivedTildeCompι R).inv_hom_id_app (DerivedCategory.Q.obj P)
  have hT := (tilde.functor R').mapDerivedCategoryFactors.hom.naturality
    (sectionsComplexBaseChange a K)
  have hJ := (Scheme.Modules.restrictFunctor (Spec.map a)).mapDerivedCategoryFactors.hom.naturality
    ((tildeSectionsComplexAdjunction R).counit.app K)
  have hJ' := (Scheme.Modules.restrictFunctor
    (Spec.map a)).mapDerivedCategoryFactors.hom_inv_id_app K
  have hs : DerivedCategory.Q.map (Functor.mapHomologicalComplexSquareHom
      (DCAG.AffineTilde.tildeRestrictIso a).inv P) ≫
        DerivedCategory.Q.map (((Scheme.Modules.restrictFunctor (Spec.map a)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map ((tildeSectionsComplexAdjunction R).counit.app K)) =
      DerivedCategory.Q.map (((tilde.functor R').mapHomologicalComplex
          (ComplexShape.up ℤ)).map (sectionsComplexBaseChange a K)) ≫
        DerivedCategory.Q.map ((tildeSectionsComplexAdjunction R').counit.app _) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (squareHom_comp_map_counit_app a K)
  refine (eq_whisker (extensionTildeHom_app a _) _).trans ?_
  exact extensionTilde_diagram (derivedTildeCompι R').hom hfl hc
    ((Category.assoc _ _ _).trans hD :) hT hs hJ' hJ

/-- **The base change map on sections.**  For a complex $K$ of modules on $\operatorname{Spec}(R)$
and an open immersion $\operatorname{Spec}(R') \to \operatorname{Spec}(R)$, the base change map $R'
\otimes^{\mathbf{L}}_R R\Gamma(\operatorname{Spec} R, K) \to R\Gamma(\operatorname{Spec} R', K)$ is
induced by the restriction of sections $\Gamma(\operatorname{Spec} R, K) \to
\Gamma(\operatorname{Spec} R', K)$, through the comparisons of the complexes of sections with the
derived global sections. -/
theorem map_globalSectionsComplexComparison_comp_baseChange
    (K : CochainComplex (Spec R).Modules ℤ) :
    (totalDerivedExtensionScalars.{u, u, u} a.hom).functor.map
          (globalSectionsComplexComparison (𝟙 (Spec R)) K) ≫
        (derivedGlobalSectionsBaseChange a).app (DerivedCategory.Q.obj K) =
      ((totalDerivedExtensionScalars.{u, u, u} a.hom).comparison.app _ ≫
          DerivedCategory.Q.map (sectionsComplexBaseChange a K)) ≫
        globalSectionsComplexComparison (𝟙 (Spec R')) _ ≫
          (derivedGlobalSectionsOver (𝟙 (Spec R'))).map
            ((Scheme.Modules.restrictFunctor
              (Spec.map a)).mapDerivedCategoryFactors.inv.app K) := by
  have h := Adjunction.map_homEquiv_comp_mateEquiv_app (tildeSectionsAdjunction R)
    (tildeSectionsAdjunction R') (extensionTildeHom a) (tildeSectionsHom R K) _ _
    (extensionTildeHom_app_comp_map_tildeSectionsHom a K)
  rw [homEquiv_tildeSectionsHom, Adjunction.homEquiv_naturality_right,
    homEquiv_tildeSectionsHom] at h
  exact h

end AlgebraicGeometry
