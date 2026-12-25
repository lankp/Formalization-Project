/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.SheafExtRestriction
import FourierMukai.ForStacks.AlgebraicGeometry.DerivedTilde.BaseChange

/-!
# Restriction of sections of sheaf Ext is base change

Let $X$ be a locally Noetherian scheme and $E, F \in D^b_{\mathrm{coh}}(X)$.  For an affine open
subset $U = \operatorname{Spec}(R)$ let $E_U = R\Gamma(U, E) \in D(R)$.  Under the isomorphisms
$\Gamma(U, \mathcal{E}xt^q(E, F)) \cong \operatorname{Hom}_{D(R)}(E_U, F_U[q])$ of [Lan26l, §2.6],
restriction from $U$ to a smaller affine open subset $U' = \operatorname{Spec}(R')$ is
$R' \otimes^{\mathbf{L}}_R -$.

## Main definitions

* `FourierMukai.CompleteIntersection.derivedSectionsChart`: the functor $E \mapsto E_U$.
* `FourierMukai.CompleteIntersection.derivedSectionsChartBaseChange`: the base change map
  $R' \otimes^{\mathbf{L}}_R E_U \to E_{U'}$.

## Main results

* `FourierMukai.CompleteIntersection.isIso_derivedSectionsChartBaseChange_app`: the base change map
  is an isomorphism if $E$ has quasi-coherent cohomology sheaves.
* `FourierMukai.CompleteIntersection.globalSectionsDerivedSheafExtLinearEquiv_restrict`:
  restriction of the sections of $\mathcal{E}xt^q(E, F)$ is base change.

## References

* [Lan26l], §2.6
* [Stacks, Tag 06Z0]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CochainComplex.DerivedExtensionScalars

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace FourierMukai.CompleteIntersection

/-- For an open immersion $j \colon U = \operatorname{Spec}(R) \to X$, the functor $E \mapsto E_U =
R\Gamma(U, Lj^*E)$ to $D(R)$.  It is an abbreviation so that the lemmas on its two factors apply. -/
abbrev derivedSectionsChart {X : Scheme.{u}} {R : CommRingCat.{u}} (j : Spec R ⟶ X)
    [IsOpenImmersion j] : DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (Scheme.Modules.restrictFunctor j).mapDerivedCategory ⋙ derivedGlobalSectionsOver (𝟙 (Spec R))

variable {X : Scheme.{u}} {R R' : CommRingCat.{u}} (j : Spec R ⟶ X) [IsOpenImmersion j]
  (j' : Spec R' ⟶ X) [IsOpenImmersion j'] (a : R ⟶ R') (ha : Spec.map a ≫ j = j')

/-- For affine open subsets $U' = \operatorname{Spec}(R') \subseteq U = \operatorname{Spec}(R)$ of
$X$, the base change map $R' \otimes^{\mathbf{L}}_R E_U \to E_{U'}$, natural in $E$. -/
def derivedSectionsChartBaseChange :
    derivedSectionsChart j ⋙ (totalDerivedExtensionScalars.{u, u, u} a.hom).functor ⟶
      derivedSectionsChart j' :=
  haveI := CommRingCat.isOpenImmersion_specMap_of_comp_eq j j' a ha
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (Scheme.Modules.restrictFunctor j).mapDerivedCategory
      (derivedGlobalSectionsBaseChange a) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Functor.mapDerivedCategoryCompHom (restrictFunctorChartHom j j' a ha))
      (derivedGlobalSectionsOver (𝟙 (Spec R')))

/-- The base change map $R' \otimes^{\mathbf{L}}_R E_U \to E_{U'}$ is that of
`AlgebraicGeometry.derivedGlobalSectionsBaseChange` for $E|_U$, followed by $(E|_U)|_{U'} \cong
E|_{U'}$. -/
theorem derivedSectionsChartBaseChange_app [IsOpenImmersion (Spec.map a)]
    (E : DerivedCategory X.Modules) :
    (derivedSectionsChartBaseChange j j' a ha).app E =
      (derivedGlobalSectionsBaseChange a).app
          ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E) ≫
        (derivedGlobalSectionsOver (𝟙 (Spec R'))).map
          ((Functor.mapDerivedCategoryCompHom (restrictFunctorChartHom j j' a ha)).app E) := by
  simp [derivedSectionsChartBaseChange]

/-- The base change map $R' \otimes^{\mathbf{L}}_R E_U \to E_{U'}$ commutes with the shifts. -/
instance instCommShiftDerivedSectionsChartBaseChange :
    NatTrans.CommShift (derivedSectionsChartBaseChange j j' a ha) ℤ := by
  have := CommRingCat.isOpenImmersion_specMap_of_comp_eq j j' a ha
  unfold derivedSectionsChartBaseChange
  infer_instance

/-- The base change map $R' \otimes^{\mathbf{L}}_R E_U \to E_{U'}$ is an isomorphism if $E$ has
quasi-coherent cohomology sheaves. -/
theorem isIso_derivedSectionsChartBaseChange_app (E : DerivedCategory X.Modules)
    (hE : ∀ n, ((DerivedCategory.homologyFunctor X.Modules n).obj E).IsQuasicoherent) :
    IsIso ((derivedSectionsChartBaseChange j j' a ha).app E) := by
  have := CommRingCat.isOpenImmersion_specMap_of_comp_eq j j' a ha
  have h1 := isIso_derivedGlobalSectionsBaseChange_app a
    ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E) fun n ↦
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
        ((DerivedCategoryB.mapDerivedCategoryHomologyIso
          (Scheme.Modules.restrictFunctor j) n).app E).symm
        (have := hE n; Scheme.Modules.isQuasicoherent_restrictFunctor j _)
  rw [derivedSectionsChartBaseChange_app]
  exact IsIso.comp_isIso' h1 (((derivedGlobalSectionsOver (𝟙 (Spec R'))).mapIso
    ((asIso (Functor.mapDerivedCategoryCompHom
      (restrictFunctorChartHom j j' a ha))).app E)).isIso_hom)

/-- The pasting of a transformation which commutes with the shifts and a square of morphisms to
shifted objects. -/
private lemma comp_map_eq {D D' M M' : Type*} [Category D] [Category D'] [Category M] [Category M']
    [HasShift D ℤ] [HasShift D' ℤ] [HasShift M ℤ] [HasShift M' ℤ]
    {Γ : D ⥤ M} {Γ' : D' ⥤ M'} {L : M ⥤ M'} {G : D ⥤ D'} [Γ.CommShift ℤ] [Γ'.CommShift ℤ]
    [L.CommShift ℤ] [G.CommShift ℤ] (β : Γ ⋙ L ⟶ G ⋙ Γ') [NatTrans.CommShift β ℤ] (q : ℤ)
    {K₁ K₂ : D} {N₁ N₂ : D'} {c : K₁ ⟶ K₂⟦q⟧} {c' : N₁ ⟶ N₂⟦q⟧} {d₁ : G.obj K₁ ⟶ N₁}
    {d₂ : G.obj K₂ ⟶ N₂} (h : G.map c ≫ (G.commShiftIso q).hom.app K₂ ≫ d₂⟦q⟧' = d₁ ≫ c') :
    (β.app K₁ ≫ Γ'.map d₁) ≫ Γ'.map c' ≫ (Γ'.commShiftIso q).hom.app N₂ =
      L.map (Γ.map c ≫ (Γ.commShiftIso q).hom.app K₂) ≫ (L.commShiftIso q).hom.app _ ≫
        (β.app K₂ ≫ Γ'.map d₂)⟦q⟧' := by
  have h1 := NatTrans.shift_app_comm β q K₂
  have h2 := β.naturality c
  have h3 := (Γ'.commShiftIso q).hom.naturality d₂
  simp only [Functor.commShiftIso_comp_hom_app, Functor.comp_map, Category.assoc] at h1 h2 h3
  simp only [Functor.map_comp, Category.assoc]
  rw [← Γ'.map_comp_assoc, ← h]
  simp only [Functor.map_comp, Category.assoc]
  rw [h3, ← reassoc_of% h2, ← reassoc_of% h1]

variable [IsLocallyNoetherian X] (E F : DerivedCategory X.Modules)
  (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
  (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)

/-- **Restriction of the sections of $\mathcal{E}xt^q(E, F)$ is base change.**  Let $X$ be a locally
Noetherian scheme, $U' = \operatorname{Spec}(R') \subseteq U = \operatorname{Spec}(R)$ affine open
subsets and $E, F \in D^b_{\mathrm{coh}}(X)$.  Let $\sigma \in \Gamma(U, \mathcal{E}xt^q(E, F))$
correspond to $u \colon E_U \to F_U[q]$ and its restriction to $U'$ to $u' \colon E_{U'} \to
F_{U'}[q]$ under `globalSectionsDerivedSheafExtLinearEquiv`.  Then $u'$ is $R'
\otimes^{\mathbf{L}}_R u$, through the base change maps $R' \otimes^{\mathbf{L}}_R E_U \to E_{U'}$
and $R' \otimes^{\mathbf{L}}_R F_U \to F_{U'}$. -/
theorem globalSectionsDerivedSheafExtLinearEquiv_restrict (q : ℤ)
    (σ : (sectionsChart j).obj (Stacks.SheafOfModules.derivedSheafExt X.sheaf E F q)) :
    (derivedSectionsChartBaseChange j j' a ha).app E ≫
        globalSectionsDerivedSheafExtLinearEquiv E F hE hF R' j' q
          (sectionsChartRestrict j j' a ha _ σ) =
      (totalDerivedExtensionScalars.{u, u, u} a.hom).functor.map
          (globalSectionsDerivedSheafExtLinearEquiv E F hE hF R j q σ) ≫
        ((totalDerivedExtensionScalars.{u, u, u} a.hom).functor.commShiftIso q).hom.app _ ≫
          ((derivedSectionsChartBaseChange j j' a ha).app F)⟦q⟧' := by
  have := CommRingCat.isOpenImmersion_specMap_of_comp_eq j j' a ha
  have h := globalSectionsDerivedSheafExtHomRestrictLinearEquiv_restrict E F j j' a ha q hE hF σ
  have h1 := comp_map_eq (derivedGlobalSectionsBaseChange a) q h
  rw [derivedSectionsChartBaseChange_app, derivedSectionsChartBaseChange_app,
    globalSectionsDerivedSheafExtLinearEquiv_apply, globalSectionsDerivedSheafExtLinearEquiv_apply]
  exact h1

end FourierMukai.CompleteIntersection
