/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/BaseChangeComparisonFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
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
public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.CohomologyOnSites.DerivedTensor.ProjectionFormula
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints

/-!
# The base change map of derived functors and that of the underlying functors

Let `p_f ⊣ q_f` and so on be the adjunctions of a commutative square of categories `H`, and
`L_f ⊣ R_f` and so on those of a commutative square of categories `D`, with functors `Q : H ⥤ D` and
comparisons `c : Q ⋙ L ⟶ p ⋙ Q` and `η : q ⋙ Q ⟶ Q ⋙ R` that are compatible with the counits. Then
the base change map `L_f(R_g(Q M)) ⟶ R_g'(L_f'(Q M))` is, between the comparisons, the image under
`Q` of the base change map `p_f(q_g M) ⟶ q_g'(p_f' M)`.

## Main results

* `DCAG.CategoryTheory.BaseChange.map_factorization`: the equation between the two base change maps
* `DCAG.CategoryTheory.BaseChange.isIso_map_of_factorization`: the derived base change map is an
  isomorphism if the underived one and the comparisons are -/

@[expose] public section

open CategoryTheory

namespace DCAG.CategoryTheory.BaseChange

open DCAG.AffineProjectionFormula

variable {HS HX HS' HX' DS DX DS' DX' : Type*}
  [Category HS] [Category HX] [Category HS'] [Category HX']
  [Category DS] [Category DX] [Category DS'] [Category DX']
  {pf : HS ⥤ HX} {pf' : HS' ⥤ HX'} {pg : HS ⥤ HS'} {pg' : HX ⥤ HX'}
  {qg : HS' ⥤ HS} {qg' : HX' ⥤ HX} {pc : HS ⥤ HX'}
  {Lf : DS ⥤ DX} {Lf' : DS' ⥤ DX'} {Lg : DS ⥤ DS'} {Lg' : DX ⥤ DX'}
  {Rg : DS' ⥤ DS} {Rg' : DX' ⥤ DX} {Lc : DS ⥤ DX'}
  (ag : pg ⊣ qg) (ag' : pg' ⊣ qg') (Ag : Lg ⊣ Rg) (Ag' : Lg' ⊣ Rg')
  (e₁ : pf ⋙ pg' ≅ pc) (e₂ : pg ⋙ pf' ≅ pc) (E₁ : Lf ⋙ Lg' ≅ Lc) (E₂ : Lg ⋙ Lf' ≅ Lc)
  {QS : HS ⥤ DS} {QX : HX ⥤ DX} {QS' : HS' ⥤ DS'} {QX' : HX' ⥤ DX'}
  (cf : QS ⋙ Lf ⟶ pf ⋙ QX) (cf' : QS' ⋙ Lf' ⟶ pf' ⋙ QX')
  (cg : QS ⋙ Lg ⟶ pg ⋙ QS') (cg' : QX ⋙ Lg' ⟶ pg' ⋙ QX')
  (ηg : qg ⋙ QS ⟶ QS' ⋙ Rg) (ηg' : qg' ⋙ QX ⟶ QX' ⋙ Rg')

/-- Transporting a compatibility `a.hom ≫ v = w ≫ F.map d.hom` along the inverse isomorphisms. -/
private theorem inv_comp_eq_of_hom_comp_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y : D} {A B : C} (a : X ≅ Y) (d : A ≅ B) {Z : D} {v : Y ⟶ F.obj B}
    {w₁ : X ⟶ Z} {w₂ : Z ⟶ F.obj A} (h : a.hom ≫ v = w₁ ≫ w₂ ≫ F.map d.hom) :
    a.inv ≫ w₁ ≫ w₂ = v ≫ F.map d.inv := by
  rw [← cancel_epi a.hom, Iso.hom_inv_id_assoc, ← Category.assoc, h]
  simp only [Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]

/-- The transpose, under `L_g' ⊣ R_g'`, of the derived base change map between the comparisons, in
terms of the comparisons `c_f`, `c_g'` and the counit of `g`. -/
private theorem map_comp_counit (M : HS')
    (hg : Lg.map (ηg.app M) ≫ Ag.counit.app (QS'.obj M) =
      cg.app (qg.obj M) ≫ QS'.map (ag.counit.app M))
    (hsq : ∀ K : HS, (squareCompositeIso E₂ E₁).hom.app (QS.obj K) ≫
        Lg'.map (cf.app K) ≫ cg'.app (pf.obj K) =
      Lf'.map (cg.app K) ≫ cf'.app (pg.obj K) ≫ QX'.map ((squareCompositeIso e₂ e₁).hom.app K)) :
    Lg'.map (Lf.map (ηg.app M)) ≫ (Lg'.map (map Ag Ag' E₁ E₂ (QS'.obj M)) ≫
        Ag'.counit.app (Lf'.obj (QS'.obj M))) ≫ cf'.app M =
      Lg'.map (cf.app (qg.obj M)) ≫ cg'.app (pf.obj (qg.obj M)) ≫
        QX'.map (e₁.hom.app (qg.obj M) ≫ e₂.inv.app (qg.obj M) ≫ pf'.map (ag.counit.app M)) := by
  have hB := homEquiv_symm_map Ag Ag' E₁ E₂ (QS'.obj M)
  rw [Adjunction.homEquiv_counit] at hB
  have hcf' : Lf'.map (QS'.map (ag.counit.app M)) ≫ cf'.app M =
      cf'.app (pg.obj (qg.obj M)) ≫ QX'.map (pf'.map (ag.counit.app M)) :=
    cf'.naturality (ag.counit.app M)
  have hSq := (squareCompositeIso E₂ E₁).inv.naturality (ηg.app M)
  simp only [Functor.comp_map, Functor.comp_obj, squareCompositeIso_inv_app,
    Category.assoc] at hSq
  have hsq' := inv_comp_eq_of_hom_comp_eq QX'
    ((squareCompositeIso E₂ E₁).app (QS.obj (qg.obj M))) ((squareCompositeIso e₂ e₁).app (qg.obj M))
    (hsq (qg.obj M))
  simp only [Iso.app_inv, squareCompositeIso_inv_app, Category.assoc] at hsq'
  rw [hB]
  simp only [Category.assoc]
  rw [reassoc_of% hSq, ← Lf'.map_comp_assoc, hg, Functor.map_comp, Category.assoc, hcf']
  rw [reassoc_of% hsq']
  simp only [Functor.map_comp, Category.assoc]

/-- Suppose that the comparisons are compatible with the counits of `g` and `g'` and with the
isomorphisms between the composites around the square. Then `L_f` of `η_g`, followed by the derived
base change map and by `R_g'` of `c_f'`, is `c_f` followed by `Q` of the underived base change map
and by `η_g'`. -/
theorem map_factorization (M : HS')
    (hg : ∀ K : HS', Lg.map (ηg.app K) ≫ Ag.counit.app (QS'.obj K) =
      cg.app (qg.obj K) ≫ QS'.map (ag.counit.app K))
    (hg' : ∀ K : HX', Lg'.map (ηg'.app K) ≫ Ag'.counit.app (QX'.obj K) =
      cg'.app (qg'.obj K) ≫ QX'.map (ag'.counit.app K))
    (hsq : ∀ K : HS, (squareCompositeIso E₂ E₁).hom.app (QS.obj K) ≫
        Lg'.map (cf.app K) ≫ cg'.app (pf.obj K) =
      Lf'.map (cg.app K) ≫ cf'.app (pg.obj K) ≫ QX'.map ((squareCompositeIso e₂ e₁).hom.app K)) :
    Lf.map (ηg.app M) ≫ map Ag Ag' E₁ E₂ (QS'.obj M) ≫ Rg'.map (cf'.app M) =
      cf.app (qg.obj M) ≫ QX.map (map ag ag' e₁ e₂ M) ≫ ηg'.app (pf'.obj M) := by
  apply (Ag'.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have hb := homEquiv_symm_map ag ag' e₁ e₂ M
  rw [Adjunction.homEquiv_counit] at hb
  have hcn : Lg'.map (QX.map (map ag ag' e₁ e₂ M)) ≫ cg'.app _ =
      cg'.app _ ≫ QX'.map (pg'.map (map ag ag' e₁ e₂ M)) := cg'.naturality _
  have hε : Lg'.map (Rg'.map (cf'.app M)) ≫ Ag'.counit.app _ = Ag'.counit.app _ ≫ cf'.app M :=
    Ag'.counit.naturality (cf'.app M)
  have h := map_comp_counit ag Ag Ag' e₁ e₂ E₁ E₂ cf cf' cg cg' ηg M (hg M) hsq
  rw [← hb, Functor.map_comp, ← reassoc_of% hcn, ← hg' (pf'.obj M)] at h
  rw [hε]
  simp only [Category.assoc] at h
  exact h

/-- Under the hypotheses of `map_factorization`, if the underived base change map at `M` and the
comparisons `η_g` at `M`, `c_f'` at `M`, `c_f` at `q_g M` and `η_g'` at `p_f' M` are isomorphisms,
then so is the derived base change map at `Q M`. -/
theorem isIso_map_of_factorization (M : HS')
    (hg : ∀ K : HS', Lg.map (ηg.app K) ≫ Ag.counit.app (QS'.obj K) =
      cg.app (qg.obj K) ≫ QS'.map (ag.counit.app K))
    (hg' : ∀ K : HX', Lg'.map (ηg'.app K) ≫ Ag'.counit.app (QX'.obj K) =
      cg'.app (qg'.obj K) ≫ QX'.map (ag'.counit.app K))
    (hsq : ∀ K : HS, (squareCompositeIso E₂ E₁).hom.app (QS.obj K) ≫
        Lg'.map (cf.app K) ≫ cg'.app (pf.obj K) =
      Lf'.map (cg.app K) ≫ cf'.app (pg.obj K) ≫ QX'.map ((squareCompositeIso e₂ e₁).hom.app K))
    [IsIso (ηg.app M)] [IsIso (cf'.app M)] [IsIso (cf.app (qg.obj M))]
    [IsIso (ηg'.app (pf'.obj M))] [IsIso (map ag ag' e₁ e₂ M)] :
    IsIso (map Ag Ag' E₁ E₂ (QS'.obj M)) := by
  have h := map_factorization ag ag' Ag Ag' e₁ e₂ E₁ E₂ cf cf' cg cg' ηg ηg' M hg hg' hsq
  have : IsIso (Lf.map (ηg.app M) ≫ map Ag Ag' E₁ E₂ (QS'.obj M) ≫ Rg'.map (cf'.app M)) := by
    rw [h]; infer_instance
  have : IsIso (map Ag Ag' E₁ E₂ (QS'.obj M) ≫ Rg'.map (cf'.app M)) :=
    IsIso.of_isIso_comp_left (Lf.map (ηg.app M)) _
  exact IsIso.of_isIso_comp_right _ (Rg'.map (cf'.app M))

/-- If two identifications `C₁` and `C₂` of the composites around the square are each compatible
with a comparison `c` (`h₁`, `h₂`), then `squareCompositeIso C₂ C₁` is compatible with the
comparisons around the square. -/
theorem squareCompositeIso_comparison {L : DS ⥤ DX'} {p : HS ⥤ HX'}
    (C₁ : Lf ⋙ Lg' ≅ L) (C₂ : Lg ⋙ Lf' ≅ L) (D₁ : pf ⋙ pg' ≅ p) (D₂ : pg ⋙ pf' ≅ p)
    (c : QS ⋙ L ⟶ p ⋙ QX') (K : HS)
    (h₁ : C₁.hom.app (QS.obj K) ≫ c.app K =
      Lg'.map (cf.app K) ≫ cg'.app (pf.obj K) ≫ QX'.map (D₁.hom.app K))
    (h₂ : C₂.hom.app (QS.obj K) ≫ c.app K =
      Lf'.map (cg.app K) ≫ cf'.app (pg.obj K) ≫ QX'.map (D₂.hom.app K)) :
    (squareCompositeIso C₂ C₁).hom.app (QS.obj K) ≫ Lg'.map (cf.app K) ≫ cg'.app (pf.obj K) =
      Lf'.map (cg.app K) ≫ cf'.app (pg.obj K) ≫
        QX'.map ((squareCompositeIso D₂ D₁).hom.app K) := by
  have k₁ : C₁.inv.app (QS.obj K) ≫ Lg'.map (cf.app K) ≫ cg'.app (pf.obj K) =
      c.app K ≫ QX'.map (D₁.inv.app K) := by
    exact inv_comp_eq_of_hom_comp_eq QX' (C₁.app (QS.obj K)) (D₁.app K)
      h₁
  simp only [squareCompositeIso_hom_app, Category.assoc, Functor.map_comp]
  rw [k₁, reassoc_of% h₂]

/-- Compatibility of an identification with comparisons survives composing with a transport
compatible with the comparisons. -/
theorem comparison_trans {L₀ L : DS ⥤ DX'} {p₀ p : HS ⥤ HX'} (C₀ : Lf ⋙ Lg' ≅ L₀) (T : L₀ ≅ L)
    (D₀ : pf ⋙ pg' ≅ p₀) (t : p₀ ≅ p) (c₀ : QS ⋙ L₀ ⟶ p₀ ⋙ QX') (c : QS ⋙ L ⟶ p ⋙ QX') (K : HS)
    (h₀ : C₀.hom.app (QS.obj K) ≫ c₀.app K =
      Lg'.map (cf.app K) ≫ cg'.app (pf.obj K) ≫ QX'.map (D₀.hom.app K))
    (hT : T.hom.app (QS.obj K) ≫ c.app K = c₀.app K ≫ QX'.map (t.hom.app K)) :
    (C₀ ≪≫ T).hom.app (QS.obj K) ≫ c.app K =
      Lg'.map (cf.app K) ≫ cg'.app (pf.obj K) ≫ QX'.map ((D₀ ≪≫ t).hom.app K) := by
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc, Functor.map_comp]
  rw [hT, reassoc_of% h₀]

/-- The form of `isIso_map_of_factorization` in which each isomorphism between the composites around
the square is compatible with a comparison `c` for `Lc`. -/
theorem isIso_map_of_factorization_of_comparison (M : HS')
    (hg : ∀ K : HS', Lg.map (ηg.app K) ≫ Ag.counit.app (QS'.obj K) =
      cg.app (qg.obj K) ≫ QS'.map (ag.counit.app K))
    (hg' : ∀ K : HX', Lg'.map (ηg'.app K) ≫ Ag'.counit.app (QX'.obj K) =
      cg'.app (qg'.obj K) ≫ QX'.map (ag'.counit.app K))
    (c : QS ⋙ Lc ⟶ pc ⋙ QX')
    (h₁ : ∀ K : HS, E₁.hom.app (QS.obj K) ≫ c.app K =
      Lg'.map (cf.app K) ≫ cg'.app (pf.obj K) ≫ QX'.map (e₁.hom.app K))
    (h₂ : ∀ K : HS, E₂.hom.app (QS.obj K) ≫ c.app K =
      Lf'.map (cg.app K) ≫ cf'.app (pg.obj K) ≫ QX'.map (e₂.hom.app K))
    [IsIso (ηg.app M)] [IsIso (cf'.app M)] [IsIso (cf.app (qg.obj M))]
    [IsIso (ηg'.app (pf'.obj M))] [IsIso (map ag ag' e₁ e₂ M)] :
    IsIso (map Ag Ag' E₁ E₂ (QS'.obj M)) :=
  isIso_map_of_factorization ag ag' Ag Ag' e₁ e₂ E₁ E₂ cf cf' cg cg' ηg ηg' M hg hg'
    (fun K ↦ squareCompositeIso_comparison cf cf' cg cg' E₁ E₂ e₁ e₂ c K (h₁ K) (h₂ K))

/-- The base change map depends on the identifications of the two composites only through the
comparison `eg.hom ≫ ef.inv` of the composites. -/
theorem map_eq_of_hom_comp_inv_eq {A B A' B' : Type*} [Category A] [Category B] [Category A']
    [Category B'] {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
    {Lg : A ⥤ A'} {Lg' : B ⥤ B'} {Lc Lc' : A ⥤ B'}
    (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
    (eg' : Lg ⋙ Lf' ≅ Lc') (ef' : Lf ⋙ Lg' ≅ Lc') (h : eg.hom ≫ ef.inv = eg'.hom ≫ ef'.inv)
    (K : B) : map adjf adjf' eg ef K = map adjf adjf' eg' ef' K := by
  simp only [map, twoSquare, pullbackComparison, h]

end DCAG.CategoryTheory.BaseChange
