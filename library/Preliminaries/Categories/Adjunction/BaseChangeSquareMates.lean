/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/BaseChangeSquareMates.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.Categories.Adjunction.ConjugateNaturality

/-!
# Transposes, pastings and conjugates of a base change map

Properties of the base change map `DCAG.CategoryTheory.BaseChange.map : Lg (Rf K) ⟶ Rf' (Lg' K)` of
a square of adjunctions: its transposes, its behaviour under pasting of squares, and conjugation of
the right adjoints. -/

@[expose] public section

open CategoryTheory

namespace DCAG.CategoryTheory

/-- For adjunctions `L ⊣ R` and `L' ⊣ R'` and `e : R' ≅ R`, the comparison of the left adjoints `L`
and `L'` of `R` has conjugate `e.hom`. -/
theorem conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom'
    {C : Type*} {D : Type*} [Category C] [Category D]
    {L L' : C ⥤ D} {R R' : D ⥤ C} (adj : L ⊣ R) (adj' : L' ⊣ R') (e : R' ≅ R) :
    conjugateEquiv adj' adj (Adjunction.leftAdjointUniq adj (adj'.ofNatIsoRight e)).hom =
      e.hom := by
  have h := conjugateEquiv_comp adj' adj adj'
    (Adjunction.leftAdjointUniq adj (adj'.ofNatIsoRight e)).hom
    (Adjunction.leftAdjointUniq (adj'.ofNatIsoRight e) adj).hom
  rw [conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom, Adjunction.leftAdjointUniq_trans,
    Adjunction.leftAdjointUniq_refl, conjugateEquiv_id] at h
  exact (Iso.comp_inv_eq_id e).1 h

/-- The inverse of the comparison of two left adjoints of one functor is the comparison taken
the other way round. -/
theorem leftAdjointUniq_inv {C : Type*} {D : Type*} [Category C] [Category D]
    {F F' : C ⥤ D} {G : D ⥤ C} (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G) :
    (Adjunction.leftAdjointUniq adj₁ adj₂).inv = (Adjunction.leftAdjointUniq adj₂ adj₁).hom := by
  ext x
  exact Adjunction.leftAdjointUniq_inv_app adj₁ adj₂ x

end DCAG.CategoryTheory

namespace DCAG.CategoryTheory.BaseChange

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ t

variable {A : Type u₁} {B : Type u₂} {A' : Type u₃} {B' : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} A'] [Category.{v₄} B']
  {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
  {Lg : A ⥤ A'} {Lg' : B ⥤ B'} {Lc : A ⥤ B'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)

/-- For `u : P ⟶ Rf K`, the transpose of `Lg u` followed by the base change map at `K` is the
comparison of the two composites of left adjoints followed by `Lg'` of the transpose of `u`. -/
theorem homEquiv_symm_map_comp_map {P : A} {K : B} (u : P ⟶ Rf.obj K) :
    (adjf'.homEquiv (Lg.obj P) (Lg'.obj K)).symm (Lg.map u ≫ map adjf adjf' eg ef K) =
      eg.hom.app P ≫ ef.inv.app P ≫ Lg'.map ((adjf.homEquiv P K).symm u) := by
  rw [Adjunction.homEquiv_naturality_left_symm, homEquiv_symm_map, Adjunction.homEquiv_counit,
    Functor.map_comp]
  have h1 := eg.hom.naturality u
  have h2 := ef.inv.naturality u
  simp only [Functor.comp_map] at h1 h2
  rw [← Category.assoc, ← Category.assoc, h1]
  simp only [Category.assoc]
  rw [← reassoc_of% h2]

/-- If the horizontal functors have right adjoints too, the base change map is the mate across the
horizontal adjunctions of the conjugate comparison of the two composites of right adjoints. -/
theorem twoSquare_eq_mateEquiv_symm_conjugateEquiv {Rg : A' ⥤ A} {Rg' : B' ⥤ B}
    (ag : Lg ⊣ Rg) (ag' : Lg' ⊣ Rg') :
    twoSquare adjf adjf' eg ef = (mateEquiv ag' ag).symm (TwoSquare.mk _ _ _ _
      (conjugateEquiv (adjf.comp ag') (ag.comp adjf') (pullbackComparison eg ef))) :=
  (mateEquiv ag' ag).eq_symm_apply.2 <| by
    ext K
    exact congrArg (fun t ↦ NatTrans.app t K)
      (iterated_mateEquiv_conjugateEquiv adjf adjf' ag ag' (pullbackComparison eg ef))

/-- Whether the base change map at `K` is invertible depends on `K` only up to isomorphism. -/
theorem isIso_map_iff_of_iso {K K' : B} (e : K ≅ K') :
    IsIso (map adjf adjf' eg ef K) ↔ IsIso (map adjf adjf' eg ef K') :=
  NatTrans.isIso_app_iff_of_iso (twoSquare adjf adjf' eg ef) e

/-- The base change map at `K` is invertible if the counit of `Lf ⊣ Rf` at `K` and the unit of
`Lf' ⊣ Rf'` at `Lg (Rf K)` are. -/
theorem isIso_map_of_isIso_counit_app (K : B) [IsIso (adjf.counit.app K)]
    [IsIso (adjf'.unit.app (Lg.obj (Rf.obj K)))] : IsIso (map adjf adjf' eg ef K) := by
  rw [map_eq, Adjunction.homEquiv_unit]
  infer_instance

section Pasting

universe v₅ v₆ u₅ u₆

variable {C : Type u₅} {C' : Type u₆} [Category.{v₅} C] [Category.{v₆} C']
  {L₁ : A ⥤ C} {R₁ : C ⥤ A} {L₃ : C ⥤ B} {R₃ : B ⥤ C} {L₂ : A' ⥤ C'} {R₂ : C' ⥤ A'}
  {L₄ : C' ⥤ B'} {R₄ : B' ⥤ C'} {H : C ⥤ C'} {Lc' : C ⥤ B'}

/-- The base change map of the pasting of two squares: at `K`, it is that of the first square at
`R₃ K` followed by `R₂` of that of the second square at `K`. -/
theorem map_comp_adjunction (a₁ : L₁ ⊣ R₁) (a₃ : L₃ ⊣ R₃) (a₂ : L₂ ⊣ R₂) (a₄ : L₄ ⊣ R₄)
    (eα : Lg ⋙ L₂ ≅ L₁ ⋙ H) (eg' : H ⋙ L₄ ≅ Lc') (ef' : L₃ ⋙ Lg' ≅ Lc') (K : B) :
    map (a₁.comp a₃) (a₂.comp a₄)
        ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eα L₄ ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L₁ (eg' ≪≫ ef'.symm) ≪≫
          (Functor.associator _ _ _).symm) (Iso.refl _) K =
      map a₁ a₂ eα (Iso.refl _) (R₃.obj K) ≫ R₂.map (map a₃ a₄ eg' ef' K) := by
  have h : pullbackComparison ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eα L₄ ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft L₁ (eg' ≪≫ ef'.symm) ≪≫
          (Functor.associator _ _ _).symm) (Iso.refl ((L₁ ⋙ L₃) ⋙ Lg')) =
      TwoSquare.vComp (pullbackComparison eα (Iso.refl _)) (pullbackComparison eg' ef') := by
    ext X
    simp [pullbackComparison, TwoSquare.vComp]
  simp only [map, twoSquare]
  rw [h, mateEquiv_hcomp]
  simp [TwoSquare.hComp]

end Pasting

/-! ### Pullback comparisons induced by comparisons of right adjoints -/

section Conjugate

variable {L₂ L₅ : A ⥤ B'} {R₂ R₅ : B' ⥤ A} {ι : Type t} {Lk : ι → (A ⥤ B')} {Rk : ι → (B' ⥤ A)}
  {Rg : A' ⥤ A} {Rg' : B' ⥤ B}

/-- Let the two composites of left adjoints be compared through left adjoints `L₂`, `L₅` and a
family `Lk`, by comparisons `pc`, `tc`, `pc'`, `tc'` of the right adjoints, and let `k₁ = k₂`. The
conjugate of the resulting comparison is the composite of the comparisons of right adjoints. -/
theorem conjugateEquiv_pullbackComparison_leftAdjointUniq (ag : Lg ⊣ Rg) (ag' : Lg' ⊣ Rg')
    (a₂ : L₂ ⊣ R₂) (a₅ : L₅ ⊣ R₅) (ak : ∀ k, Lk k ⊣ Rk k) {k₁ k₂ : ι} (hk : k₁ = k₂)
    (pc : R₂ ≅ Rf' ⋙ Rg) (tc : R₂ ≅ Rk k₂) (pc' : R₅ ≅ Rg' ⋙ Rf) (tc' : R₅ ≅ Rk k₁) :
    conjugateEquiv (adjf.comp ag') (ag.comp adjf')
        (pullbackComparison
          ((Adjunction.leftAdjointUniq (a₂.ofNatIsoRight pc) (ag.comp adjf')).symm ≪≫
            Adjunction.leftAdjointUniq a₂ ((ak k₂).ofNatIsoRight tc.symm))
          (((Adjunction.leftAdjointUniq (a₅.ofNatIsoRight pc') (adjf.comp ag')).symm ≪≫
            Adjunction.leftAdjointUniq a₅ ((ak k₁).ofNatIsoRight tc'.symm)) ≪≫
              eqToIso (congrArg Lk hk))) =
      pc'.inv ≫ tc'.hom ≫ eqToHom (congrArg Rk hk) ≫ tc.inv ≫ pc.hom := by
  subst hk
  have e5 := conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom a₅ pc' (adjf.comp ag')
  have e4 := conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom (ak k₁) tc'.symm a₅
  have e2 := conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom' a₂ (ak k₁) tc.symm
  have e1 := conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom' (ag.comp adjf') a₂ pc
  simp only [Iso.symm_inv, Iso.symm_hom] at e4 e2
  simp only [eqToHom_refl, Category.id_comp]
  rw [← e5, ← e4, ← e2, ← e1, conjugateEquiv_comp_assoc, conjugateEquiv_comp_assoc,
    conjugateEquiv_comp]
  congr 1
  simp only [pullbackComparison, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    eqToIso_refl, Iso.refl_inv, Category.id_comp, Category.assoc, leftAdjointUniq_inv]

/-- A component of a mate is invertible if that of the mate of the same 2-cell across two other
adjunctions is, where the right adjoints and the vertical functors are equal. -/
theorem isIso_mateEquiv_symm_app_of_eq {Mg : A ⥤ A'} {Sg : A' ⥤ A} {Mg' : B ⥤ B'}
    {Sg' : B' ⥤ B} {Tf : B ⥤ A} {Tf' : B' ⥤ A'} (ag : Lg ⊣ Rg) (bg : Mg ⊣ Sg) (ag' : Lg' ⊣ Rg')
    (bg' : Mg' ⊣ Sg') (hg : Rg = Sg) (hg' : Rg' = Sg') (hf : Rf = Tf) (hf' : Rf' = Tf')
    (θ : Rg' ⋙ Rf ⟶ Rf' ⋙ Rg) (θ' : Sg' ⋙ Tf ⟶ Tf' ⋙ Sg) (h₁ : Sg' ⋙ Tf = Rg' ⋙ Rf)
    (h₂ : Rf' ⋙ Rg = Tf' ⋙ Sg) (hθ : θ' = eqToHom h₁ ≫ θ ≫ eqToHom h₂) (K : B)
    (hK : IsIso (((mateEquiv bg' bg).symm (TwoSquare.mk _ _ _ _ θ')).app K)) :
    IsIso (((mateEquiv ag' ag).symm (TwoSquare.mk _ _ _ _ θ)).app K) := by
  subst hg hg' hf hf'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hθ
  subst hθ
  rw [mateEquiv_symm_congr_left ag' bg' ag, mateEquiv_symm_congr_right bg' bg ag]
  simp only [TwoSquare.whiskerLeft, TwoSquare.whiskerRight, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

/-- Let the comparisons of the two composites of left adjoints be induced by comparisons of right
adjoints, as in `conjugateEquiv_pullbackComparison_leftAdjointUniq`, and let `bg` and `bg'` be
adjunctions of the horizontal functors with equal right adjoints. The base change map at an object
is invertible if the mate across `bg` and `bg'` of the comparison `mc' ≫ mc⁻¹` is. -/
theorem isIso_map_of_isIso_mateEquiv_symm_app (ag : Lg ⊣ Rg) (ag' : Lg' ⊣ Rg')
    (a₂ : L₂ ⊣ R₂) (a₅ : L₅ ⊣ R₅) (ak : ∀ k, Lk k ⊣ Rk k) {k₁ k₂ : ι} (hk : k₁ = k₂)
    (pc : R₂ ≅ Rf' ⋙ Rg) (tc : R₂ ≅ Rk k₂) (pc' : R₅ ≅ Rg' ⋙ Rf) (tc' : R₅ ≅ Rk k₁)
    {Mg : A ⥤ A'} {Sg : A' ⥤ A} {Mg' : B ⥤ B'} {Sg' : B' ⥤ B} {Tf : B ⥤ A} {Tf' : B' ⥤ A'}
    {Nk : ι → (B' ⥤ A)} (bg : Mg ⊣ Sg) (bg' : Mg' ⊣ Sg') (hg : Rg = Sg) (hg' : Rg' = Sg')
    (hf : Rf = Tf) (hf' : Rf' = Tf') (hk' : ∀ k, Rk k = Nk k)
    (h₃ : Tf' ⋙ Sg = Rf' ⋙ Rg) (h₄ : Sg' ⋙ Tf = Rg' ⋙ Rf)
    (mc : Tf' ⋙ Sg ≅ Nk k₂) (mc' : Sg' ⋙ Tf ≅ Nk k₁)
    (hmc : mc = eqToIso h₃ ≪≫ pc.symm ≪≫ tc ≪≫ eqToIso (hk' k₂))
    (hmc' : mc' = eqToIso h₄ ≪≫ pc'.symm ≪≫ tc' ≪≫ eqToIso (hk' k₁))
    (β : Tf ⋙ Mg ⟶ Mg' ⋙ Tf')
    (hβ : β = ((mateEquiv bg' bg).symm
      (TwoSquare.mk _ _ _ _ (mc'.hom ≫ eqToHom (congrArg Nk hk) ≫ mc.inv))))
    (K : B) (hK : IsIso (β.app K)) :
    IsIso (map adjf adjf'
      ((Adjunction.leftAdjointUniq (a₂.ofNatIsoRight pc) (ag.comp adjf')).symm ≪≫
        Adjunction.leftAdjointUniq a₂ ((ak k₂).ofNatIsoRight tc.symm))
      (((Adjunction.leftAdjointUniq (a₅.ofNatIsoRight pc') (adjf.comp ag')).symm ≪≫
        Adjunction.leftAdjointUniq a₅ ((ak k₁).ofNatIsoRight tc'.symm)) ≪≫
          eqToIso (congrArg Lk hk)) K) := by
  rw [map, twoSquare_eq_mateEquiv_symm_conjugateEquiv _ _ _ _ ag ag',
    conjugateEquiv_pullbackComparison_leftAdjointUniq adjf adjf' ag ag' a₂ a₅ ak hk]
  subst hβ
  refine isIso_mateEquiv_symm_app_of_eq ag bg ag' bg' hg hg' hf hf' _ _ h₄ h₃.symm ?_ K hK
  subst hmc hmc' hk
  simp

end Conjugate

end DCAG.CategoryTheory.BaseChange

end
