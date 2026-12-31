/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RHom/BaseChange/ModelRestrictScalars.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomComplexChangeOfRings
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ScalarTransport
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorToTotalComplex

/-!
# Change of rings for derived Hom

`RHom_R(K, M|_R) ≅ RHom_A(F K, M)|_R` for a homomorphism `R →+* A` of commutative rings and a left
derived functor `F` of extension of scalars, first for rings and modules in one universe.

## Main definitions

* `DCAG.DerivedHom.BaseChange.derivedHomChangeOfRingsModelIso`: the isomorphism on a K-flat and a
  K-injective complex.
* `DCAG.DerivedHom.BaseChange.modelRestrictScalarsNatIso`: the isomorphism in one universe.
* `DCAG.DerivedHom.BaseChange.derivedHomRestrictScalarsNatIso`: the isomorphism.

## References

* [Stacks Project, Tag 0E1V](https://stacks.math.columbia.edu/tag/0E1V)
* [Stacks Project, Tag 0E1W](https://stacks.math.columbia.edu/tag/0E1W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CochainComplex HomComplex DCAG.HomComplex.TensorHomMap
open DerivedCategory (Q_map_surjective_of_isKInjective)
open DCAG.DerivedHom.Construction (postcomp_quasiIso_of_homotopyEquivalence)

universe u uR uA uM

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.DerivedHom.BaseChange

section NatIso

variable {C D : Type*} [Category* C] [Category* D] (S T : C ⥤ D)

private def natIsoOfModels {M : C → C} (m : ∀ X, X ≅ M X) (e : ∀ X, S.obj (M X) ≅ T.obj (M X))
    (h : ∀ X Y (g : M X ⟶ M Y), S.map g ≫ (e Y).hom = (e X).hom ≫ T.map g) : S ≅ T :=
  NatIso.ofComponents (fun X ↦ S.mapIso (m X) ≪≫ e X ≪≫ (T.mapIso (m X)).symm) fun {X Y} g ↦ by
    have h := h X Y ((m X).inv ≫ g ≫ (m Y).hom)
    rw [← cancel_epi (S.map (m X).inv), ← cancel_mono (T.map (m Y).hom)]
    simpa [← Functor.map_comp, ← Functor.map_comp_assoc] using h

private lemma natIsoOfModels_hom_app {M : C → C} (m : ∀ X, X ≅ M X)
    (e : ∀ X, S.obj (M X) ≅ T.obj (M X))
    (h : ∀ X Y (g : M X ⟶ M Y), S.map g ≫ (e Y).hom = (e X).hom ≫ T.map g) (Z : C)
    (e' : S.obj Z ⟶ T.obj Z) (h' : ∀ g : Z ⟶ M Z, S.map g ≫ (e Z).hom = e' ≫ T.map g) :
    (natIsoOfModels S T m e h).hom.app Z = e' := by
  rw [← cancel_mono (T.map (m Z).hom), ← h']
  simp [natIsoOfModels, ← Functor.map_comp]

end NatIso

section Models

variable {R : Type u} [CommRing R]

/-- For `X ≅ Q K` and `Y ≅ Q I` with `I` K-injective, derived internal Hom of `X` and `Y` is the
Hom complex of `K` and `I`. -/
def homModelIso {X Y : DerivedCategory (ModuleCat.{u} R)}
    (K I : CochainComplex (ModuleCat.{u} R) ℤ) [I.IsKInjective] (eK : X ≅ DerivedCategory.Q.obj K)
    (eI : Y ≅ DerivedCategory.Q.obj I) :
    (DerivedInternalHom.Model.hom R).obj (Opposite.op X, Y) ≅
      DerivedCategory.Q.obj (HomComplexR R K I) :=
  (DerivedInternalHom.Model.hom R).mapIso (eK.symm.op.prod eI) ≪≫
    ScalarTransportedInternalHom.Model.homComplexIso K I

/-- `homModelIso` is natural in the two complexes. -/
theorem homModelIso_naturality {X X' Y Y' : DerivedCategory (ModuleCat.{u} R)}
    {K K' I I' : CochainComplex (ModuleCat.{u} R) ℤ} [I.IsKInjective] [I'.IsKInjective]
    (eK : X ≅ DerivedCategory.Q.obj K) (eK' : X' ≅ DerivedCategory.Q.obj K')
    (eI : Y ≅ DerivedCategory.Q.obj I) (eI' : Y' ≅ DerivedCategory.Q.obj I')
    (a : K' ⟶ K) (b : I ⟶ I') (g : X' ⟶ X) (h : Y ⟶ Y')
    (hg : g ≫ eK.hom = eK'.hom ≫ DerivedCategory.Q.map a)
    (hh : h ≫ eI'.hom = eI.hom ≫ DerivedCategory.Q.map b) :
    (DerivedInternalHom.Model.hom R).map ((g.op, h) : (Opposite.op X, Y) ⟶ (Opposite.op X', Y')) ≫
        (homModelIso K' I' eK' eI').hom =
      (homModelIso K I eK eI).hom ≫ DerivedCategory.Q.map
        ((Model.homComplexFunctor R).map
          ((a.op, b) : (Opposite.op K, I) ⟶ (Opposite.op K', I'))) := by
  have hg' : eK'.inv ≫ g = DerivedCategory.Q.map a ≫ eK.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hg, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hp : ((g.op, h) : (Opposite.op X, Y) ⟶ (Opposite.op X', Y')) ≫
      (eK'.symm.op.prod eI').hom =
        (eK.symm.op.prod eI).hom ≫ ((DerivedCategory.Q.map a).op, DerivedCategory.Q.map b) :=
    Prod.ext (congrArg Quiver.Hom.op hg') hh
  have hn : _ ≫ ((DerivedInternalHom.Model.adjunction R).homIso K' I').hom = _ :=
    (DerivedInternalHom.Model.adjunction R).homIso_naturality a b
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (((DerivedInternalHom.Model.hom R).map_comp _ _).symm.trans
    ((congrArg _ hp).trans ((DerivedInternalHom.Model.hom R).map_comp _ _)))).trans ?_
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) hn).trans (Category.assoc
    ((DerivedInternalHom.Model.hom R).map (eK.symm.op.prod eI).hom)
    ((DerivedInternalHom.Model.adjunction R).homIso K I).hom
    (DerivedCategory.Q.map (precomp R K' K I a ≫ postcomp R K' I I' b))).symm

private theorem homModelIso_map {X X' Y Y' : DerivedCategory (ModuleCat.{u} R)}
    {K K' I I' : CochainComplex (ModuleCat.{u} R) ℤ} [I.IsKInjective] [I'.IsKInjective]
    (eK : X ≅ DerivedCategory.Q.obj K) (eK' : X' ≅ DerivedCategory.Q.obj K')
    (eI : Y ≅ DerivedCategory.Q.obj I) (eI' : Y' ≅ DerivedCategory.Q.obj I')
    (a : K' ⟶ K) (b : I ⟶ I') (g : X' ⟶ X) (h : Y ⟶ Y')
    (hg : g ≫ eK.hom = eK'.hom ≫ DerivedCategory.Q.map a)
    (hh : h ≫ eI'.hom = eI.hom ≫ DerivedCategory.Q.map b) :
    (DerivedInternalHom.Model.hom R).map ((g.op, h) : (Opposite.op X, Y) ⟶ (Opposite.op X', Y')) ≫
        (homModelIso K' I' eK' eI').hom =
      (homModelIso K I eK eI).hom ≫ DerivedCategory.Q.map (map _ _ _ _ a b) :=
  (homModelIso_naturality eK eK' eI eI' a b g h hg hh).trans
    congr(_ ≫ DerivedCategory.Q.map $(precomp_postcomp K K' I I' a b))

/-- Maps into a K-injective complex that agree in the derived category induce the same map on Hom
complexes there. -/
theorem Q_map_postcomp_eq_of_isKInjective (K : CochainComplex (ModuleCat.{u} R) ℤ)
    {L I : CochainComplex (ModuleCat.{u} R) ℤ} [I.IsKInjective] {b c : L ⟶ I}
    (h : DerivedCategory.Q.map b = DerivedCategory.Q.map c) :
    DerivedCategory.Q.map (postcomp R K L I b) = DerivedCategory.Q.map (postcomp R K L I c) := by
  let W := HomologicalComplex.homotopyEquivalences (ModuleCat.{u} R) (.up ℤ)
  let G : CochainComplex (ModuleCat.{u} R) ℤ ⥤ DerivedCategory (ModuleCat.{u} R) :=
    { obj L := DerivedCategory.Q.obj (HomComplexR R K L)
      map b := DerivedCategory.Q.map (postcomp R K _ _ b)
      map_id L := by rw [postcomp_id, CategoryTheory.Functor.map_id]
      map_comp b c := by rw [postcomp_comp, Functor.map_comp] }
  have hG : W.IsInvertedBy G := fun _ _ b hb ↦ by
    have := postcomp_quasiIso_of_homotopyEquivalence (K := K) b hb
    exact inferInstanceAs (IsIso (DerivedCategory.Q.map (postcomp R K _ _ b)))
  let e := Localization.Lifting.iso (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)) W G
    (Localization.lift G hG (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)))
  refine (cancel_epi (e.hom.app L)).1 ((e.hom.naturality b).symm.trans <|
    Eq.trans ?_ (e.hom.naturality c))
  exact congr((Localization.lift G hG _).map $(quotient_map_eq_of_Q_map_eq h) ≫ _)

end Models

section ChangeOfRings

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

private theorem Q_map_homComplexChangeOfRingsMap_eq'
    {K : CochainComplex (ModuleCat.{u} R) ℤ} {J : CochainComplex (ModuleCat.{u} A) ℤ}
    {I : CochainComplex (ModuleCat.{u} R) ℤ} [I.IsKInjective]
    {q q' : (restrictScalarsLarge f).obj J ⟶ I}
    (h : DerivedCategory.Q.map q = DerivedCategory.Q.map q') :
    DerivedCategory.Q.map (homComplexChangeOfRingsMap f K J I q) =
      DerivedCategory.Q.map (homComplexChangeOfRingsMap f K J I q') := by
  rw [homComplexChangeOfRingsMap_eq_comp_postcomp f K J I q,
    homComplexChangeOfRingsMap_eq_comp_postcomp f K J I q', Functor.map_comp, Functor.map_comp,
    Q_map_postcomp_eq_of_isKInjective K h]

private theorem Q_map_homComplexChangeOfRingsMap_naturality
    {K K' : CochainComplex (ModuleCat.{u} R) ℤ} {J J' : CochainComplex (ModuleCat.{u} A) ℤ}
    {I I' : CochainComplex (ModuleCat.{u} R) ℤ} [I'.IsKInjective]
    (q : (restrictScalarsLarge f).obj J ⟶ I) (q' : (restrictScalarsLarge f).obj J' ⟶ I')
    (a : K' ⟶ K) (b : J ⟶ J') (c : I ⟶ I')
    (h : DerivedCategory.Q.map ((restrictScalarsLarge f).map b) ≫ DerivedCategory.Q.map q' =
      DerivedCategory.Q.map q ≫ DerivedCategory.Q.map c) :
    DerivedCategory.Q.map
          ((restrictScalarsLarge f).map (map _ _ _ _ ((extendScalarsLarge f).map a) b)) ≫
        DerivedCategory.Q.map (homComplexChangeOfRingsMap f K' J' I' q') =
      DerivedCategory.Q.map (homComplexChangeOfRingsMap f K J I q) ≫
        DerivedCategory.Q.map (map _ _ _ _ a c) := by
  have h₁ := homComplexChangeOfRingsMap_naturality f ((restrictScalarsLarge f).map b ≫ q') q' a b
    (𝟙 I') (Category.comp_id _).symm
  have h₂ := homComplexChangeOfRingsMap_naturality f q (q ≫ c) a (𝟙 J) c
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp])
  have h₃ := homComplexChangeOfRingsMap_naturality f (q ≫ c) (q ≫ c) a (𝟙 J) (𝟙 I')
    (by rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
  have h₄ := Q_map_homComplexChangeOfRingsMap_eq' f (K := K)
    (q := (restrictScalarsLarge f).map b ≫ q') (q' := q ≫ c)
    ((Functor.map_comp _ _ _).trans (h.trans (Functor.map_comp _ _ _).symm))
  rw [← Functor.map_comp, h₁, ← Functor.map_comp, ← h₂, h₃, Functor.map_comp, Functor.map_comp, h₄]

variable (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A))
  (α : DerivedCategory.Q ⋙ F ⟶ extendScalarsLarge.{u, u, u} f ⋙ DerivedCategory.Q)
  [F.IsLeftDerivedFunctor α (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))]

/-- The change-of-rings isomorphism `RHom_R(K, J|_R) ≅ RHom_A(F(K), J)|_R` for `K` K-flat, `J`
K-injective and a K-injective resolution `q : J|_R ⟶ I`. -/
def derivedHomChangeOfRingsModelIso
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (J : CochainComplex (ModuleCat.{u} A) ℤ)
    (I : CochainComplex (ModuleCat.{u} R) ℤ) (q : (restrictScalarsLarge.{u, u, u} f).obj J ⟶ I)
    [J.IsKInjective] [I.IsKInjective] [QuasiIso q] (hK : K.KFlat) :
    (DerivedInternalHom.Model.hom R).obj
        (Opposite.op (DerivedCategory.Q.obj K),
          (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory.obj
            (DerivedCategory.Q.obj J)) ≅
      (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory.obj
        ((DerivedInternalHom.Model.hom A).obj
          (Opposite.op (F.obj (DerivedCategory.Q.obj K)), DerivedCategory.Q.obj J)) := by
  let U := (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory
  let β := (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryFactors
  have : IsIso (α.app K) :=
    DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{u, u, u} f F α K hK
  have := quasiIso_homComplexChangeOfRingsMap_of_kFlat.{u, u, u} f K J I q F α hK
  let eq : DerivedCategory.Q.obj ((restrictScalarsLarge.{u, u, u} f).obj J) ≅
      DerivedCategory.Q.obj I := asIso (DerivedCategory.Q.map q)
  let eR := homModelIso K I (Iso.refl _) (β.app J ≪≫ eq)
  let eA := homModelIso ((extendScalarsLarge.{u, u, u} f).obj K) J (asIso (α.app K)) (Iso.refl _)
  exact eR ≪≫ (asIso (DerivedCategory.Q.map (homComplexChangeOfRingsMap.{u, u, u} f K J I q))).symm
    ≪≫ (β.app (HomComplexR A ((extendScalarsLarge.{u, u, u} f).obj K) J)).symm ≪≫ (U.mapIso eA).symm

/-- The functor `(X, Y) ↦ RHom_R(X, Y|_R)` on `D(R)ᵒᵖ × D(A)`.  It is an abbreviation so that it
is applied to objects and maps by reduction. -/
abbrev homRestrictSource :=
  (Functor.id (DerivedCategory (ModuleCat.{u} R))ᵒᵖ).prod
    (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory ⋙ DerivedInternalHom.Model.hom R

/-- The functor `(X, Y) ↦ RHom_A(F X, Y)|_R` on `D(R)ᵒᵖ × D(A)`.  It is an abbreviation so that it
is applied to objects and maps by reduction. -/
abbrev homRestrictTarget :=
  F.op.prod (Functor.id (DerivedCategory (ModuleCat.{u} A))) ⋙
    DerivedInternalHom.Model.hom A ⋙ (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory

private lemma comp_iso_naturality {C : Type*} [Category* C]
    {X₁ X₂ X₃ X₄ X₅ Y₁ Y₂ Y₃ Y₄ Y₅ : C} (e₁ : X₁ ≅ X₂) (e₁' : Y₁ ≅ Y₂) (e₂ : X₃ ≅ X₂)
    (e₂' : Y₃ ≅ Y₂) (e₃ : X₄ ≅ X₃) (e₃' : Y₄ ≅ Y₃) (e₄ : X₅ ≅ X₄) (e₄' : Y₅ ≅ Y₄)
    {g₁ : X₁ ⟶ Y₁} {g₂ : X₂ ⟶ Y₂} {g₃ : X₃ ⟶ Y₃} {g₄ : X₄ ⟶ Y₄} {g₅ : X₅ ⟶ Y₅}
    (h₁ : g₁ ≫ e₁'.hom = e₁.hom ≫ g₂) (h₂ : g₃ ≫ e₂'.hom = e₂.hom ≫ g₂)
    (h₃ : g₄ ≫ e₃'.hom = e₃.hom ≫ g₃) (h₄ : g₅ ≫ e₄'.hom = e₄.hom ≫ g₄) :
    g₁ ≫ (e₁' ≪≫ e₂'.symm ≪≫ e₃'.symm ≪≫ e₄'.symm).hom =
      (e₁ ≪≫ e₂.symm ≪≫ e₃.symm ≪≫ e₄.symm).hom ≫ g₅ := by
  rw [← Iso.eq_comp_inv] at h₂ h₃ h₄
  simp [reassoc_of% h₁, h₂, h₃, h₄]

private theorem modelIso_naturality_Q
    {K K' : CochainComplex (ModuleCat.{u} R) ℤ} {J J' : CochainComplex (ModuleCat.{u} A) ℤ}
    {I I' : CochainComplex (ModuleCat.{u} R) ℤ}
    [J.IsKInjective] [J'.IsKInjective] [I.IsKInjective] [I'.IsKInjective]
    (q : (restrictScalarsLarge f).obj J ⟶ I) (q' : (restrictScalarsLarge f).obj J' ⟶ I')
    [QuasiIso q] [QuasiIso q'] (hK : K.KFlat) (hK' : K'.KFlat) (a : K' ⟶ K) (b : J ⟶ J') :
    (homRestrictSource f).map (((DerivedCategory.Q.map a).op, DerivedCategory.Q.map b) :
          (Opposite.op (DerivedCategory.Q.obj K), DerivedCategory.Q.obj J) ⟶
            (Opposite.op (DerivedCategory.Q.obj K'), DerivedCategory.Q.obj J')) ≫
        (derivedHomChangeOfRingsModelIso f F α K' J' I' q' hK').hom =
      (derivedHomChangeOfRingsModelIso f F α K J I q hK).hom ≫
        (homRestrictTarget f F).map (((DerivedCategory.Q.map a).op, DerivedCategory.Q.map b) :
          (Opposite.op (DerivedCategory.Q.obj K), DerivedCategory.Q.obj J) ⟶
            (Opposite.op (DerivedCategory.Q.obj K'), DerivedCategory.Q.obj J')) := by
  obtain ⟨c, hc⟩ := Q_map_surjective_of_isKInjective I I' (inv (DerivedCategory.Q.map q) ≫
    DerivedCategory.Q.map ((restrictScalarsLarge f).map b) ≫ DerivedCategory.Q.map q')
  have hc : DerivedCategory.Q.map ((restrictScalarsLarge f).map b) ≫ DerivedCategory.Q.map q' =
      DerivedCategory.Q.map q ≫ DerivedCategory.Q.map c := by rw [hc, IsIso.hom_inv_id_assoc]
  let U := (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory
  let β := (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryFactors
  have := DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{u, u, u} f F α K hK
  have := DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{u, u, u} f F α K' hK'
  have := quasiIso_homComplexChangeOfRingsMap_of_kFlat.{u, u, u} f K J I q F α hK
  have := quasiIso_homComplexChangeOfRingsMap_of_kFlat.{u, u, u} f K' J' I' q' F α hK'
  let eq : DerivedCategory.Q.obj ((restrictScalarsLarge f).obj J) ≅ DerivedCategory.Q.obj I :=
    asIso (DerivedCategory.Q.map q)
  let eq' : DerivedCategory.Q.obj ((restrictScalarsLarge f).obj J') ≅ DerivedCategory.Q.obj I' :=
    asIso (DerivedCategory.Q.map q')
  have hr := homModelIso_map (Iso.refl _) (Iso.refl _) (β.app J ≪≫ eq) (β.app J' ≪≫ eq')
    a c (DerivedCategory.Q.map a) (U.map (DerivedCategory.Q.map b)) (by simp) (by
      have h := β.hom.naturality b
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans (Category.assoc _ _ _).symm))
  have ht := homModelIso_map (asIso (α.app K)) (asIso (α.app K')) (Iso.refl _) (Iso.refl _)
    ((extendScalarsLarge f).map a) b (F.map (DerivedCategory.Q.map a)) (DerivedCategory.Q.map b)
    (α.naturality a) (by simp)
  have hn := Q_map_homComplexChangeOfRingsMap_naturality f q q' a b c hc
  have hβ := β.hom.naturality (map _ _ _ _ ((extendScalarsLarge f).map a) b)
  exact comp_iso_naturality _ _
    (asIso (DerivedCategory.Q.map (homComplexChangeOfRingsMap f K J I q)))
    (asIso (DerivedCategory.Q.map (homComplexChangeOfRingsMap f K' J' I' q'))) (β.app _) (β.app _)
    (U.mapIso (homModelIso _ J (asIso (α.app K)) (Iso.refl _)))
    (U.mapIso (homModelIso _ J' (asIso (α.app K')) (Iso.refl _))) hr hn hβ
    ((U.map_comp _ _).symm.trans ((congrArg U.map ht).trans (U.map_comp _ _)))

/-- The change-of-rings isomorphism on models is natural for all maps in the derived categories. -/
private theorem modelIso_naturality
    {K K' : CochainComplex (ModuleCat.{u} R) ℤ} {J J' : CochainComplex (ModuleCat.{u} A) ℤ}
    {I I' : CochainComplex (ModuleCat.{u} R) ℤ}
    [J.IsKInjective] [J'.IsKInjective] [I.IsKInjective] [I'.IsKInjective]
    (q : (restrictScalarsLarge f).obj J ⟶ I) (q' : (restrictScalarsLarge f).obj J' ⟶ I')
    [QuasiIso q] [QuasiIso q'] (hK : K.KFlat) (hK' : K'.KFlat)
    (g : (Opposite.op (DerivedCategory.Q.obj K), DerivedCategory.Q.obj J) ⟶
      (Opposite.op (DerivedCategory.Q.obj K'), DerivedCategory.Q.obj J')) :
    (homRestrictSource f).map g ≫ (derivedHomChangeOfRingsModelIso f F α K' J' I' q' hK').hom =
      (derivedHomChangeOfRingsModelIso f F α K J I q hK).hom ≫ (homRestrictTarget f F).map g := by
  obtain ⟨x, y⟩ := g
  obtain ⟨L, s, hs, t, hx⟩ := DerivedCategory.right_fac x.unop
  obtain ⟨P, p, hP, -, hp, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u} L
  obtain ⟨b, rfl⟩ := Q_map_surjective_of_isKInjective J J' y
  have hsp : IsIso (DerivedCategory.Q.map (p ≫ s)) := by rw [Functor.map_comp]; infer_instance
  let i : (Opposite.op (DerivedCategory.Q.obj K'), DerivedCategory.Q.obj J') ⟶
    (Opposite.op (DerivedCategory.Q.obj P), DerivedCategory.Q.obj J') :=
      ((DerivedCategory.Q.map (p ≫ s)).op, DerivedCategory.Q.map (𝟙 J'))
  have : IsIso i := by
    rw [isIso_prod_iff]
    exact ⟨inferInstanceAs (IsIso (DerivedCategory.Q.map (p ≫ s)).op),
      inferInstanceAs (IsIso (DerivedCategory.Q.map (𝟙 J')))⟩
  have hi : (x, DerivedCategory.Q.map b) ≫ i =
      ((DerivedCategory.Q.map (p ≫ t)).op, DerivedCategory.Q.map b) := by
    refine Prod.ext (Quiver.Hom.unop_inj ?_) ?_
    · change DerivedCategory.Q.map (p ≫ s) ≫ x.unop = DerivedCategory.Q.map (p ≫ t)
      rw [hx, Functor.map_comp, Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
    · exact (congrArg (_ ≫ ·) (DerivedCategory.Q.map_id J')).trans (Category.comp_id _)
  refine (cancel_mono ((homRestrictTarget f F).map i)).1 ?_
  refine (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
    (modelIso_naturality_Q f F α q' q' hK' hP (p ≫ s) (𝟙 J')).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (((homRestrictSource f).map_comp _ _).symm.trans
      (congrArg _ hi))).trans ?_
  refine (modelIso_naturality_Q f F α q q' hK hP (p ≫ t) b).trans ?_
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  exact (congrArg _ hi.symm).trans ((homRestrictTarget f F).map_comp _ _)

private theorem exists_models (X : (DerivedCategory (ModuleCat.{u} R))ᵒᵖ ×
    DerivedCategory (ModuleCat.{u} A)) :
    ∃ (K : CochainComplex (ModuleCat.{u} R) ℤ) (J : CochainComplex (ModuleCat.{u} A) ℤ)
      (I : CochainComplex (ModuleCat.{u} R) ℤ) (q : (restrictScalarsLarge f).obj J ⟶ I),
      K.KFlat ∧ J.IsKInjective ∧ I.IsKInjective ∧ QuasiIso q ∧
        Nonempty (X ≅ (Opposite.op (DerivedCategory.Q.obj K), DerivedCategory.Q.obj J)) := by
  obtain ⟨X, Y⟩ := X
  obtain ⟨K, p, hK, -, hp, -⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u, u} (DerivedCategory.Q.objPreimage X.unop)
  obtain ⟨J, j, hj, hJ⟩ := exists_quasiIso_isKInjective (DerivedCategory.Q.objPreimage Y)
  obtain ⟨I, q, hq, hI⟩ := exists_quasiIso_isKInjective
    (show CochainComplex (ModuleCat.{u} R) ℤ from (restrictScalarsLarge f).obj J)
  exact ⟨K, J, I, q, hK, hJ, hI, hq, ⟨((asIso (DerivedCategory.Q.map p)) ≪≫
    DerivedCategory.Q.objObjPreimageIso X.unop).op.prod
      ((DerivedCategory.Q.objObjPreimageIso Y).symm ≪≫ asIso (DerivedCategory.Q.map j))⟩⟩

private theorem exists_natIso_hom_app_eq :
    ∃ e : homRestrictSource f ≅ homRestrictTarget f F,
      ∀ (K : CochainComplex (ModuleCat.{u} R) ℤ) (J : CochainComplex (ModuleCat.{u} A) ℤ)
        (I : CochainComplex (ModuleCat.{u} R) ℤ) [J.IsKInjective] [I.IsKInjective]
        (q : (restrictScalarsLarge f).obj J ⟶ I) [QuasiIso q] (hK : K.KFlat),
        e.hom.app (Opposite.op (DerivedCategory.Q.obj K), DerivedCategory.Q.obj J) =
          (derivedHomChangeOfRingsModelIso f F α K J I q hK).hom := by
  choose K J I q hK hJ hI hq e using exists_models f
  exact ⟨natIsoOfModels _ _ (fun X ↦ (e X).some)
    (fun X ↦ derivedHomChangeOfRingsModelIso f F α (K X) (J X) (I X) (q X) (hK X))
    fun X Y g ↦ modelIso_naturality f F α (q X) (q Y) (hK X) (hK Y) g,
      fun K' J' I' _ _ q' _ hK' ↦ natIsoOfModels_hom_app _ _ _ _ _ _ _ fun g ↦
        modelIso_naturality f F α q' (q _) hK' (hK _) g⟩

/-- The change-of-rings isomorphism `RHom_R(X, Y|_R) ≅ RHom_A(F X, Y)|_R` for modules in the
universe of the rings, natural in `X` and `Y`. -/
@[no_expose]
def modelRestrictScalarsNatIso : homRestrictSource f ≅ homRestrictTarget f F :=
  (exists_natIso_hom_app_eq f F α).choose

/-- The value of `modelRestrictScalarsNatIso` on models. -/
theorem modelRestrictScalarsNatIso_hom_app
    (K : CochainComplex (ModuleCat.{u} R) ℤ) (J : CochainComplex (ModuleCat.{u} A) ℤ)
    (I : CochainComplex (ModuleCat.{u} R) ℤ) [J.IsKInjective] [I.IsKInjective]
    (q : (restrictScalarsLarge f).obj J ⟶ I) [QuasiIso q] (hK : K.KFlat) :
    (modelRestrictScalarsNatIso f F α).hom.app
        (Opposite.op (DerivedCategory.Q.obj K), DerivedCategory.Q.obj J) =
      (derivedHomChangeOfRingsModelIso f F α K J I q hK).hom :=
  (exists_natIso_hom_app_eq f F α).choose_spec K J I q hK

end ChangeOfRings

section ScalarTransport

/-- **Stacks 0E1W**.  `RHom_R(X, Y|_R) ≅ RHom_A(F X, Y)|_R`, natural in `X` in `D(R)` and `Y` in
`D(A)`, for every total left derived functor `F` of extension of scalars. -/
@[stacks 0E1V "the change-of-rings isomorphism for derived hom", stacks 0E1W]
def derivedHomRestrictScalarsNatIso
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A) :
    ∀ (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
      DerivedCategory (ModuleCat.{max uR uA uM} A))
    (comparison : DerivedCategory.Q ⋙ F ⟶
      (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor comparison
      (HomologicalComplex.quasiIso (ModuleCat.{max uR uA uM} R) (ComplexShape.up ℤ))],
    Functor.prod
        (Functor.id (DerivedCategory (ModuleCat.{max uR uA uM} R))ᵒᵖ)
        (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory ⋙
        ScalarTransportedInternalHom.hom.{uR, max uR uA uM} R ≅
      Functor.prod F.op (Functor.id (DerivedCategory (ModuleCat.{max uR uA uM} A))) ⋙
        ScalarTransportedInternalHom.hom.{uA, max uR uA uM} A ⋙
        (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory := by
  intro F comparison hF
  let a := CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction.{uR, uA, uM}
    f F comparison
  let E := ScalarTransportedInternalHom.scalarEquivalence.{uR, max uR uA uM} R
  let S := ScalarTransportedInternalHom.scalarEquivalence.{uA, max uR uA uM} A
  let f' : ULift.{max uR uA uM} R →+* ULift.{max uR uA uM} A :=
    (ULift.ringEquiv.symm.toRingHom.comp f).comp ULift.ringEquiv.toRingHom
  let U := (ModuleCat.restrictScalars.{max uR uA uM} f).mapDerivedCategory
  let V := (ModuleCat.restrictScalars.{max uR uA uM} f').mapDerivedCategory
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorChangeOfRings f'
    (HomologicalComplex.zero : CochainComplex (ModuleCat.{max uR uA uM} (ULift.{max uR uA uM} A)) ℤ)
  let α' : DerivedCategory.Q ⋙ T.B ⟶ extendScalarsLarge f' ⋙ DerivedCategory.Q := T.alphaB
  haveI : T.B.IsLeftDerivedFunctor α' (HomologicalComplex.quasiIso _ (.up ℤ)) := T.isLeftDerivedB
  let α'' : DerivedCategory.Q ⋙ T.B ⟶
    (ModuleCat.extendScalars f').mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q := T.alphaB
  haveI : T.B.IsLeftDerivedFunctor α'' (HomologicalComplex.quasiIso _ (.up ℤ)) := T.isLeftDerivedB
  let a' := CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsAdjunction f' T.B α''
  let δ : S.inverse ⋙ U ≅ V ⋙ E.inverse := scalarRestrictionIso.{uR, uA, uM} f
  let τ : U ⋙ E.functor ≅ S.functor ⋙ V := Iso.compInverseIso (H := E.symm)
    ((Iso.inverseCompIso (G := S.symm) δ.symm).symm ≪≫ (Functor.associator _ _ _).symm)
  let eF : E.functor ⋙ T.B ≅ F ⋙ S.functor :=
    (E.toAdjunction.comp a').leftAdjointUniq ((a.comp S.toAdjunction).ofNatIsoRight δ)
  let HR := DerivedInternalHom.Model.hom (ULift.{max uR uA uM} R)
  let HA := DerivedInternalHom.Model.hom (ULift.{max uR uA uM} A)
  let e₁ := Functor.isoWhiskerRight (NatIso.prod (Iso.refl E.functor.op) τ) (HR ⋙ E.inverse)
  let e₂ := Functor.isoWhiskerRight (Functor.isoWhiskerLeft (E.functor.op.prod S.functor)
    (modelRestrictScalarsNatIso f' T.B α')) E.inverse
  let e₃ := Functor.isoWhiskerRight
    (NatIso.prod (NatIso.op eF.symm) (Iso.refl S.functor)) (HA ⋙ V ⋙ E.inverse)
  exact e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ Functor.isoWhiskerLeft (((F ⋙ S.functor).op.prod S.functor) ⋙ HA) δ.symm

end ScalarTransport

end DCAG.DerivedHom.BaseChange
