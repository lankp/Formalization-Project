/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomRestriction.lean,
SheafHomSiteEquivalenceNatural.lean and SheafHomSiteEquivalenceModels.lean of the same folder
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomModels
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexPushforward
public import Preliminaries.DerivedCategories.Functors.MapDerivedCategoryModel

/-!
# The derived internal Hom along slices and equivalences of ringed sites

Let `X` and `Y` be ringed sites and `F : Y ⥤ X` a continuous functor with an isomorphism
`φ : O_Y ≅ F_* O_X`, such that `F` induces an equivalence `Y/W ≌ X/F(W)` for every object `W` of
`Y`. If `F_*` is exact on sheaves of modules and preserves K-injective complexes, then
`F_* RSheafHom(K, L) ≅ RSheafHom(F_* K, F_* L)` for `K` and `L` in `D(O_X)`, naturally in both
variables.

## Main definitions

* `AlgebraicGeometry.RingedSite.pushforwardDerivedSheafHomIso`: the isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.pushforwardDerivedSheafHomIso_hom_comp_modelIso`: for complexes `A`
  and `I` that represent `K` and `L`, with `I` K-injective, it is the class of
  `F_* SheafHom(A, I) ≅ SheafHom(F_* A, F_* I)`.
* `AlgebraicGeometry.RingedSite.pushforwardDerivedSheafHomIso_natural`: naturality.

## References

* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.SheafOfModules.Tensor DerivedCategory Opposite

universe u d d'

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D] [HasDerivedCategory C]
  [HasDerivedCategory D] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

/-- If `a` represents `φ`, then `F(a)` represents the image of `φ`. -/
lemma Q_map_mapHomologicalComplex_eq {K K' : DerivedCategory C} {A A' : CochainComplex C ℤ}
    (e : Q.obj A ≅ K) (e' : Q.obj A' ≅ K') (φ : K ⟶ K') (a : A ⟶ A')
    (h : Q.map a = e.hom ≫ φ ≫ e'.inv) :
    Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map a) =
      (F.mapDerivedCategoryModelIso e).hom ≫ F.mapDerivedCategory.map φ ≫
        (F.mapDerivedCategoryModelIso e').inv := by
  have hn := F.mapDerivedCategoryFactors.inv.naturality a
  have hφ : F.mapDerivedCategory.map e.hom ≫ F.mapDerivedCategory.map φ ≫
      F.mapDerivedCategory.map e'.inv = F.mapDerivedCategory.map (Q.map a) := by
    rw [h, Functor.map_comp, Functor.map_comp]
  simp only [mapDerivedCategoryModelIso, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc, Iso.app_hom, Iso.app_inv]
  rw [reassoc_of% hφ]
  exact ((Iso.comp_inv_eq (F.mapDerivedCategoryFactors.app A')).1 hn).trans (Category.assoc _ _ _)

end CategoryTheory.Functor

namespace AlgebraicGeometry.RingedSite

variable {X Y : RingedSite.{u, u, u}} [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]
  [HasDerivedCategory.{d'} (SheafOfModules.{u} (ringSheaf Y.O))] (F : Y.C ⥤ X.C)
  [F.IsContinuous Y.J X.J] [∀ W : Y.C, (Over.post (X := W) F).IsEquivalence]
  (φ : ringSheaf Y.O ⟶ (F.sheafPushforwardContinuous RingCat.{u} Y.J X.J).obj (ringSheaf X.O))
  [IsIso φ] [PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ)]
  [PreservesFiniteColimits (SheafOfModules.pushforward.{u} φ)]

section Models

variable {K K' L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
  {A A' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} [I.IsKInjective]
  [I'.IsKInjective] [((pushforwardComplex F φ).obj I).IsKInjective]
  [((pushforwardComplex F φ).obj I').IsKInjective]

/-- The isomorphism `F_* RSheafHom(K, L) ≅ RSheafHom(F_* K, F_* L)` given by complexes `A` and `I`
that represent `K` and `L`. -/
def pushforwardDerivedSheafHomModelIso (eA : Q.obj A ≅ K) (eI : Q.obj I ≅ L) :
    (SheafOfModules.pushforward.{u} φ).mapDerivedCategory.obj
        (((derivedSheafHomBifunctor X).obj (op K)).obj L) ≅
      ((derivedSheafHomBifunctor Y).obj
        (op ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.obj K))).obj
          ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.obj L) :=
  ((SheafOfModules.pushforward.{u} φ).mapDerivedCategoryModelIso
      (derivedSheafHomModelIso X eA eI).symm).symm ≪≫
    Q.mapIso (pushforwardSheafHomComplexIso F φ A I) ≪≫
    (derivedSheafHomModelIso Y ((SheafOfModules.pushforward.{u} φ).mapDerivedCategoryModelIso eA)
      ((SheafOfModules.pushforward.{u} φ).mapDerivedCategoryModelIso eI)).symm

/-- `pushforwardDerivedSheafHomModelIso` is natural: this is the square of morphisms `f` and `g`
that are represented by morphisms of complexes `a` and `b`. -/
lemma pushforwardDerivedSheafHomModelIso_natural
    (eA : Q.obj A ≅ K) (eA' : Q.obj A' ≅ K') (eI : Q.obj I ≅ L) (eI' : Q.obj I' ≅ L')
    (f : K' ⟶ K) (g : L ⟶ L') (a : A' ⟶ A) (b : I ⟶ I')
    (ha : Q.map a = eA'.hom ≫ f ≫ eA.inv) (hb : Q.map b = eI.hom ≫ g ≫ eI'.inv) :
    (SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map
        (((derivedSheafHomBifunctor X).map f.op).app L ≫
          ((derivedSheafHomBifunctor X).obj (op K')).map g) ≫
        (pushforwardDerivedSheafHomModelIso F φ eA' eI').hom =
      (pushforwardDerivedSheafHomModelIso F φ eA eI).hom ≫
        ((derivedSheafHomBifunctor Y).map
            ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map f).op).app _ ≫
          ((derivedSheafHomBifunctor Y).obj _).map
            ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map g) := by
  let P := SheafOfModules.pushforward.{u} φ
  have h₁ := derivedSheafHomModelIso_hom_naturality X eA eA' eI eI' f g a b ha hb
  have h₂ := P.Q_map_mapHomologicalComplex_eq (derivedSheafHomModelIso X eA eI).symm
    (derivedSheafHomModelIso X eA' eI').symm _ (homMap X a b)
    ((Iso.eq_inv_comp _).2 h₁.symm)
  have h₃ := (Q.map_comp _ _).symm.trans <|
    (congrArg Q.map (pushforwardSheafHomComplexIso_natural F φ a b)).trans (Q.map_comp _ _)
  have h₄ := derivedSheafHomModelIso_hom_naturality Y (P.mapDerivedCategoryModelIso eA)
    (P.mapDerivedCategoryModelIso eA') (P.mapDerivedCategoryModelIso eI)
    (P.mapDerivedCategoryModelIso eI') (P.mapDerivedCategory.map f) (P.mapDerivedCategory.map g)
    ((pushforwardComplex F φ).map a) ((pushforwardComplex F φ).map b)
    (P.Q_map_mapHomologicalComplex_eq eA' eA f a ha)
    (P.Q_map_mapHomologicalComplex_eq eI eI' g b hb)
  exact (CommSq.vert_comp ⟨(Iso.eq_inv_comp _).2 h₂.symm⟩
    (CommSq.vert_comp ⟨h₃⟩ (CommSq.vert_inv ⟨h₄⟩))).w

end Models

variable (h : ∀ I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ, I.IsKInjective →
  ((pushforwardComplex F φ).obj I).IsKInjective)

/-- `F_* RSheafHom(K, L) ≅ RSheafHom(F_* K, F_* L)` if `F_*` preserves K-injective complexes. -/
@[stacks 08JB]
def pushforwardDerivedSheafHomIso (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (SheafOfModules.pushforward.{u} φ).mapDerivedCategory.obj
        (((derivedSheafHomBifunctor X).obj (op K)).obj L) ≅
      ((derivedSheafHomBifunctor Y).obj
        (op ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.obj K))).obj
          ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.obj L) :=
  have := h (kInjectiveModel X L) inferInstance
  pushforwardDerivedSheafHomModelIso F φ (kInjectiveModelIso X K) (kInjectiveModelIso X L)

/-- `pushforwardDerivedSheafHomIso` is given by any complexes `A` and `I` that represent `K` and
`L`, with `I` K-injective. -/
theorem pushforwardDerivedSheafHomIso_eq_modelIso
    {K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} [I.IsKInjective]
    [((pushforwardComplex F φ).obj I).IsKInjective] (eA : Q.obj A ≅ K) (eI : Q.obj I ≅ L) :
    pushforwardDerivedSheafHomIso F φ h K L = pushforwardDerivedSheafHomModelIso F φ eA eI := by
  have := h (kInjectiveModel X L) inferInstance
  obtain ⟨a, ha⟩ := exists_Q_map_eq_of_isKInjective X
    (eA.hom ≫ 𝟙 K ≫ (kInjectiveModelIso X K).inv)
  obtain ⟨b, hb⟩ := exists_Q_map_eq_of_isKInjective X
    ((kInjectiveModelIso X L).hom ≫ 𝟙 L ≫ eI.inv)
  have e : (pushforwardDerivedSheafHomModelIso F φ (kInjectiveModelIso X K)
      (kInjectiveModelIso X L)).hom = (pushforwardDerivedSheafHomModelIso F φ eA eI).hom := by
    simpa using
      (pushforwardDerivedSheafHomModelIso_natural F φ _ eA _ eI (𝟙 K) (𝟙 L) a b ha hb).symm
  exact Iso.ext e

/-- For complexes `A` and `I` that represent `K` and `L`, with `I` K-injective,
`pushforwardDerivedSheafHomIso` is the class of `F_* SheafHom(A, I) ≅ SheafHom(F_* A, F_* I)`. -/
theorem pushforwardDerivedSheafHomIso_hom_comp_modelIso
    {K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} [I.IsKInjective]
    [((pushforwardComplex F φ).obj I).IsKInjective] (eA : Q.obj A ≅ K) (eI : Q.obj I ≅ L) :
    (pushforwardDerivedSheafHomIso F φ h K L).hom ≫
        (derivedSheafHomModelIso Y
          ((SheafOfModules.pushforward.{u} φ).mapDerivedCategoryModelIso eA)
          ((SheafOfModules.pushforward.{u} φ).mapDerivedCategoryModelIso eI)).hom =
      (SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map
          (derivedSheafHomModelIso X eA eI).hom ≫
        (SheafOfModules.pushforward.{u} φ).mapDerivedCategoryFactors.hom.app
          (sheafHomComplex X A I).obj ≫
        Q.map (pushforwardSheafHomComplexIso F φ A I).hom := by
  rw [pushforwardDerivedSheafHomIso_eq_modelIso F φ h eA eI]
  simp [pushforwardDerivedSheafHomModelIso, Functor.mapDerivedCategoryModelIso]

/-- `pushforwardDerivedSheafHomIso` is natural in both variables. -/
theorem pushforwardDerivedSheafHomIso_natural
    {K K' L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (f : K' ⟶ K) (g : L ⟶ L') :
    (SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map
        (((derivedSheafHomBifunctor X).map f.op).app L ≫
          ((derivedSheafHomBifunctor X).obj (op K')).map g) ≫
        (pushforwardDerivedSheafHomIso F φ h K' L').hom =
      (pushforwardDerivedSheafHomIso F φ h K L).hom ≫
        ((derivedSheafHomBifunctor Y).map
            ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map f).op).app _ ≫
          ((derivedSheafHomBifunctor Y).obj _).map
            ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map g) := by
  have := h (kInjectiveModel X L) inferInstance
  have := h (kInjectiveModel X L') inferInstance
  obtain ⟨a, ha⟩ := exists_Q_map_eq_of_isKInjective X
    ((kInjectiveModelIso X K').hom ≫ f ≫ (kInjectiveModelIso X K).inv)
  obtain ⟨b, hb⟩ := exists_Q_map_eq_of_isKInjective X
    ((kInjectiveModelIso X L).hom ≫ g ≫ (kInjectiveModelIso X L').inv)
  exact pushforwardDerivedSheafHomModelIso_natural F φ _ _ _ _ f g a b ha hb

/-- `pushforwardDerivedSheafHomIso` is natural in the first variable. -/
theorem pushforwardDerivedSheafHomIso_natural_left
    {K K' L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (f : K' ⟶ K) :
    (SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map
        (((derivedSheafHomBifunctor X).map f.op).app L) ≫
        (pushforwardDerivedSheafHomIso F φ h K' L).hom =
      (pushforwardDerivedSheafHomIso F φ h K L).hom ≫
        ((derivedSheafHomBifunctor Y).map
          ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map f).op).app _ := by
  simpa using pushforwardDerivedSheafHomIso_natural F φ h f (𝟙 L)

/-- `pushforwardDerivedSheafHomIso` is natural in the second variable. -/
theorem pushforwardDerivedSheafHomIso_natural_right
    {K L L' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))} (g : L ⟶ L') :
    (SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map
        (((derivedSheafHomBifunctor X).obj (op K)).map g) ≫
        (pushforwardDerivedSheafHomIso F φ h K L').hom =
      (pushforwardDerivedSheafHomIso F φ h K L).hom ≫
        ((derivedSheafHomBifunctor Y).obj _).map
          ((SheafOfModules.pushforward.{u} φ).mapDerivedCategory.map g) := by
  simpa using pushforwardDerivedSheafHomIso_natural F φ h (𝟙 K) g

end AlgebraicGeometry.RingedSite

end
