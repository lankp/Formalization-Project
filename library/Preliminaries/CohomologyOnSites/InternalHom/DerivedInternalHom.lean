/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Localization.Bifunctor
public import Mathlib.CategoryTheory.Localization.Opposite
public import Preliminaries.ModulesOnSites.GrothendieckAbelianSmall
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.CohomologyOnSites.InternalHom.Bifunctor
public import Preliminaries.CohomologyOnSites.InternalHom.QuasiIsoInvariance
import Preliminaries.Tags.StacksAttribute

/-!
# The derived internal Hom on a ringed site

Let `(C, O)` be a ringed site. The bifunctor `RSheafHom(-, -) : D(O)ᵒᵖ ⥤ D(O) ⥤ D(O)` is the descent
of `(K, M) ↦ SheafHom(K, I(M))` along the localizations, where `M ⟶ I(M)` is the functorial
K-injective resolution. If `M` is K-injective, then its value at `(K, M)` is the class of
`SheafHom(K, M)`, naturally in both variables.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedSheafHomModel`: the bifunctor `(K, M) ↦ SheafHom(K, I(M))`.
* `AlgebraicGeometry.RingedSite.derivedSheafHomBifunctor`: the bifunctor `RSheafHom(-, -)`.
* `AlgebraicGeometry.RingedSite.derivedSheafHomResolutionComparison`,
  `AlgebraicGeometry.RingedSite.derivedSheafHomComparison`: the isomorphisms from its values to the
  classes of `SheafHom(K, I(M))` and, for `M` K-injective, of `SheafHom(K, M)`.
* `AlgebraicGeometry.RingedSite.DerivedInternalHom`: a bifunctor with such isomorphisms.

## Main results

* `AlgebraicGeometry.RingedSite.derivedSheafHomModel_inverts`: the model inverts quasi-isomorphisms.
* `AlgebraicGeometry.RingedSite.derivedSheafHomComparison_naturality`: the comparison is natural.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})

/-- The functorial K-injective resolution `I` of complexes of `O`-modules. -/
abbrev kInjectiveResolution :
    CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ :=
  DCAG.Injectives.kInjectiveResolutionFunctor
    (SheafOfModules.{u} (ringSheaf X.O))

/-- The quasi-isomorphism `M ⟶ I(M)`. -/
abbrev kInjectiveAugmentation :
    Functor.id
        (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) ⟶
      kInjectiveResolution X :=
  DCAG.Injectives.kInjectiveResolutionInclusion
    (SheafOfModules.{u} (ringSheaf X.O))

/-- The morphism `M ⟶ I(M)` is natural in `M`. -/
private lemma kInjectiveAugmentation_app_comp_map
    {M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (m : M ⟶ M') :
    (kInjectiveAugmentation X).app M ≫ (kInjectiveResolution X).map m =
      m ≫ (kInjectiveAugmentation X).app M' :=
  ((kInjectiveAugmentation X).naturality m).symm

/-- The functor `I` preserves quasi-isomorphisms. -/
theorem quasiIso_kInjectiveResolution_map
    {M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (m : M ⟶ M') [QuasiIso m] :
    QuasiIso ((kInjectiveResolution X).map m) := by
  have : QuasiIso ((kInjectiveAugmentation X).app M ≫ (kInjectiveResolution X).map m) := by
    rw [kInjectiveAugmentation_app_comp_map]; infer_instance
  exact quasiIso_of_comp_left ((kInjectiveAugmentation X).app M)
    ((kInjectiveResolution X).map m)

variable [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]

/-- The bifunctor `(K, M) ↦ SheafHom(K, I(M))` with values in the derived category. -/
abbrev derivedSheafHomModel :
    (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)ᵒᵖ ⥤
      CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ ⥤
        DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) :=
  sheafHomComplexBifunctor X ⋙
    (Functor.whiskeringLeft _ _ _).obj (kInjectiveResolution X) ⋙
      (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q

/-- `derivedSheafHomModel` on a morphism of sources. -/
theorem derivedSheafHomModel_map_app
    {K K' : (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)ᵒᵖ}
    (k : K ⟶ K')
    (M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    ((derivedSheafHomModel X).map k).app M =
      DerivedCategory.Q.map
        (homMap X k.unop (𝟙 ((kInjectiveResolution X).obj M))) := rfl

/-- `derivedSheafHomModel` on a morphism of targets. -/
theorem derivedSheafHomModel_obj_map
    (K : (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)ᵒᵖ)
    {M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (m : M ⟶ M') :
    ((derivedSheafHomModel X).obj K).map m =
      DerivedCategory.Q.map
        (homMap X (𝟙 K.unop) ((kInjectiveResolution X).map m)) := rfl

/-- Quasi-isomorphisms `L' ⟶ L` and `I' ⟶ I`, with `I` and `I'` K-injective, induce an isomorphism
of the classes of the internal Hom complexes. -/
private lemma isIso_Q_map_homMap
    {I I' L L' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (i : I' ⟶ I) [QuasiIso i] [I'.IsKInjective] [I.IsKInjective] (l : L' ⟶ L) [QuasiIso l] :
    IsIso (DerivedCategory.Q.map (homMap X l i)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (homMap_quasiIso X i l)

/-- `derivedSheafHomModel` inverts quasi-isomorphisms in both variables. -/
theorem derivedSheafHomModel_inverts :
    MorphismProperty.IsInvertedBy₂
      (HomologicalComplex.quasiIso
        (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ)).op
      (HomologicalComplex.quasiIso
        (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ))
      (derivedSheafHomModel X) := by
  rintro ⟨K, M⟩ ⟨K', M'⟩ ⟨k, m⟩ ⟨hk, hm⟩
  have hk' : QuasiIso k.unop := (HomologicalComplex.mem_quasiIso_iff k.unop).1 hk
  have hm' : QuasiIso m := (HomologicalComplex.mem_quasiIso_iff m).1 hm
  have hRm : QuasiIso ((kInjectiveResolution X).map m) :=
    quasiIso_kInjectiveResolution_map X m
  have e1 : IsIso (((derivedSheafHomModel X).map k).app M) := by
    rw [derivedSheafHomModel_map_app]
    exact isIso_Q_map_homMap X (𝟙 ((kInjectiveResolution X).obj M)) k.unop
  have e2 : IsIso (((derivedSheafHomModel X).obj K').map m) := by
    rw [derivedSheafHomModel_obj_map]
    exact isIso_Q_map_homMap X ((kInjectiveResolution X).map m) (𝟙 K'.unop)
  rw [Functor.uncurry_obj_map]
  infer_instance

/-- The derived internal Hom `RSheafHom(-, -) : D(O)ᵒᵖ ⥤ D(O) ⥤ D(O)`. -/
def derivedSheafHomBifunctor :
    (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))ᵒᵖ ⥤
      DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) ⥤
        DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) :=
  Localization.lift₂ (derivedSheafHomModel X) (derivedSheafHomModel_inverts X)
    DerivedCategory.Q.op DerivedCategory.Q

/-- `derivedSheafHomBifunctor` is the descent of `derivedSheafHomModel` along the localizations. -/
@[instance_reducible]
def derivedSheafHomBifunctorLifting :
    Localization.Lifting₂ DerivedCategory.Q.op DerivedCategory.Q
      (HomologicalComplex.quasiIso
        (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ)).op
      (HomologicalComplex.quasiIso
        (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ))
      (derivedSheafHomModel X) (derivedSheafHomBifunctor X) := by
  unfold derivedSheafHomBifunctor
  infer_instance

attribute [local instance] derivedSheafHomBifunctorLifting

/-- The isomorphism of bifunctors `RSheafHom(K, M) ≅ SheafHom(K, I(M))` on complexes `K` and `M`. -/
abbrev derivedSheafHomNatIso :
    (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q.op).obj
        DerivedCategory.Q).obj (derivedSheafHomBifunctor X) ≅
      derivedSheafHomModel X :=
  Localization.Lifting₂.iso DerivedCategory.Q.op DerivedCategory.Q
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ)).op
    (HomologicalComplex.quasiIso
      (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ))
    (derivedSheafHomModel X) (derivedSheafHomBifunctor X)

/-- The isomorphism `RSheafHom(K, M) ≅ SheafHom(K, I(M))` for complexes `K` and `M`. -/
def derivedSheafHomResolutionComparison
    (K M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj K))).obj
        (DerivedCategory.Q.obj M) ≅
      DerivedCategory.Q.obj
        (sheafHomComplex X K ((kInjectiveResolution X).obj M)).obj :=
  ((derivedSheafHomNatIso X).app (op K)).app M

/-- If `M` is K-injective, then `M ⟶ I(M)` induces an isomorphism
`SheafHom(K, M) ≅ SheafHom(K, I(M))` in the derived category. -/
instance isIso_Q_map_homMap_kInjectiveAugmentation
    (K M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [M.IsKInjective] :
    IsIso (DerivedCategory.Q.map
      (homMap X (𝟙 K) ((kInjectiveAugmentation X).app M))) := by
  have : ((𝟭 (CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)).obj M).IsKInjective :=
    inferInstanceAs M.IsKInjective
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    (homMap_quasiIso X ((kInjectiveAugmentation X).app M) (𝟙 K))

/-- The isomorphism `RSheafHom(K, M) ≅ SheafHom(K, M)` for complexes `K` and `M` with `M`
K-injective. -/
def derivedSheafHomComparison
    (K M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [M.IsKInjective] :
    ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj K))).obj
        (DerivedCategory.Q.obj M) ≅
      DerivedCategory.Q.obj (sheafHomComplex X K M).obj :=
  derivedSheafHomResolutionComparison X K M ≪≫
    (asIso (DerivedCategory.Q.map
      (homMap X (𝟙 K) ((kInjectiveAugmentation X).app M)))).symm

/-- `derivedSheafHomResolutionComparison` is natural in both variables. -/
theorem derivedSheafHomResolutionComparison_naturality
    {K K' M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (f : K' ⟶ K) (g : M ⟶ M') :
    ((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map f).op).app
          (DerivedCategory.Q.obj M) ≫
        ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj K'))).map
          (DerivedCategory.Q.map g) ≫
        (derivedSheafHomResolutionComparison X K' M').hom =
      (derivedSheafHomResolutionComparison X K M).hom ≫
        DerivedCategory.Q.map
          (homMap X f ((kInjectiveResolution X).map g)) := by
  have h := (Functor.uncurry.map (derivedSheafHomNatIso X).hom).naturality
    ((⟨f.op, g⟩ : ((op K, M) : _ × _) ⟶ (op K', M')))
  simp only [Functor.uncurry_obj_map, Functor.uncurry_map_app, Category.assoc] at h
  have h' : ((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map f).op).app
          (DerivedCategory.Q.obj M) ≫
        ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj K'))).map
          (DerivedCategory.Q.map g) ≫
        (derivedSheafHomResolutionComparison X K' M').hom =
      (derivedSheafHomResolutionComparison X K M).hom ≫
        DerivedCategory.Q.map
          (homMap X f (𝟙 ((kInjectiveResolution X).obj M))) ≫
        DerivedCategory.Q.map
          (homMap X (𝟙 K') ((kInjectiveResolution X).map g)) := h
  rw [h', ← Functor.map_comp, homMap_comp, Category.id_comp, Category.id_comp]

/-- `derivedSheafHomComparison` is natural in both variables. -/
theorem derivedSheafHomComparison_naturality
    {K K' M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [M.IsKInjective] [M'.IsKInjective] (f : K' ⟶ K) (g : M ⟶ M') :
    ((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map f).op).app
          (DerivedCategory.Q.obj M) ≫
        ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj K'))).map
          (DerivedCategory.Q.map g) ≫
        (derivedSheafHomComparison X K' M').hom =
      (derivedSheafHomComparison X K M).hom ≫
        DerivedCategory.Q.map (homMap X f g) := by
  have key : homMap X (𝟙 K) ((kInjectiveAugmentation X).app M) ≫
      homMap X f ((kInjectiveResolution X).map g) =
        homMap X f g ≫ homMap X (𝟙 K') ((kInjectiveAugmentation X).app M') := by
    rw [homMap_comp, homMap_comp, Category.comp_id, Category.id_comp,
      kInjectiveAugmentation_app_comp_map]
  have h := derivedSheafHomResolutionComparison_naturality X f g
  dsimp only [derivedSheafHomComparison, Iso.trans_hom, Iso.symm_hom, asIso_inv]
  simp only [← Category.assoc] at h ⊢
  rw [IsIso.comp_inv_eq, h]
  simp only [Category.assoc]
  congr 1
  rw [IsIso.eq_inv_comp, ← Functor.map_comp, ← Functor.map_comp, key]

/-- A bifunctor `D(O)ᵒᵖ ⥤ D(O) ⥤ D(O)` with isomorphisms from its value at `(A, B)`, for `B`
K-injective, to the class of `SheafHom(A, B)`, natural in both variables. -/
structure DerivedInternalHom where
  /-- The bifunctor. -/
  hom : (DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))ᵒᵖ ⥤
    DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)) ⥤
      DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))
  /-- The isomorphism from the value at `(A, B)` to the class of `SheafHom(A, B)`. -/
  homComparison
      (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
      [B.IsKInjective] :
    (hom.obj (op (DerivedCategory.Q.obj A))).obj (DerivedCategory.Q.obj B) ≅
      DerivedCategory.Q.obj (sheafHomComplex X A B).obj
  /-- The isomorphism is natural in both variables. -/
  homComparison_natural
      {A A' B B' :
        CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
      [B.IsKInjective] [B'.IsKInjective] (f : A' ⟶ A) (g : B ⟶ B') :
    (hom.map (DerivedCategory.Q.map f).op).app (DerivedCategory.Q.obj B) ≫
        (hom.obj (op (DerivedCategory.Q.obj A'))).map (DerivedCategory.Q.map g) ≫
        (homComparison A' B').hom =
      (homComparison A B).hom ≫ DerivedCategory.Q.map (homMap X f g)

/-- A derived internal Hom exists. -/
theorem exists_derivedInternalHom : Nonempty (DerivedInternalHom.{u, d} X) :=
  ⟨{ hom := derivedSheafHomBifunctor X
     homComparison := fun A B _ ↦ derivedSheafHomComparison X A B
     homComparison_natural := fun f g ↦ derivedSheafHomComparison_naturality X f g }⟩

/-- A derived internal Hom. -/
def canonicalDerivedInternalHom : DerivedInternalHom.{u, d} X :=
  Classical.choice (exists_derivedInternalHom X)

end AlgebraicGeometry.RingedSite

end
