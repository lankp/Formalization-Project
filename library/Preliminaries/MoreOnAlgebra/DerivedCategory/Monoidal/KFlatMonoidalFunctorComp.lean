/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/KFlatMonoidalFunctorComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.Categories.Monoidal.NatTransIsMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensorBraiding
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictSheafTensorAgree
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonComp
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatMonoidalFunctor
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.MapDerivedCategoryMonoidal
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexMonoidalComp
public import Preliminaries.SheavesOfModules.ProjectiveBundleConormal.CanonicalMap
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumBaseChange
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison
public import SchemeTheory.PropertiesOfSchemes.SectionRingProjTheta.PowerCompareAgreement
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism

/-!
# Composites of monoidal functors on derived categories

Let `F`, `G` and `H` be monoidal functors as in `KFlatMonoidalFunctor`, and let `γ : F ⋙ G ≅ H` be a
monoidal isomorphism. The isomorphisms that `γ` gives on the homotopy categories and on the K-flat
objects are monoidal. Let `Φ_F`, `Φ_G` and `Φ_H` be functors on the derived categories that are `F`,
`G` and `H` on K-flat complexes. A transformation `Φ_F ⋙ Φ_G ⟶ Φ_H` that is `γ` on K-flat complexes
is monoidal.

## Main definitions

* `CochainComplex.KFlatMonoidal.kFlatLiftCompIso`: the isomorphism on K-flat objects.

## Main results

* `CategoryTheory.ObjectProperty.isMonoidal_lift_comp`: monoidal transformations and full
  subcategories.
* `CochainComplex.KFlatMonoidal.isMonoidal_mapHomotopyCategoryCompIso_hom`: the case of the homotopy
  categories.
* `CochainComplex.KFlatMonoidal.isMonoidal_kFlatLiftCompIso_hom`: the case of the K-flat objects.
* `CochainComplex.KFlatMonoidal.isMonoidal_derivedFunctorMonoidal_comp`: the case of the derived
  categories.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CochainComplex.KFlatBifunctor

namespace CategoryTheory.ObjectProperty

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [MonoidalCategory C₁] [MonoidalCategory C₂] [MonoidalCategory C₃]
  (P₁ : ObjectProperty C₁) (P₂ : ObjectProperty C₂) (P₃ : ObjectProperty C₃)
  [P₁.IsMonoidal] [P₂.IsMonoidal] [P₃.IsMonoidal]

omit [MonoidalCategory C₃] [P₁.IsMonoidal] in
/-- The unit of the lift of a monoidal functor to a full monoidal subcategory is that of the
functor. -/
lemma lift_ε_hom (F : C₁ ⥤ C₂) [F.Monoidal] (h : ∀ X, P₂ (F.obj X)) :
    (Functor.LaxMonoidal.ε (P₂.lift F h)).hom = Functor.LaxMonoidal.ε F :=
  rfl

/-- A transformation between lifts to full monoidal subcategories is monoidal if the transformation
between the functors is. -/
theorem isMonoidal_lift_comp {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₃} {H : C₁ ⥤ C₃} [F.Monoidal]
    [G.Monoidal] [H.Monoidal] (hF : ∀ X : P₁.FullSubcategory, P₂ (F.obj X.obj))
    (hG : ∀ X : P₂.FullSubcategory, P₃ (G.obj X.obj))
    (hH : ∀ X : P₁.FullSubcategory, P₃ (H.obj X.obj)) (τ : F ⋙ G ⟶ H) [NatTrans.IsMonoidal τ]
    (σ : P₂.lift (P₁.ι ⋙ F) hF ⋙ P₃.lift (P₂.ι ⋙ G) hG ⟶ P₃.lift (P₁.ι ⋙ H) hH)
    (hσ : ∀ X, (σ.app X).hom = τ.app X.obj) :
    NatTrans.IsMonoidal σ where
  unit := by
    apply ObjectProperty.hom_ext
    have h := NatTrans.IsMonoidal.unit (τ := τ)
    simp only [Functor.LaxMonoidal.comp_ε, Functor.comp_obj, Category.assoc] at h
    simp only [Functor.LaxMonoidal.comp_ε, FullSubcategory.comp_hom, hσ, lift_ε_hom,
      lift_map, homMk_hom, ι_ε, Functor.map_id, Category.comp_id, Category.assoc, ι_map,
      Functor.comp_map]
    exact h
  tensor X Y := by
    apply ObjectProperty.hom_ext
    have h := NatTrans.IsMonoidal.tensor (τ := τ) X.obj Y.obj
    simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj, Category.assoc] at h
    have ht : (σ.app X ⊗ₘ σ.app Y).hom = (σ.app X).hom ⊗ₘ (σ.app Y).hom := rfl
    simp only [Functor.LaxMonoidal.comp_μ, FullSubcategory.comp_hom, hσ, lift_mu_hom,
      lift_map, homMk_hom, ι_μ, Functor.map_id, Category.comp_id, Category.assoc, ι_map,
      Functor.comp_map, ht]
    exact h

end CategoryTheory.ObjectProperty

namespace CochainComplex.KFlatMonoidal

/-- A composite with identities, one of them the image of an identity. -/
private lemma comp_id_eq_map_id_comp {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D)
    {X : C} {Z : D} {u w : Φ.obj X ⟶ Z} (h : u = w) :
    u ≫ 𝟙 Z = Φ.map (𝟙 X) ≫ 𝟙 (Φ.obj X) ≫ w := by
  subst h
  simp

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

attribute [local instance] homotopyMonoidal

variable
  {A₁ : Type u₁} [Category.{v₁} A₁] [Abelian A₁] [MonoidalCategory A₁]
  [(curriedTensor A₁).Additive] [∀ X : A₁, ((curriedTensor A₁).obj X).Additive]
  [∀ X₁ X₂ : GradedObject ℤ A₁, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A₁, PreservesColimit (Functor.empty.{0} A₁) ((curriedTensor A₁).obj X₁)]
  [∀ X₂ : A₁, PreservesColimit (Functor.empty.{0} A₁) ((curriedTensor A₁).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A₁, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A₁, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A₁, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  {A₂ : Type u₂} [Category.{v₂} A₂] [Abelian A₂] [MonoidalCategory A₂]
  [(curriedTensor A₂).Additive] [∀ X : A₂, ((curriedTensor A₂).obj X).Additive]
  [∀ X₁ X₂ : GradedObject ℤ A₂, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A₂, PreservesColimit (Functor.empty.{0} A₂) ((curriedTensor A₂).obj X₁)]
  [∀ X₂ : A₂, PreservesColimit (Functor.empty.{0} A₂) ((curriedTensor A₂).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A₂, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A₂, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A₂, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  {A₃ : Type u₃} [Category.{v₃} A₃] [Abelian A₃] [MonoidalCategory A₃]
  [(curriedTensor A₃).Additive] [∀ X : A₃, ((curriedTensor A₃).obj X).Additive]
  [∀ X₁ X₂ : GradedObject ℤ A₃, GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A₃, PreservesColimit (Functor.empty.{0} A₃) ((curriedTensor A₃).obj X₁)]
  [∀ X₂ : A₃, PreservesColimit (Functor.empty.{0} A₃) ((curriedTensor A₃).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A₃, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A₃, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A₃, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  {F : A₁ ⥤ A₂} {G : A₂ ⥤ A₃} {H : A₁ ⥤ A₃} [F.Additive] [G.Additive] [H.Additive]
  [F.Monoidal] [G.Monoidal] [H.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹'
      {n})) F]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹'
      {n})) G]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹'
      {n})) H]

/-- The isomorphism on homotopy categories given by a monoidal isomorphism `F ⋙ G ≅ H` is monoidal.
-/
theorem isMonoidal_mapHomotopyCategoryCompIso_hom (γ : F ⋙ G ≅ H) [NatTrans.IsMonoidal γ.hom] :
    letI := mapHomotopyCategoryMonoidal F
    letI := mapHomotopyCategoryMonoidal G
    letI := mapHomotopyCategoryMonoidal H
    NatTrans.IsMonoidal (Functor.mapHomotopyCategoryCompIso γ (ComplexShape.up ℤ)).hom := by
  let := mapHomotopyCategoryLifting F
  let := mapHomotopyCategoryLifting G
  let := mapHomotopyCategoryLifting H
  let := mapHomotopyCategoryMonoidal F
  let := mapHomotopyCategoryMonoidal G
  let := mapHomotopyCategoryMonoidal H
  have := Localization.essSurj
    (Localization.Monoidal.toMonoidalCategory (HomotopyCategory.quotient A₁ (ComplexShape.up ℤ))
      (HomologicalComplex.homotopyEquivalences A₁ (ComplexShape.up ℤ))
      (Iso.refl (homotopyUnit A₁)))
    (HomologicalComplex.homotopyEquivalences A₁ (ComplexShape.up ℤ))
  let : F.mapHomotopyCategoryLocalized.Monoidal := mapHomotopyCategoryMonoidal F
  let : G.mapHomotopyCategoryLocalized.Monoidal := mapHomotopyCategoryMonoidal G
  let : H.mapHomotopyCategoryLocalized.Monoidal := mapHomotopyCategoryMonoidal H
  exact NatTrans.IsMonoidal.of_comp_lifting (Localization.Monoidal.toMonoidalCategory
      (HomotopyCategory.quotient A₁ (ComplexShape.up ℤ))
      (HomologicalComplex.homotopyEquivalences A₁ (ComplexShape.up ℤ))
      (Iso.refl (homotopyUnit A₁)))
    (mapHomotopyCategoryLifting F).iso (mapHomotopyCategoryLifting G).iso
    (mapHomotopyCategoryLifting H).iso
    (Functor.mapHomologicalComplexCompIso γ (ComplexShape.up ℤ)).hom
    (Functor.mapHomotopyCategoryCompIso γ (ComplexShape.up ℤ)).hom
    fun K ↦ comp_id_eq_map_id_comp G.mapHomotopyCategoryLocalized rfl

section KFlat

variable (hF : ∀ K : CochainComplex A₁ ℤ,
    _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A₁) K →
      _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A₂)
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
  (hG : ∀ K : CochainComplex A₂ ℤ,
    _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A₂) K →
      _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A₃)
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
  (hH : ∀ K : CochainComplex A₁ ℤ,
    _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A₁) K →
      _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A₃)
        ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))

/-- The isomorphism `kFlatLift F ⋙ kFlatLift G ≅ kFlatLift H` given by `F ⋙ G ≅ H`. -/
def kFlatLiftCompIso (γ : F ⋙ G ≅ H) :
    kFlatLift F hF ⋙ kFlatLift G hG ≅ kFlatLift H hH :=
  NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk _
      ((Functor.mapHomotopyCategoryCompIso γ (ComplexShape.up ℤ)).app X.obj))
    (fun f ↦ ObjectProperty.hom_ext _
      ((Functor.mapHomotopyCategoryCompIso γ (ComplexShape.up ℤ)).hom.naturality f.hom))

omit [∀ X₁ : A₁, PreservesColimit (Functor.empty.{0} A₁) ((curriedTensor A₁).obj X₁)]
  [∀ X₂ : A₁, PreservesColimit (Functor.empty.{0} A₁) ((curriedTensor A₁).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A₁, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A₁, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A₁, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ X₁ : A₂, PreservesColimit (Functor.empty.{0} A₂) ((curriedTensor A₂).obj X₁)]
  [∀ X₂ : A₂, PreservesColimit (Functor.empty.{0} A₂) ((curriedTensor A₂).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A₂, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A₂, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A₂, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ X₁ : A₃, PreservesColimit (Functor.empty.{0} A₃) ((curriedTensor A₃).obj X₁)]
  [∀ X₂ : A₃, PreservesColimit (Functor.empty.{0} A₃) ((curriedTensor A₃).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A₃, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A₃, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A₃, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [F.Monoidal] [G.Monoidal] [H.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹'
      {n})) F]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹'
      {n})) G]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete ↥(ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹'
      {n})) H] in
/-- The isomorphism `kFlatLiftCompIso` on a K-flat object is that on the homotopy categories. -/
@[simp]
lemma kFlatLiftCompIso_hom_app_hom (γ : F ⋙ G ≅ H)
    (X : (kFlatObjects (curriedTensor A₁)).FullSubcategory) :
    ((kFlatLiftCompIso hF hG hH γ).hom.app X).hom =
      (Functor.mapHomotopyCategoryCompIso γ (ComplexShape.up ℤ)).hom.app X.obj :=
  rfl

/-- The isomorphism `kFlatLiftCompIso` given by a monoidal isomorphism is monoidal. -/
theorem isMonoidal_kFlatLiftCompIso_hom (γ : F ⋙ G ≅ H) [NatTrans.IsMonoidal γ.hom] :
    letI := kFlatLiftMonoidal F hF
    letI := kFlatLiftMonoidal G hG
    letI := kFlatLiftMonoidal H hH
    NatTrans.IsMonoidal (kFlatLiftCompIso hF hG hH γ).hom :=
  let := mapHomotopyCategoryMonoidal F
  let := mapHomotopyCategoryMonoidal G
  let := mapHomotopyCategoryMonoidal H
  have := isMonoidal_mapHomotopyCategoryCompIso_hom γ
  ObjectProperty.isMonoidal_lift_comp _ _ _ _ _ _
    (Functor.mapHomotopyCategoryCompIso γ (ComplexShape.up ℤ)).hom _ (fun _ ↦ rfl)

variable [BraidedCategory (CochainComplex A₁ ℤ)] [BraidedCategory (CochainComplex A₂ ℤ)]
  [BraidedCategory (CochainComplex A₃ ℤ)]
  [HasDerivedCategory.{w₁} A₁] [HasDerivedCategory.{w₂} A₂] [HasDerivedCategory.{w₃} A₃]
  (hres₁ : ∀ K : CochainComplex A₁ ℤ, ∃ (P : CochainComplex A₁ ℤ) (f : P ⟶ K),
    _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A₁) P ∧ QuasiIso f)
  (hres₂ : ∀ K : CochainComplex A₂ ℤ, ∃ (P : CochainComplex A₂ ℤ) (f : P ⟶ K),
    _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A₂) P ∧ QuasiIso f)
  (hres₃ : ∀ K : CochainComplex A₃ ℤ, ∃ (P : CochainComplex A₃ ℤ) (f : P ⟶ K),
    _root_.CochainComplex.KFlatBifunctor.KFlat (curriedTensor A₃) P ∧ QuasiIso f)
  (ΦF : DerivedCategory A₁ ⥤ DerivedCategory A₂) (ΦG : DerivedCategory A₂ ⥤ DerivedCategory A₃)
  (ΦH : DerivedCategory A₁ ⥤ DerivedCategory A₃)
  (eF : kFlatQ (curriedTensor A₁) ⋙ ΦF ≅ kFlatLift F hF ⋙ kFlatQ (curriedTensor A₂))
  (eG : kFlatQ (curriedTensor A₂) ⋙ ΦG ≅ kFlatLift G hG ⋙ kFlatQ (curriedTensor A₃))
  (eH : kFlatQ (curriedTensor A₁) ⋙ ΦH ≅ kFlatLift H hH ⋙ kFlatQ (curriedTensor A₃))

/-- A transformation `c : Φ_F ⋙ Φ_G ⟶ Φ_H` that is given by a monoidal isomorphism `F ⋙ G ≅ H` on
K-flat complexes is monoidal. -/
theorem isMonoidal_derivedFunctorMonoidal_comp (γ : F ⋙ G ≅ H) [NatTrans.IsMonoidal γ.hom]
    (c : ΦF ⋙ ΦG ⟶ ΦH)
    (hc : ∀ X, c.app ((kFlatQ (curriedTensor A₁)).obj X) ≫ eH.hom.app X =
      ΦG.map (eF.hom.app X) ≫ eG.hom.app ((kFlatLift F hF).obj X) ≫
        (kFlatQ (curriedTensor A₃)).map ((kFlatLiftCompIso hF hG hH γ).hom.app X)) :
    letI := derivedMonoidal A₁ hres₁
    letI := derivedMonoidal A₂ hres₂
    letI := derivedMonoidal A₃ hres₃
    letI := derivedFunctorMonoidal F hF hres₁ hres₂ ΦF eF
    letI := derivedFunctorMonoidal G hG hres₂ hres₃ ΦG eG
    letI := derivedFunctorMonoidal H hH hres₁ hres₃ ΦH eH
    NatTrans.IsMonoidal c := by
  let := kFlatQ_isLocalization (curriedTensor A₁) hres₁
  let := kFlatQ_isLocalization (curriedTensor A₂) hres₂
  let := kFlatQ_isLocalization (curriedTensor A₃) hres₃
  let := kFlatLiftMonoidal F hF
  let := kFlatLiftMonoidal G hG
  let := kFlatLiftMonoidal H hH
  let := derivedFunctorLifting F hF hres₁ hres₂ ΦF eF
  let := derivedFunctorLifting G hG hres₂ hres₃ ΦG eG
  let := derivedFunctorLifting H hH hres₁ hres₃ ΦH eH
  let : (derivedFunctorLocalized hres₁ hres₂ ΦF).Monoidal :=
    derivedFunctorMonoidal F hF hres₁ hres₂ ΦF eF
  let : (derivedFunctorLocalized hres₂ hres₃ ΦG).Monoidal :=
    derivedFunctorMonoidal G hG hres₂ hres₃ ΦG eG
  let : (derivedFunctorLocalized hres₁ hres₃ ΦH).Monoidal :=
    derivedFunctorMonoidal H hH hres₁ hres₃ ΦH eH
  have := isMonoidal_kFlatLiftCompIso_hom hF hG hH γ
  have := Localization.essSurj (Localization.Monoidal.toMonoidalCategory (kFlatQ (curriedTensor A₁))
      (kFlatQuasiIso (curriedTensor A₁)) (Iso.refl ((kFlatQ (curriedTensor A₁)).obj (𝟙_ _))))
    (kFlatQuasiIso (curriedTensor A₁))
  exact NatTrans.IsMonoidal.of_comp_lifting (Localization.Monoidal.toMonoidalCategory
      (kFlatQ (curriedTensor A₁)) (kFlatQuasiIso (curriedTensor A₁))
      (Iso.refl ((kFlatQ (curriedTensor A₁)).obj (𝟙_ _))))
    (derivedFunctorLifting F hF hres₁ hres₂ ΦF eF).iso
    (derivedFunctorLifting G hG hres₂ hres₃ ΦG eG).iso
    (derivedFunctorLifting H hH hres₁ hres₃ ΦH eH).iso
    (kFlatLiftCompIso hF hG hH γ).hom c hc

end KFlat

end CochainComplex.KFlatMonoidal

