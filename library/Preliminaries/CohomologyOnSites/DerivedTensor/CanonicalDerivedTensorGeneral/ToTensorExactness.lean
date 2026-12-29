/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/ConstructibleComplexes/CanonicalDerivedTensorGeneral/ToTensorExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.CanonicalDerivedTensorGeneral.DerivedTensorBifunctor

/-!
# The canonical map to the total tensor product, and exactness at three universes

The canonical natural map `DCAG.SheafOfModules.toTensorGeneral` from the derived tensor
bifunctor to the ordinary total tensor product, the derived tensor product
`DCAG.SheafOfModules.derivedTensorProductOfExactGeneral` built from exactness in each variable
and the commutation of that map with the shifts,
and the reduction of that exactness to K-flat objects.
-/

/-! ### The canonical map to the ordinary total tensor product -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe c v w d

namespace DCAG.SheafOfModules

variable (X : AlgebraicGeometry.RingedSite.{c, v, w})
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{c, v, w, w, w} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{c, v, w, w, w} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, v, w} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctorReg K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-- A chosen K-flat resolution of a complex of sheaves of modules. -/
def kFlatResGeneral
    (K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ :=
  (exists_kFlat_quasiIso_general X K).choose

/-- The augmentation of the chosen K-flat resolution. -/
def kFlatResMapGeneral
    (K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    kFlatResGeneral X K ⟶ K :=
  (exists_kFlat_quasiIso_general X K).choose_spec.choose

/-- The chosen K-flat resolution is K-flat. -/
theorem isKFlat_kFlatRes_general
    (K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    IsKFlat X.O (kFlatResGeneral X K) :=
  (exists_kFlat_quasiIso_general X K).choose_spec.choose_spec.1

/-- The augmentation of the chosen K-flat resolution is a quasi-isomorphism. -/
instance quasiIso_kFlatResMap_general
    (K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    QuasiIso (kFlatResMapGeneral X K) :=
  (exists_kFlat_quasiIso_general X K).choose_spec.choose_spec.2

variable [HasDerivedCategory.{d}
  (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, v, w} X.O))]

attribute [local instance] kFlatQ_isLocalization_general derivedTensorBifunctorLiftingGeneral

section Comparison

/-- The comparison isomorphism is natural in the K-flat variable alone. -/
theorem kFlatComparison_naturality_left_general
    {A B L : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hA : IsKFlat X.O A) (hB : IsKFlat X.O B) (c : A ⟶ B) :
    ((derivedTensorBifunctorGeneral X).map (DerivedCategory.Q.map c)).app
          (DerivedCategory.Q.obj L) ≫ (kFlatComparisonGeneral X B hB L).hom =
      (kFlatComparisonGeneral X A hA L).hom ≫
        DerivedCategory.Q.map (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map c).app L) := by
  simpa using kFlatComparison_naturality_general X hA hB c (𝟙 L)

end Comparison

/-- The isomorphism of derived tensor products induced by the chosen K-flat resolution of the
first factor. -/
instance isIso_derivedTensor_map_kFlatResMap_general
    (K L : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    IsIso (((derivedTensorBifunctorGeneral X).map
      (DerivedCategory.Q.map (kFlatResMapGeneral X K))).app (DerivedCategory.Q.obj L)) := by
  have : IsIso (DerivedCategory.Q.map (kFlatResMapGeneral X K)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  infer_instance

/-- The canonical map from the derived tensor product to the ordinary total tensor product.
It is defined through the chosen K-flat resolution of the first factor;
`toTensor_comp_of_kFlat_general` shows that any map out of a K-flat complex computes it. -/
def toTensorGeneral
    (K L : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    ((derivedTensorBifunctorGeneral X).obj (DerivedCategory.Q.obj K)).obj
        (DerivedCategory.Q.obj L) ⟶
      DerivedCategory.Q.obj (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).obj K).obj L) :=
  inv (((derivedTensorBifunctorGeneral X).map
      (DerivedCategory.Q.map (kFlatResMapGeneral X K))).app (DerivedCategory.Q.obj L)) ≫
    (kFlatComparisonGeneral X (kFlatResGeneral X K) (isKFlat_kFlatRes_general X K) L).hom ≫
    DerivedCategory.Q.map
      (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map (kFlatResMapGeneral X K)).app L)

/-- The defining property of `toTensorGeneral`, for the chosen resolution. -/
theorem toTensor_comp_kFlatResMap_general
    (K L : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    ((derivedTensorBifunctorGeneral X).map
          (DerivedCategory.Q.map (kFlatResMapGeneral X K))).app (DerivedCategory.Q.obj L) ≫
        toTensorGeneral X K L =
      (kFlatComparisonGeneral X (kFlatResGeneral X K) (isKFlat_kFlatRes_general X K) L).hom ≫
        DerivedCategory.Q.map
          (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map
            (kFlatResMapGeneral X K)).app L) := by
  rw [toTensorGeneral, IsIso.hom_inv_id_assoc]

/-- **The defining property of `toTensorGeneral`.** For *any* map `a : A ⟶ K` out of a K-flat
complex `A`, precomposing `toTensorGeneral` with the induced map of derived tensor products gives
the comparison at `A` followed by the ordinary total tensor of `a`. In particular the value of
`toTensorGeneral` does not depend on the chosen resolution. -/
theorem toTensor_comp_of_kFlat_general
    {A K : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hA : IsKFlat X.O A) (a : A ⟶ K)
    (L : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    ((derivedTensorBifunctorGeneral X).map (DerivedCategory.Q.map a)).app
          (DerivedCategory.Q.obj L) ≫ toTensorGeneral X K L =
      (kFlatComparisonGeneral X A hA L).hom ≫
        DerivedCategory.Q.map (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map a).app L) := by
  obtain ⟨hsat, _⟩ := quasiIso_isSaturated_and_isCompatibleWithTriangulation.{c, v, w} X.O
  have := hsat.hasRightCalculusOfFractions
  obtain ⟨ψ, hψ⟩ := MorphismProperty.HasRightCalculusOfFractions.exists_rightFraction
    (W := HomotopyCategory.quasiIso
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (ComplexShape.up ℤ))
    (MorphismProperty.LeftFraction.mk
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map a)
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (kFlatResMapGeneral X K))
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 (quasiIso_kFlatResMap_general X K)))
  have hψ' : ψ.s ≫ (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map a =
      ψ.f ≫ (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (kFlatResMapGeneral X K) := hψ
  obtain ⟨W', ρ, hW', hρ⟩ := exists_kFlat_quasiIso_general X ψ.X'.as
  obtain ⟨s₀, hs₀⟩ := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map_surjective ψ.s
  obtain ⟨f₀, hf₀⟩ := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map_surjective ψ.f
  have hs₀Q : QuasiIso s₀ := by
    refine (HomotopyCategory.quotient_map_mem_quasiIso_iff s₀).1 ?_
    rw [hs₀]
    exact ψ.hs
  obtain ⟨w, v, hwQ, hsq⟩ : ∃ (w : W' ⟶ A) (v : W' ⟶ kFlatResGeneral X K), QuasiIso w ∧
      (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (w ≫ a) =
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (v ≫ kFlatResMapGeneral X K) := by
    have hρQ : QuasiIso ρ := hρ
    refine ⟨ρ ≫ s₀, ρ ≫ f₀, inferInstance, ?_⟩
    have h1 : (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (s₀ ≫ a) =
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (f₀ ≫ kFlatResMapGeneral X K) := by
      rw [Functor.map_comp, Functor.map_comp, hs₀, hf₀]
      exact hψ'
    rw [Category.assoc, Category.assoc, Functor.map_comp _ ρ (s₀ ≫ a),
      Functor.map_comp _ ρ (f₀ ≫ kFlatResMapGeneral X K), h1]
  have htot : DerivedCategory.Q.map
        (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map (w ≫ a)).app L) =
      DerivedCategory.Q.map
        (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map
          (v ≫ kFlatResMapGeneral X K)).app L) := by
    refine DerivedCategory.Q_map_eq_of_homotopy _ (HomotopyCategory.homotopyOfEq _ _ ?_)
    have e : ∀ f : W' ⟶ K,
        (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
            (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map f).app L) =
          (DCAG.SheafOfModules.Tensor.Reduction.bifunctorPhiR
              (DCAG.SheafOfModules.Tensor.sheafTensor X.O) L).map
            ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map f) := fun _ ↦ rfl
    rw [e, e, hsq]
  have hQ : DerivedCategory.Q.map (w ≫ a) =
      DerivedCategory.Q.map (v ≫ kFlatResMapGeneral X K) :=
    DerivedCategory.Q_map_eq_of_homotopy _ (HomotopyCategory.homotopyOfEq _ _ hsq)
  have hwIso : IsIso (DerivedCategory.Q.map w) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hwQ
  have key₂ : ((derivedTensorBifunctorGeneral X).map
        (DerivedCategory.Q.map w)).app (DerivedCategory.Q.obj L) ≫
      (kFlatComparisonGeneral X A hA L).hom ≫
        DerivedCategory.Q.map (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map a).app L) =
      (kFlatComparisonGeneral X W' hW' L).hom ≫
        DerivedCategory.Q.map
          (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map (w ≫ a)).app L) := by
    rw [← Category.assoc, kFlatComparison_naturality_left_general X hW' hA w, Category.assoc,
      ← Functor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp]
  have key₁ : ((derivedTensorBifunctorGeneral X).map
        (DerivedCategory.Q.map w)).app (DerivedCategory.Q.obj L) ≫
      ((derivedTensorBifunctorGeneral X).map (DerivedCategory.Q.map a)).app
          (DerivedCategory.Q.obj L) ≫ toTensorGeneral X K L =
      (kFlatComparisonGeneral X W' hW' L).hom ≫
        DerivedCategory.Q.map
          (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map
            (v ≫ kFlatResMapGeneral X K)).app L) := by
    rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, hQ,
      Functor.map_comp, Functor.map_comp, NatTrans.comp_app, Category.assoc,
      toTensor_comp_kFlatResMap_general X K L, ← Category.assoc,
      kFlatComparison_naturality_left_general X hW' (isKFlat_kFlatRes_general X K) v,
      Category.assoc, ← Functor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp]
  rw [← cancel_epi (((derivedTensorBifunctorGeneral X).map
    (DerivedCategory.Q.map w)).app (DerivedCategory.Q.obj L)), key₁, key₂, htot]

/-- The comparison isomorphism is natural in the arbitrary variable alone. -/
theorem kFlatComparison_naturality_right_general
    {A L L' : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hA : IsKFlat X.O A) (g : L ⟶ L') :
    ((derivedTensorBifunctorGeneral X).obj (DerivedCategory.Q.obj A)).map
          (DerivedCategory.Q.map g) ≫ (kFlatComparisonGeneral X A hA L').hom =
      (kFlatComparisonGeneral X A hA L).hom ≫
        DerivedCategory.Q.map (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).obj A).map g) := by
  simpa using kFlatComparison_naturality_general X hA hA (𝟙 A) g

/-- **Naturality of the canonical map** in both complexes, with no K-flatness hypothesis. -/
theorem toTensor_naturality_general
    {K K' L L' : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    ((derivedTensorBifunctorGeneral X).map (DerivedCategory.Q.map f)).app
          (DerivedCategory.Q.obj L) ≫
        ((derivedTensorBifunctorGeneral X).obj (DerivedCategory.Q.obj K')).map
          (DerivedCategory.Q.map g) ≫
        toTensorGeneral X K' L' =
      toTensorGeneral X K L ≫
        DerivedCategory.Q.map (((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map f).app L ≫
          ((DCAG.SheafOfModules.Tensor.tensorComplex X.O).obj K').map g) := by
  have hP := isKFlat_kFlatRes_general X K
  have hcomplex :
      ((DCAG.SheafOfModules.Tensor.tensorComplex X.O).obj (kFlatResGeneral X K)).map g ≫
        ((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map (kFlatResMapGeneral X K ≫ f)).app L' =
      ((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map (kFlatResMapGeneral X K)).app L ≫
        ((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map f).app L ≫
        ((DCAG.SheafOfModules.Tensor.tensorComplex X.O).obj K').map g := by
    rw [Functor.map_comp, NatTrans.comp_app,
      ← Category.assoc, ((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map (kFlatResMapGeneral X
        K)).naturality g,
      Category.assoc, ((DCAG.SheafOfModules.Tensor.tensorComplex X.O).map f).naturality g]
  rw [← cancel_epi (((derivedTensorBifunctorGeneral X).map
    (DerivedCategory.Q.map (kFlatResMapGeneral X K))).app (DerivedCategory.Q.obj L))]
  rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
    ← Category.assoc,
    ← ((derivedTensorBifunctorGeneral X).map
      (DerivedCategory.Q.map (kFlatResMapGeneral X K ≫ f))).naturality (DerivedCategory.Q.map g),
    Category.assoc,
    toTensor_comp_of_kFlat_general X hP (kFlatResMapGeneral X K ≫ f) L',
    ← Category.assoc, kFlatComparison_naturality_right_general X hP g, Category.assoc,
    ← Functor.map_comp, ← Category.assoc,
    toTensor_comp_of_kFlat_general X hP (kFlatResMapGeneral X K) L,
    Category.assoc, ← Functor.map_comp, hcomplex]

end DCAG.SheafOfModules

end

/-! ### The derived tensor product from its exactness -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe c v w d

namespace DCAG.SheafOfModules

variable (X : AlgebraicGeometry.RingedSite.{c, v, w})
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{c, v, w, w, w} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{c, v, w, w, w} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, v, w} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctorReg K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]
  [HasDerivedCategory.{d}
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, v, w} X.O))]

attribute [local instance] kFlatQ_isLocalization_general derivedTensorBifunctorLiftingGeneral

/-- The canonical map `Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` of Stacks 0FPH,
`DCAG.SheafOfModules.toTensorGeneral`, as a natural transformation of curried bifunctors on
complexes. -/
def toTensorCurriedGeneral :
    DerivedCategory.Q ⋙ derivedTensorBifunctorGeneral X ⋙
        (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      DCAG.SheafOfModules.Tensor.tensorComplex X.O ⋙
        (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q :=
  DCAG.DerivedTensor.curriedToTotal DerivedCategory.Q (derivedTensorBifunctorGeneral X)
    (DCAG.SheafOfModules.Tensor.tensorComplex X.O) (toTensorGeneral X)
    (fun f L ↦ by
      have h := toTensor_naturality_general X f (𝟙 L)
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
      exact h)
    (fun K _ _ g ↦ by
      have h := toTensor_naturality_general X (𝟙 K) g
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
      exact h)

@[simp]
theorem toTensorCurriedGeneral_app_app
    (K L : CochainComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    ((toTensorCurriedGeneral X).app K).app L = toTensorGeneral X K L :=
  rfl

end DCAG.SheafOfModules

end

/-! ### Exactness in each variable -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe c v w d

namespace DCAG.SheafOfModules

variable (X : AlgebraicGeometry.RingedSite.{c, v, w})
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{c, v, w, w, w} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{c, v, w, w, w} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, v, w} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctorReg K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]
  [HasDerivedCategory.{d}
    (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, v, w} X.O))]

attribute [local instance] kFlatQ_isLocalization_general derivedTensorBifunctorLiftingGeneral

omit [HasDerivedCategory.{d}
  (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, v, w} X.O))] in
/-- The quasi-isomorphisms between K-flat objects of the homotopy category admit a left
calculus of fractions, being the class generated by the acyclic K-flat objects. -/
theorem kFlatQuasiIso_hasLeftCalculusOfFractions_general :
    (kFlatQuasiIso.{c, v, w} X.O).HasLeftCalculusOfFractions := by
  have h : kFlatQuasiIso.{c, v, w} X.O =
      ((HomotopyCategory.subcategoryAcyclic
        (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).inverseImage
          (kFlatObjects.{c, v, w} X.O).ι).trW := by
    ext Y Z f
    change HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)
      ((kFlatObjects X.O).ι.map f) ↔ _
    rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    exact ((HomotopyCategory.subcategoryAcyclic
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).inverseImage_trW_iff
        (kFlatObjects X.O).ι f).symm
  rw [h]
  infer_instance

attribute [local instance] kFlatQuasiIso_hasLeftCalculusOfFractions_general

/-- The localization of the K-flat objects onto the derived category is essentially surjective
on arrows. -/
theorem kFlatQ_mapArrow_essSurj_general : (kFlatQGeneral.{c, v, w, d} X).mapArrow.EssSurj :=
  Localization.essSurj_mapArrow (kFlatQGeneral X) (kFlatQuasiIso X.O)

end DCAG.SheafOfModules

end
