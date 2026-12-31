/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/KoszulSymmetric.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# The symmetric monoidal structure on cochain complexes

Let `C` be a symmetric monoidal preadditive category such that Mathlib's monoidal structure on
`CochainComplex C ℤ` exists. The isomorphism `K^p ⊗ L^q ≅ L^q ⊗ K^p` of `C` with the sign
`(-1)^(p q)` makes `CochainComplex C ℤ` symmetric monoidal.

## Main definitions

* `CochainComplex.koszulBraiding`: the braiding `K ⊗ L ≅ L ⊗ K`.
* `CochainComplex.symmetricCategory`: the symmetric monoidal structure. It is a definition and no
  instance.

## Main results

* `CochainComplex.ιTensorObj_koszulBraiding`: the braiding on the summand `K^p ⊗ L^q`.

## References

* [Stacks Project, Tag 0FNI](https://stacks.math.columbia.edu/tag/0FNI)
* [Stacks Project, Tag 0GWR](https://stacks.math.columbia.edu/tag/0GWR)
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

/-! ## Whiskering and integral units -/

/-- Whiskering on the right commutes with signs. -/
lemma units_smul_whiskerRight (s : ℤˣ) {X Y Z : C} (f : X ⟶ Y) :
    (s • f) ▷ Z = s • (f ▷ Z) := by
  change (tensorRight Z).map (s • f) = s • (tensorRight Z).map f
  exact Functor.map_units_smul (tensorRight Z) s f

/-- Whiskering on the left commutes with signs. -/
lemma units_smul_whiskerLeft (s : ℤˣ) {X Y Z : C} (f : X ⟶ Y) :
    Z ◁ (s • f) = s • (Z ◁ f) := by
  change (tensorLeft Z).map (s • f) = s • (tensorLeft Z).map f
  exact Functor.map_units_smul (tensorLeft Z) s f

variable [HasZeroObject C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-! ## The homogeneous summands of a tensor product of complexes -/

/-- The morphism `f ▷ M` on the summand `K^i ⊗ M^j`. -/
@[reassoc]
lemma ιTensorObj_whiskerRight {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (M : CochainComplex C ℤ) (i j n : ℤ) (h : i + j = n) :
    HomologicalComplex.ιTensorObj K M i j n h ≫ (f ▷ M).f n =
      f.f i ▷ M.X j ≫ HomologicalComplex.ιTensorObj L M i j n h := by
  change HomologicalComplex.ιTensorObj K M i j n h ≫
    (HomologicalComplex.tensorHom f (𝟙 M)).f n = _
  rw [HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.id_f,
    CategoryTheory.Functor.map_id, Category.id_comp, curriedTensor_map_app]

/-- The morphism `K ◁ f` on the summand `K^i ⊗ L^j`. -/
@[reassoc]
lemma ιTensorObj_whiskerLeft (K : CochainComplex C ℤ) {L M : CochainComplex C ℤ}
    (f : L ⟶ M) (i j n : ℤ) (h : i + j = n) :
    HomologicalComplex.ιTensorObj K L i j n h ≫ (K ◁ f).f n =
      K.X i ◁ f.f j ≫ HomologicalComplex.ιTensorObj K M i j n h := by
  change HomologicalComplex.ιTensorObj K L i j n h ≫
    (HomologicalComplex.tensorHom (𝟙 K) f).f n = _
  rw [HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.id_f,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, curriedTensor_obj_map]

open ComplexShape in
/-- The inclusion of the summand `K^p ⊗ L^q ⊗ M^r` of `(K ⊗ L) ⊗ M`. -/
@[reassoc]
lemma mapBifunctor₁₂_ι_eq (K L M : CochainComplex C ℤ) (p q r m n : ℤ) (hm : p + q = m)
    (hn : m + r = n) (h : ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (p, q, r) = n) :
    HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor C) (curriedTensor C) K L M
        (up ℤ) (up ℤ) p q r n h =
      HomologicalComplex.ιTensorObj K L p q m hm ▷ M.X r ≫
        HomologicalComplex.ιTensorObj (K ⊗ L) M m r n hn :=
  HomologicalComplex.mapBifunctor₁₂.ι_eq (F₁₂ := curriedTensor C) (G := curriedTensor C)
    K L M (up ℤ) (up ℤ) p q r m n hm hn

open ComplexShape in
/-- The inclusion of the summand `K^p ⊗ L^q ⊗ M^r` of `K ⊗ (L ⊗ M)`. -/
@[reassoc]
lemma mapBifunctor₂₃_ι_eq (K L M : CochainComplex C ℤ) (p q r m n : ℤ) (hm : q + r = m)
    (hn : p + m = n) (h : ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (p, q, r) = n) :
    HomologicalComplex.mapBifunctor₂₃.ι (curriedTensor C) (curriedTensor C) K L M
        (up ℤ) (up ℤ) (up ℤ) p q r n h =
      K.X p ◁ HomologicalComplex.ιTensorObj L M q r m hm ≫
        HomologicalComplex.ιTensorObj K (L ⊗ M) p m n hn :=
  HomologicalComplex.mapBifunctor₂₃.ι_eq (F := curriedTensor C) (G₂₃ := curriedTensor C)
    K L M (up ℤ) (up ℤ) (up ℤ) p q r m n hm hn

open ComplexShape in
/-- The associator on the summand `K^p ⊗ L^q ⊗ M^r`. -/
@[reassoc]
lemma mapBifunctor₁₂_ι_comp_associator (K L M : CochainComplex C ℤ) (p q r n : ℤ)
    (h : ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (p, q, r) = n) :
    HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor C) (curriedTensor C) K L M
        (up ℤ) (up ℤ) p q r n h ≫ (α_ K L M).hom.f n =
      (α_ (K.X p) (L.X q) (M.X r)).hom ≫
        HomologicalComplex.mapBifunctor₂₃.ι (curriedTensor C) (curriedTensor C) K L M
          (up ℤ) (up ℤ) (up ℤ) p q r n h := by
  have hα : (α_ K L M).hom.f n =
      (HomologicalComplex.mapBifunctorAssociatorX (curriedAssociatorNatIso C) K L M
        (up ℤ) (up ℤ) (up ℤ) n).hom := rfl
  rw [hα, HomologicalComplex.ι_mapBifunctorAssociatorX_hom]
  simp only [CategoryTheory.MonoidalCategory.curriedAssociatorNatIso_hom_app_app_app]

variable [SymmetricCategory C]

/-! ## The Koszul braiding -/

/-- The product of the signs `(-1)^a` and `(-1)^b` is `(-1)^c` for `a + b = c`. -/
private lemma negOnePow_mul_eq {a b c : ℤ} (h : a + b = c) :
    (a.negOnePow : ℤˣ) * b.negOnePow = c.negOnePow := by
  rw [← Int.negOnePow_add, h]

/-- The braiding in degree `n`: on the summand `K^p ⊗ L^q` it is the braiding of `C` with the sign
`(-1)^(p q)`. -/
noncomputable def koszulBraidingX (K L : CochainComplex C ℤ) (n : ℤ) :
    (K ⊗ L).X n ≅ (L ⊗ K).X n where
  hom := HomologicalComplex.mapBifunctorDesc (fun p q h ↦
    ((p * q).negOnePow : ℤˣ) • ((β_ (K.X p) (L.X q)).hom ≫
      HomologicalComplex.ιTensorObj L K q p n (by simpa [add_comm] using h)))
  inv := HomologicalComplex.mapBifunctorDesc (fun q p h ↦
    ((p * q).negOnePow : ℤˣ) • ((β_ (L.X q) (K.X p)).hom ≫
      HomologicalComplex.ιTensorObj K L p q n (by simpa [add_comm] using h)))
  hom_inv_id := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro p q h
    simp only [HomologicalComplex.ι_mapBifunctorDesc_assoc, Linear.units_smul_comp,
      Category.assoc, HomologicalComplex.ι_mapBifunctorDesc, Linear.comp_units_smul,
      smul_smul, SymmetricCategory.symmetry_assoc]
    rw [← Int.negOnePow_add, show p * q + p * q = 2 * (p * q) by ring,
      Int.negOnePow_two_mul, one_smul]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro q p h
    simp only [HomologicalComplex.ι_mapBifunctorDesc_assoc, Linear.units_smul_comp,
      Category.assoc, HomologicalComplex.ι_mapBifunctorDesc, Linear.comp_units_smul,
      smul_smul, SymmetricCategory.symmetry_assoc]
    rw [← Int.negOnePow_add, show p * q + p * q = 2 * (p * q) by ring,
      Int.negOnePow_two_mul, one_smul]
    exact (Category.comp_id _).symm

omit [HasZeroObject C] [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [SymmetricCategory C] in
/-- The first part of the differential of `K ⊗ L` on the summand `K^p ⊗ L^q`. -/
private lemma d₁_eq_up (K L : CochainComplex C ℤ) (p q m : ℤ) (h : p + 1 + q = m) :
    HomologicalComplex.mapBifunctor.d₁ K L (curriedTensor C) (ComplexShape.up ℤ) p q m =
      K.d p (p + 1) ▷ L.X q ≫ HomologicalComplex.ιTensorObj K L (p + 1) q m h := by
  have hp : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
  rw [HomologicalComplex.mapBifunctor.d₁_eq (K₁ := K) (K₂ := L) (F := curriedTensor C)
    (c := ComplexShape.up ℤ) (i₁' := p + 1) hp q m h]
  simp

omit [HasZeroObject C] [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [SymmetricCategory C] in
/-- The second part of the differential of `K ⊗ L` on the summand `K^p ⊗ L^q`. -/
private lemma d₂_eq_up (K L : CochainComplex C ℤ) (p q m : ℤ) (h : p + (q + 1) = m) :
    HomologicalComplex.mapBifunctor.d₂ K L (curriedTensor C) (ComplexShape.up ℤ) p q m =
      p.negOnePow • (K.X p ◁ L.d q (q + 1) ≫
        HomologicalComplex.ιTensorObj K L p (q + 1) m h) := by
  have hq : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
  rw [HomologicalComplex.mapBifunctor.d₂_eq (K₁ := K) (K₂ := L) (F := curriedTensor C)
    (c := ComplexShape.up ℤ) p (i₂' := q + 1) hq m h]
  simp

/-- The braiding is compatible with the differentials. -/
lemma koszulBraidingX_hom_comm (K L : CochainComplex C ℤ) (n m : ℤ)
    (hnm : (ComplexShape.up ℤ).Rel n m) :
    (koszulBraidingX K L n).hom ≫ (L ⊗ K).d n m =
      (K ⊗ L).d n m ≫ (koszulBraidingX K L m).hom := by
  change (koszulBraidingX K L n).hom ≫
      (HomologicalComplex.mapBifunctor L K (curriedTensor C) (ComplexShape.up ℤ)).d n m =
    (HomologicalComplex.mapBifunctor K L (curriedTensor C) (ComplexShape.up ℤ)).d n m ≫
      (koszulBraidingX K L m).hom
  simp only [HomologicalComplex.mapBifunctor.d_eq]
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  have hsum : p + q = n := h
  have hm : n + 1 = m := hnm
  simp only [Preadditive.comp_add, Preadditive.add_comp,
    HomologicalComplex.mapBifunctor.ι_D₁_assoc, HomologicalComplex.mapBifunctor.ι_D₂_assoc]
  simp only [koszulBraidingX, HomologicalComplex.ι_mapBifunctorDesc_assoc,
    Linear.units_smul_comp, Category.assoc, HomologicalComplex.mapBifunctor.ι_D₁,
    HomologicalComplex.mapBifunctor.ι_D₂]
  rw [d₁_eq_up L K q p m (by lia), d₂_eq_up L K q p m (by lia), d₁_eq_up K L p q m (by lia),
    d₂_eq_up K L p q m (by lia)]
  simp only [Linear.comp_units_smul, Category.assoc, HomologicalComplex.ι_mapBifunctorDesc,
    BraidedCategory.braiding_naturality_left_assoc, Linear.units_smul_comp,
    BraidedCategory.braiding_naturality_right_assoc]
  simp only [smul_smul]
  have hsign₁ : (p * q).negOnePow * q.negOnePow = ((p + 1) * q).negOnePow :=
    negOnePow_mul_eq (by ring)
  have hsign₂ : (p * q).negOnePow = p.negOnePow * (p * (q + 1)).negOnePow := by
    rw [mul_comm p.negOnePow, ← Int.negOnePow_sub]
    congr 1
    ring
  rw [hsign₁, hsign₂]
  abel

/-- The braiding `K ⊗ L ≅ L ⊗ K`. -/
noncomputable def koszulBraiding (K L : CochainComplex C ℤ) : K ⊗ L ≅ L ⊗ K :=
  HomologicalComplex.Hom.isoOfComponents (koszulBraidingX K L) (koszulBraidingX_hom_comm K L)

/-- The braiding on the summand `K^p ⊗ L^q` is the braiding of `C` with the sign `(-1)^(p q)`. -/
@[reassoc]
lemma ιTensorObj_koszulBraiding (K L : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj K L p q n h ≫ (koszulBraiding K L).hom.f n =
      ((p * q).negOnePow : ℤˣ) • ((β_ (K.X p) (L.X q)).hom ≫
        HomologicalComplex.ιTensorObj L K q p n (by simpa [add_comm] using h)) := by
  simp [koszulBraiding, koszulBraidingX]

/-- The braiding of `C` is compatible with the inclusion of a summand of `L ⊗ M`. -/
@[reassoc]
lemma whiskerLeft_ιTensorObj_comp_braiding (K L M : CochainComplex C ℤ) (p q r m : ℤ)
    (hm : q + r = m) :
    K.X p ◁ HomologicalComplex.ιTensorObj L M q r m hm ≫
        (β_ (K.X p) ((L ⊗ M).X m)).hom =
      (β_ (K.X p) (L.X q ⊗ M.X r)).hom ≫
        HomologicalComplex.ιTensorObj L M q r m hm ▷ K.X p :=
  BraidedCategory.braiding_naturality_right _ _

/-- The braiding of `K` and `L` on the summand `K^p ⊗ L^q`, tensored with `M^r` on the right. -/
@[reassoc]
lemma whiskerRight_ιTensorObj_comp_braiding (K L M : CochainComplex C ℤ) (p q r m : ℤ)
    (hm : p + q = m) :
    HomologicalComplex.ιTensorObj K L p q m hm ▷ M.X r ≫
        (koszulBraiding K L).hom.f m ▷ M.X r =
      ((p * q).negOnePow : ℤˣ) • ((β_ (K.X p) (L.X q)).hom ▷ M.X r ≫
        HomologicalComplex.ιTensorObj L K q p m (by lia) ▷ M.X r) := by
  rw [← MonoidalCategory.comp_whiskerRight, ιTensorObj_koszulBraiding,
    units_smul_whiskerRight, MonoidalCategory.comp_whiskerRight]

/-- The braiding of `K` and `M` on the summand `K^p ⊗ M^r`, tensored with `L^q` on the left. -/
@[reassoc]
lemma ιTensorObj_comp_whiskerLeft_braiding (K L M : CochainComplex C ℤ) (p q r m : ℤ)
    (hm : p + r = m) :
    L.X q ◁ HomologicalComplex.ιTensorObj K M p r m hm ≫
        L.X q ◁ (koszulBraiding K M).hom.f m =
      ((p * r).negOnePow : ℤˣ) • (L.X q ◁ (β_ (K.X p) (M.X r)).hom ≫
        L.X q ◁ HomologicalComplex.ιTensorObj M K r p m (by lia)) := by
  rw [← MonoidalCategory.whiskerLeft_comp, ιTensorObj_koszulBraiding,
    units_smul_whiskerLeft, MonoidalCategory.whiskerLeft_comp]

/-! ## The hexagon identities and the symmetry -/

open ComplexShape in
/-- The left side of the first hexagon identity on the summand `K^p ⊗ L^q ⊗ M^r`. -/
lemma koszulBraiding_hexagon_forward_lhs (K L M : CochainComplex C ℤ) (p q r n : ℤ)
    (hn : p + q + r = n)
    (h : ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (p, q, r) = n)
    (hqpr : ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (q, r, p) = n) :
    HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor C) (curriedTensor C) K L M
        (up ℤ) (up ℤ) p q r n h ≫
      ((α_ K L M).hom ≫ (koszulBraiding K (L ⊗ M)).hom ≫ (α_ L M K).hom).f n =
    ((p * (q + r)).negOnePow : ℤˣ) • ((α_ (K.X p) (L.X q) (M.X r)).hom ≫
      (β_ (K.X p) (L.X q ⊗ M.X r)).hom ≫ (α_ (L.X q) (M.X r) (K.X p)).hom ≫
        HomologicalComplex.mapBifunctor₂₃.ι (curriedTensor C) (curriedTensor C) L M K
          (up ℤ) (up ℤ) (up ℤ) q r p n hqpr) := by
  simp only [HomologicalComplex.comp_f]
  rw [mapBifunctor₁₂_ι_comp_associator_assoc,
    mapBifunctor₂₃_ι_eq_assoc K L M p q r (q + r) n rfl (by lia) h,
    ιTensorObj_koszulBraiding_assoc]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
  rw [whiskerLeft_ιTensorObj_comp_braiding_assoc,
    ← mapBifunctor₁₂_ι_eq_assoc L M K q r p (q + r) n rfl (by lia) hqpr,
    mapBifunctor₁₂_ι_comp_associator]

open ComplexShape in
/-- The right side of the first hexagon identity on the summand `K^p ⊗ L^q ⊗ M^r`. -/
lemma koszulBraiding_hexagon_forward_rhs (K L M : CochainComplex C ℤ) (p q r n : ℤ)
    (hn : p + q + r = n)
    (h : ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (p, q, r) = n)
    (hqpr : ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (q, r, p) = n) :
    HomologicalComplex.mapBifunctor₁₂.ι (curriedTensor C) (curriedTensor C) K L M
        (up ℤ) (up ℤ) p q r n h ≫
      ((koszulBraiding K L).hom ▷ M ≫ (α_ L K M).hom ≫ L ◁ (koszulBraiding K M).hom).f n =
    ((p * q).negOnePow * (p * r).negOnePow : ℤˣ) •
      ((β_ (K.X p) (L.X q)).hom ▷ M.X r ≫ (α_ (L.X q) (K.X p) (M.X r)).hom ≫
        L.X q ◁ (β_ (K.X p) (M.X r)).hom ≫
          HomologicalComplex.mapBifunctor₂₃.ι (curriedTensor C) (curriedTensor C) L M K
            (up ℤ) (up ℤ) (up ℤ) q r p n hqpr) := by
  have hqpn : ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (q, p, r) = n :=
    show q + p + r = n by lia
  simp only [HomologicalComplex.comp_f]
  rw [mapBifunctor₁₂_ι_eq_assoc K L M p q r (p + q) n rfl (by lia) h,
    ιTensorObj_whiskerRight_assoc, whiskerRight_ιTensorObj_comp_braiding_assoc]
  simp only [Linear.units_smul_comp, Category.assoc]
  rw [← mapBifunctor₁₂_ι_eq_assoc L K M q p r (p + q) n (by lia) hn hqpn,
    mapBifunctor₁₂_ι_comp_associator_assoc,
    mapBifunctor₂₃_ι_eq_assoc L K M q p r (p + r) n (by lia) (by lia) hqpn,
    ιTensorObj_whiskerLeft, ιTensorObj_comp_whiskerLeft_braiding_assoc]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, smul_smul]
  rw [← mapBifunctor₂₃_ι_eq L M K q r p (p + r) n (by lia) (by lia) hqpr]

open ComplexShape in
/-- The first hexagon identity. -/
lemma koszulBraiding_hexagon_forward (K L M : CochainComplex C ℤ) :
    (α_ K L M).hom ≫ (koszulBraiding K (L ⊗ M)).hom ≫ (α_ L M K).hom =
      (koszulBraiding K L).hom ▷ M ≫ (α_ L K M).hom ≫ L ◁ (koszulBraiding K M).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor₁₂.hom_ext
  intro p q r h
  have hn : p + q + r = n := h
  have hqpr : ComplexShape.r (up ℤ) (up ℤ) (up ℤ) (up ℤ) (up ℤ) (q, r, p) = n :=
    show q + r + p = n by lia
  rw [koszulBraiding_hexagon_forward_lhs K L M p q r n hn h hqpr,
    koszulBraiding_hexagon_forward_rhs K L M p q r n hn h hqpr,
    (negOnePow_mul_eq (by ring) : (p * q).negOnePow * (p * r).negOnePow =
      (p * (q + r)).negOnePow).symm,
    reassoc_of% (BraidedCategory.hexagon_forward (K.X p) (L.X q) (M.X r))]

/-- The braiding is natural in the first variable. -/
lemma koszulBraiding_naturality_left {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (M : CochainComplex C ℤ) :
    f ▷ M ≫ (koszulBraiding L M).hom = (koszulBraiding K M).hom ≫ M ◁ f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [HomologicalComplex.comp_f]
  rw [ιTensorObj_whiskerRight_assoc, ιTensorObj_koszulBraiding,
    ιTensorObj_koszulBraiding_assoc]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
  rw [ιTensorObj_whiskerLeft, BraidedCategory.braiding_naturality_left_assoc]

/-- The braiding is natural in the second variable. -/
lemma koszulBraiding_naturality_right (K : CochainComplex C ℤ)
    {L M : CochainComplex C ℤ} (f : L ⟶ M) :
    K ◁ f ≫ (koszulBraiding K M).hom = (koszulBraiding K L).hom ≫ f ▷ K := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [HomologicalComplex.comp_f]
  rw [ιTensorObj_whiskerLeft_assoc, ιTensorObj_koszulBraiding,
    ιTensorObj_koszulBraiding_assoc]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc]
  rw [ιTensorObj_whiskerRight, BraidedCategory.braiding_naturality_right_assoc]

/-- The braiding is a symmetry. -/
lemma koszulBraiding_symmetry (K L : CochainComplex C ℤ) :
    (koszulBraiding K L).hom ≫ (koszulBraiding L K).hom = 𝟙 (K ⊗ L) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  rw [ιTensorObj_koszulBraiding_assoc, Linear.units_smul_comp, Category.assoc,
    ιTensorObj_koszulBraiding, Linear.comp_units_smul, smul_smul,
    SymmetricCategory.symmetry_assoc, ← Int.negOnePow_add,
    show p * q + q * p = 2 * (p * q) by ring, Int.negOnePow_two_mul, one_smul]
  exact (Category.comp_id _).symm

/-- The inverse of the braiding of `K` and `L` is the braiding of `L` and `K`. -/
lemma koszulBraiding_symm (K L : CochainComplex C ℤ) :
    (koszulBraiding K L).symm = koszulBraiding L K := by
  have h : koszulBraiding K L = (koszulBraiding L K).symm :=
    Iso.ext ((koszulBraiding L K).hom_comp_eq_id.mp (koszulBraiding_symmetry L K))
  simpa using congrArg Iso.symm h

variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]

/-- The second hexagon identity. -/
lemma koszulBraiding_hexagon_reverse (K L M : CochainComplex C ℤ) :
    (α_ K L M).inv ≫ (koszulBraiding (K ⊗ L) M).hom ≫ (α_ M K L).inv =
      K ◁ (koszulBraiding L M).hom ≫ (α_ K M L).inv ≫ (koszulBraiding K M).hom ▷ L := by
  have hf : (α_ M K L) ≪≫ koszulBraiding M (K ⊗ L) ≪≫ (α_ K L M) =
      whiskerRightIso (koszulBraiding M K) L ≪≫ (α_ K M L) ≪≫
        whiskerLeftIso K (koszulBraiding M L) :=
    Iso.ext (koszulBraiding_hexagon_forward M K L)
  have hr : (α_ K L M).symm ≪≫ koszulBraiding (K ⊗ L) M ≪≫ (α_ M K L).symm =
      whiskerLeftIso K (koszulBraiding L M) ≪≫ (α_ K M L).symm ≪≫
        whiskerRightIso (koszulBraiding K M) L := by
    simpa only [Iso.trans_assoc, Iso.trans_symm, koszulBraiding_symm, whiskerLeftIso_symm,
      whiskerRightIso_symm] using congrArg Iso.symm hf
  exact congrArg Iso.hom hr

/-! ## The symmetric monoidal structure -/

/-- The symmetric monoidal structure on `CochainComplex C ℤ`: on the summand `K^p ⊗ L^q` the
braiding is the one of `C` with the sign `(-1)^(p q)`. -/
@[instance_reducible]
noncomputable def symmetricCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] [SymmetricCategory C] [HasZeroObject C]
    [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
    [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
    [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
    [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] :
    SymmetricCategory (CochainComplex C ℤ) where
  braiding := koszulBraiding
  braiding_naturality_left := koszulBraiding_naturality_left
  braiding_naturality_right := koszulBraiding_naturality_right
  hexagon_forward := koszulBraiding_hexagon_forward
  hexagon_reverse := koszulBraiding_hexagon_reverse
  symmetry := koszulBraiding_symmetry

end CochainComplex

end
