/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TensorComplex/ExactFunctor/LeftMappingCone.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.Descent

/-!
# Tensoring on the left commutes with mapping cones

For a morphism `φ` of cochain complexes, `Tot(G ⊗ C(φ)) ≅ C(Tot(id_G ⊗ φ))`.  So `Tot(G ⊗ -)`
preserves the distinguished triangles of the homotopy category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
  CategoryTheory.Pretriangulated

namespace CochainComplex

variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [HasZeroObject C]
  [HasBinaryBiproducts C]
  [(curriedTensor C).Additive] [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive]
  [∀ (K₁ K₂ : CochainComplex C ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂ (curriedTensor C) (ComplexShape.up ℤ)]

/-- The map `Tot(G ⊗ C(φ)) ⟶ C(Tot(id_G ⊗ φ))`. -/
noncomputable def tleftCochainMappingConeHom (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    (tleftCochain G).obj (mappingCone φ) ⟶
      mappingCone ((tleftCochain G).map φ) :=
  mappingCone.lift ((tleftCochain G).map φ)
    (HomComplex.Cocycle.mk (tleftCochainMap G (mappingCone.fst φ).1) 2 (by lia)
      (by rw [δ_tleftCochainMap G (by lia), HomComplex.Cocycle.δ_eq_zero, tleftCochainMap_zero]))
    (tleftCochainMap G (mappingCone.snd φ))
    (by rw [δ_tleftCochainMap G (zero_add 1), mappingCone.δ_snd, HomComplex.Cocycle.mk_coe,
      ← tleftCochainMap_ofHom, ← tleftCochainMap_comp, ← tleftCochainMap_add, neg_add_cancel,
      tleftCochainMap_zero])

/-- The map `C(Tot(id_G ⊗ φ)) ⟶ Tot(G ⊗ C(φ))`. -/
noncomputable def tleftCochainMappingConeInv (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    mappingCone ((tleftCochain G).map φ) ⟶
      (tleftCochain G).obj (mappingCone φ) :=
  mappingCone.desc ((tleftCochain G).map φ) (tleftCochainMap G (mappingCone.inl φ))
    ((tleftCochain G).map (mappingCone.inr φ))
    (by rw [δ_tleftCochainMap G (neg_add_cancel 1), mappingCone.δ_inl, tleftCochainMap_ofHom,
      Functor.map_comp])

omit [HasZeroObject C] in
/-- The two maps between `Tot(G ⊗ C(φ))` and `C(Tot(id_G ⊗ φ))` compose to the identity of
`Tot(G ⊗ C(φ))`. -/
theorem tleftCochainMappingConeHom_inv (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    tleftCochainMappingConeHom G φ ≫ tleftCochainMappingConeInv G φ = 𝟙 _ := by
  apply HomComplex.Cochain.ofHom_injective
  rw [HomComplex.Cochain.ofHom_comp, tleftCochainMappingConeHom, tleftCochainMappingConeInv,
    mappingCone.ofHom_desc, mappingCone.descCochain, HomComplex.Cochain.comp_add,
    ← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    ← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain, mappingCone.lift_fst,
    mappingCone.lift_snd, HomComplex.Cocycle.mk_coe, ← tleftCochainMap_ofHom,
    ← tleftCochainMap_comp, ← tleftCochainMap_comp, ← tleftCochainMap_add, mappingCone.id,
    tleftCochainMap_ofHom, CategoryTheory.Functor.map_id]

omit [HasZeroObject C] in
/-- The two maps between `Tot(G ⊗ C(φ))` and `C(Tot(id_G ⊗ φ))` compose to the identity of
`C(Tot(id_G ⊗ φ))`. -/
theorem tleftCochainMappingConeInv_hom (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    tleftCochainMappingConeInv G φ ≫ tleftCochainMappingConeHom G φ = 𝟙 _ := by
  have key {A B E : CochainComplex C ℤ} {m m' k : ℤ} (z : HomComplex.Cochain A B m)
      (w : HomComplex.Cochain B E m') (hk : m + m' = k) (n₁ n₂ n₃ : ℤ) (h₁ : n₁ + m = n₂)
      (h₂ : n₂ + m' = n₃) : (tleftCochainMap G z).v n₁ n₂ h₁ ≫ (tleftCochainMap G w).v n₂ n₃ h₂ =
        (tleftCochainMap G (z.comp w hk)).v n₁ n₃ (by lia) := by
    rw [tleftCochainMap_comp, HomComplex.Cochain.comp_v _ _ hk n₁ n₂ n₃ h₁ h₂]
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  apply mappingCone.ext_from _ (n + 1) n rfl <;> apply mappingCone.ext_to _ n (n + 1) rfl <;>
    simp only [tleftCochainMappingConeInv, tleftCochainMappingConeHom, Category.assoc,
      Category.id_comp,
      mappingCone.inl_v_desc_f_assoc, mappingCone.inr_f_desc_f_assoc, mappingCone.lift_f_fst_v,
      mappingCone.lift_f_snd_v, HomComplex.Cocycle.mk_coe]
  · rw [key _ _ (neg_add_cancel 1), mappingCone.inl_fst, tleftCochainMap_ofHom,
      HomComplex.Cochain.ofHom_v, CategoryTheory.Functor.map_id, HomologicalComplex.id_f,
      mappingCone.inl_v_fst_v]
  · rw [key _ _ (add_zero (-1)), mappingCone.inl_snd, tleftCochainMap_zero,
    HomComplex.Cochain.zero_v,
      mappingCone.inl_v_snd_v]
  · rw [← HomComplex.Cochain.ofHom_v, ← tleftCochainMap_ofHom, key _ _ (zero_add 1),
      mappingCone.inr_fst, tleftCochainMap_zero, HomComplex.Cochain.zero_v, mappingCone.inr_f_fst_v]
  · rw [← HomComplex.Cochain.ofHom_v, ← tleftCochainMap_ofHom, key _ _ (zero_add 0),
      mappingCone.inr_snd, tleftCochainMap_ofHom, HomComplex.Cochain.ofHom_v,
      CategoryTheory.Functor.map_id, HomologicalComplex.id_f, mappingCone.inr_f_snd_v]

/-- The isomorphism of cochain complexes `Tot(G ⊗ C(φ)) ≅ C(Tot(id_G ⊗ φ))` between the image under
`tleftCochain G` of the mapping cone of `φ` and the mapping cone of `(tleftCochain G).map φ`. -/
noncomputable def tleftCochainMappingConeIso (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    (tleftCochain G).obj (mappingCone φ) ≅
      mappingCone ((tleftCochain G).map φ) where
  hom := tleftCochainMappingConeHom G φ
  inv := tleftCochainMappingConeInv G φ
  hom_inv_id := tleftCochainMappingConeHom_inv G φ
  inv_hom_id := tleftCochainMappingConeInv_hom G φ

omit [HasZeroObject C] in
/-- The inverse of `tleftCochainMappingConeIso` on the first summand of the cone. -/
@[reassoc]
theorem inl_v_comp_tleftCochainMappingConeIso_inv_f (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n n' : ℤ) (h : n + (-1) = n') :
    (mappingCone.inl ((tleftCochain G).map φ)).v n n' h ≫ (tleftCochainMappingConeIso G φ).inv.f
      n' =
      (tleftCochainMap G (mappingCone.inl φ)).v n n' h := by
  simp only [tleftCochainMappingConeIso, tleftCochainMappingConeInv, mappingCone.inl_v_desc_f]

omit [HasZeroObject C] in
/-- The inverse of `tleftCochainMappingConeIso` on the second summand of the cone. -/
@[reassoc]
theorem inr_comp_tleftCochainMappingConeIso_inv (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    mappingCone.inr ((tleftCochain G).map φ) ≫ (tleftCochainMappingConeIso G φ).inv =
      (tleftCochain G).map (mappingCone.inr φ) := by
  simp only [tleftCochainMappingConeIso, tleftCochainMappingConeInv, mappingCone.inr_desc]

/-- If `x ≫ y = -e⁻¹`, `a ≫ g = F(y) ≫ b` and `b ≫ k = v • (F(e) ≫ s ≫ t)` with `uv = 1`, then
`(u • (F(x) ≫ a)) ≫ g ≫ k = -(s ≫ t)`. -/
private theorem smul_map_comp_comp_of_eq_neg_inv {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] (F : A ⥤ B) [F.Additive] {X Y Z : A} (e : Y ≅ X) {x : X ⟶ Z}
    {y : Z ⟶ Y} (h : x ≫ y = -e.inv) {V W W' W'' : B} {a : F.obj Z ⟶ W} {g : W ⟶ W'}
    {b : F.obj Y ⟶ W'} (hg : a ≫ g = F.map y ≫ b) {k : W' ⟶ W''} {s : F.obj X ⟶ V} {t : V ⟶ W''}
    {u v : ℤˣ} (hk : b ≫ k = v • (F.map e.hom ≫ s ≫ t)) (huv : u * v = 1) :
    (u • (F.map x ≫ a)) ≫ g ≫ k = s ≫ (-t) := by
  rw [Linear.units_smul_comp, Category.assoc, reassoc_of% hg, hk, Linear.comp_units_smul,
    Linear.comp_units_smul, smul_smul, huv, one_smul, ← F.map_comp_assoc, h, F.map_neg,
    Preadditive.neg_comp, ← F.map_comp_assoc, e.inv_hom_id, F.map_id, Category.id_comp,
    Preadditive.comp_neg]

omit [HasZeroObject C] in
/-- On the first summand of the cone of `Tot(id_G ⊗ φ)`, the third morphism of the triangle of `φ`
is minus the identification with the shift. -/
private theorem tleftCochainMap_inl_v_comp_mor₃ (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) :
    letI : (tleftCochain G).CommShift ℤ := by unfold tleftCochain; infer_instance
    (tleftCochainMap G (mappingCone.inl φ)).v (n + 1) n (by lia) ≫
        ((tleftCochain G).map (mappingCone.triangle φ).mor₃).f n ≫
          (((tleftCochain G).commShiftIso (1 : ℤ)).hom.app K).f n =
      -(((tleftCochain G).obj K).shiftFunctorObjXIso 1 n (n + 1) rfl).inv := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  have hpq' : p + q = n + 1 := hpq
  refine (ι_tleftCochainMap_v_assoc G _ hpq (by lia) (q' := q - 1) (by lia) _).trans ?_
  have hcs := ι_mapBifunctorShift₂Iso_hom_f G K (curriedTensor C) 1 p (q - 1) n
    (by lia) q (n + 1) (by lia) (by lia)
  have hinl := mappingCone.inl_v_triangle_mor₃_f φ q (q - 1) (by lia)
  exact smul_map_comp_comp_of_eq_neg_inv ((curriedTensor C).obj (G.X p))
    (K.shiftFunctorObjXIso 1 (q - 1) q (by lia)) hinl
    (ι_tleftCochain_map G (mappingCone.triangle φ).mor₃ (by lia)) hcs
    (by rw [mul_neg_one, mul_one, Int.negOnePow_neg, Int.units_mul_self])

omit [HasZeroObject C] in
/-- The isomorphism `Tot(G ⊗ C(φ)) ≅ C(Tot(id_G ⊗ φ))` is compatible with the third morphisms of the
triangles. -/
private theorem tleftCochain_map_mor₃_comp_commShiftIso (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    letI : (tleftCochain G).CommShift ℤ := by unfold tleftCochain; infer_instance
    (tleftCochain G).map (mappingCone.triangle φ).mor₃ ≫
      ((tleftCochain G).commShiftIso (1 : ℤ)).hom.app K =
      (tleftCochainMappingConeIso G φ).hom ≫
        (mappingCone.triangle ((tleftCochain G).map φ)).mor₃ := by
  let : (tleftCochain G).CommShift ℤ := by unfold tleftCochain; infer_instance
  refine (Iso.inv_comp_eq _).mp (HomologicalComplex.hom_ext _ _ fun n ↦
    mappingCone.ext_from ((tleftCochain G).map φ) (n + 1) n rfl ?_ ?_)
  · exact ((inl_v_comp_tleftCochainMappingConeIso_inv_f_assoc G φ _ _ _ _).trans
      (tleftCochainMap_inl_v_comp_mor₃ G φ n)).trans
        (mappingCone.inl_v_triangle_mor₃_f _ _ _ _).symm
  · have h : (tleftCochain G).map (mappingCone.inr φ) ≫
        (tleftCochain G).map (mappingCone.triangle φ).mor₃ = 0 :=
      ((tleftCochain G).map_comp _ _).symm.trans
        ((congrArg _ (mappingCone.inr_triangleδ φ)).trans (Functor.map_zero _ _ _))
    have h' := (inr_comp_tleftCochainMappingConeIso_inv_assoc G φ _).trans
      (((Category.assoc _ _ _).symm.trans (h =≫
        ((tleftCochain G).commShiftIso (1 : ℤ)).hom.app K)).trans zero_comp)
    exact (HomologicalComplex.congr_hom h' n).trans (mappingCone.inr_f_triangle_mor₃_f _ _).symm

omit [HasZeroObject C] in
/-- The image under `tleftCochain G` of the mapping-cone triangle of `φ` is isomorphic to the
mapping-cone triangle of `(tleftCochain G).map φ`. -/
theorem tleftCochain_mapTriangle_triangle_iso (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    letI : (tleftCochain G).CommShift ℤ := by unfold tleftCochain; infer_instance
    Nonempty ((tleftCochain G).mapTriangle.obj (mappingCone.triangle φ) ≅
      mappingCone.triangle ((tleftCochain G).map φ)) := by
  let : (tleftCochain G).CommShift ℤ := by unfold tleftCochain; infer_instance
  refine ⟨Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (tleftCochainMappingConeIso G φ) ?_ ?_ ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine ((Iso.eq_comp_inv _).1 ?_).trans (Category.id_comp _).symm
    exact (inr_comp_tleftCochainMappingConeIso_inv G φ).symm
  · refine .trans ?_ (tleftCochain_map_mor₃_comp_commShiftIso G φ)
    exact congr(_ ≫ $(CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

omit [HasZeroObject C] in
/-- The functor `tleft G` maps the triangle of the cone of `φ` to that of the cone of
`Tot(id_G ⊗ φ)`. -/
theorem tleft_mapTriangle_triangleh_iso (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    letI := tleftCommShift G
    Nonempty ((tleft G).mapTriangle.obj (mappingCone.triangleh φ) ≅
      mappingCone.triangleh ((tleftCochain G).map φ)) := by
  let := tleftCommShift G
  let hcs : (tleftCochain G).CommShift ℤ := by unfold tleftCochain; infer_instance
  obtain ⟨Φ⟩ := tleftCochain_mapTriangle_triangle_iso G φ
  refine ⟨?_⟩
  refine ?_ ≪≫ (HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.mapIso Φ
  refine (Functor.mapTriangleCompIso _ _).symm.app _ ≪≫ ?_ ≪≫ (Functor.mapTriangleCompIso _ _).app _
  change ((HomotopyCategory.quotient C (ComplexShape.up ℤ)) ⋙ tleft G).mapTriangle.obj _ ≅
       ((tleftCochain G) ⋙ (HomotopyCategory.quotient C (ComplexShape.up ℤ))).mapTriangle.obj _
  let : (tleftCochain G ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ)).CommShift ℤ :=
    inferInstance
  let hlift : (HomotopyCategory.quotient C (ComplexShape.up ℤ)) ⋙ tleft G ≅
      (tleftCochain G) ⋙ (HomotopyCategory.quotient C (ComplexShape.up ℤ)) :=
    CategoryTheory.Quotient.lift.isLift (homotopic C (ComplexShape.up ℤ))
      (tleftCochain G ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound _ (tleftCochain_preservesHomotopyRel G h))
  have : NatTrans.CommShift hlift.hom ℤ :=
    CategoryTheory.Quotient.liftCommShift_compatibility
      (tleftCochain G ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (homotopic C (ComplexShape.up ℤ)) ℤ _
  exact (Functor.mapTriangleIso hlift).app _

/-- The functor `tleft G` sends distinguished triangles of the homotopy category `K(C)` to
distinguished triangles. See also [SGA, 4 XVII 7.3.3]. -/
theorem tleft_mapTriangle_distinguished (G : CochainComplex C ℤ)
    (T : Triangle (HomotopyCategory C (ComplexShape.up ℤ)))
    (hT : T ∈ distTriang (HomotopyCategory C (ComplexShape.up ℤ))) :
    letI := tleftCommShift G
    (tleft G).mapTriangle.obj T ∈ distTriang (HomotopyCategory C (ComplexShape.up ℤ)) := by
  let := tleftCommShift G
  obtain ⟨K, L, φ, ⟨e⟩⟩ := hT
  obtain ⟨ι⟩ := tleft_mapTriangle_triangleh_iso G φ
  exact ⟨_, _, _, ⟨(tleft G).mapTriangle.mapIso e ≪≫ ι⟩⟩

end CochainComplex
