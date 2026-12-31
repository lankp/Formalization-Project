/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TensorComplex/ExactFunctor/RightMappingCone.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.Descent

/-!
# Tensoring on the right commutes with mapping cones

For a morphism `φ` of cochain complexes, `Tot(C(φ) ⊗ G) ≅ C(Tot(φ ⊗ id_G))`.  So `Tot(- ⊗ G)`
preserves the distinguished triangles of the homotopy category.
-/

@[expose] public section

-- The terms of `Tot(G ⊗ F)` are compared with those of `mapBifunctor`, which agree after unfolding.
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
  CategoryTheory.Pretriangulated

namespace CochainComplex

variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [HasZeroObject C]
  [HasBinaryBiproducts C]
  [(curriedTensor C).Additive] [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive]
  [∀ (K₁ K₂ : CochainComplex C ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂ (curriedTensor C) (ComplexShape.up ℤ)]

/-- The map `Tot(C(φ) ⊗ G) ⟶ C(Tot(φ ⊗ id_G))`. -/
noncomputable def trightCochainMappingConeHom (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    (trightCochain G).obj (mappingCone φ) ⟶
      mappingCone ((trightCochain G).map φ) :=
  mappingCone.lift ((trightCochain G).map φ)
    (HomComplex.Cocycle.mk (trightCochainMap G (mappingCone.fst φ).1) 2 (by lia)
      (by rw [δ_trightCochainMap G (by lia), HomComplex.Cocycle.δ_eq_zero, trightCochainMap_zero]))
    (trightCochainMap G (mappingCone.snd φ))
    (by rw [δ_trightCochainMap G (zero_add 1), mappingCone.δ_snd, HomComplex.Cocycle.mk_coe,
      ← trightCochainMap_ofHom, ← trightCochainMap_comp, ← trightCochainMap_add, neg_add_cancel,
      trightCochainMap_zero])

/-- The map `C(Tot(φ ⊗ id_G)) ⟶ Tot(C(φ) ⊗ G)`. -/
noncomputable def trightCochainMappingConeInv (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    mappingCone ((trightCochain G).map φ) ⟶
      (trightCochain G).obj (mappingCone φ) :=
  mappingCone.desc ((trightCochain G).map φ) (trightCochainMap G (mappingCone.inl φ))
    ((trightCochain G).map (mappingCone.inr φ))
    (by rw [δ_trightCochainMap G (neg_add_cancel 1), mappingCone.δ_inl, trightCochainMap_ofHom,
      Functor.map_comp])

omit [HasZeroObject C] in
/-- The two maps between `Tot(C(φ) ⊗ G)` and `C(Tot(φ ⊗ id_G))` compose to the identity of
`Tot(C(φ) ⊗ G)`. -/
theorem trightCochainMappingConeHom_inv (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    trightCochainMappingConeHom G φ ≫ trightCochainMappingConeInv G φ = 𝟙 _ := by
  apply HomComplex.Cochain.ofHom_injective
  rw [HomComplex.Cochain.ofHom_comp, trightCochainMappingConeHom, trightCochainMappingConeInv,
    mappingCone.ofHom_desc, mappingCone.descCochain, HomComplex.Cochain.comp_add,
    ← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    ← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain, mappingCone.lift_fst,
    mappingCone.lift_snd, HomComplex.Cocycle.mk_coe, ← trightCochainMap_ofHom,
    ← trightCochainMap_comp, ← trightCochainMap_comp, ← trightCochainMap_add, mappingCone.id,
    trightCochainMap_ofHom, CategoryTheory.Functor.map_id]

omit [HasZeroObject C] in
/-- The two maps between `Tot(C(φ) ⊗ G)` and `C(Tot(φ ⊗ id_G))` compose to the identity of
`C(Tot(φ ⊗ id_G))`. -/
theorem trightCochainMappingConeInv_hom (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    trightCochainMappingConeInv G φ ≫ trightCochainMappingConeHom G φ = 𝟙 _ := by
  have key {A B E : CochainComplex C ℤ} {m m' k : ℤ} (z : HomComplex.Cochain A B m)
      (w : HomComplex.Cochain B E m') (hk : m + m' = k) (n₁ n₂ n₃ : ℤ) (h₁ : n₁ + m = n₂)
      (h₂ : n₂ + m' = n₃) : (trightCochainMap G z).v n₁ n₂ h₁ ≫ (trightCochainMap G w).v n₂ n₃ h₂ =
        (trightCochainMap G (z.comp w hk)).v n₁ n₃ (by lia) := by
    rw [trightCochainMap_comp, HomComplex.Cochain.comp_v _ _ hk n₁ n₂ n₃ h₁ h₂]
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  apply mappingCone.ext_from _ (n + 1) n rfl <;> apply mappingCone.ext_to _ n (n + 1) rfl <;>
    simp only [trightCochainMappingConeInv, trightCochainMappingConeHom, Category.assoc,
      Category.id_comp,
      mappingCone.inl_v_desc_f_assoc, mappingCone.inr_f_desc_f_assoc, mappingCone.lift_f_fst_v,
      mappingCone.lift_f_snd_v, HomComplex.Cocycle.mk_coe]
  · rw [key _ _ (neg_add_cancel 1), mappingCone.inl_fst, trightCochainMap_ofHom,
      HomComplex.Cochain.ofHom_v, CategoryTheory.Functor.map_id, HomologicalComplex.id_f,
      mappingCone.inl_v_fst_v]
  · rw [key _ _ (add_zero (-1)), mappingCone.inl_snd, trightCochainMap_zero,
    HomComplex.Cochain.zero_v,
      mappingCone.inl_v_snd_v]
  · rw [← HomComplex.Cochain.ofHom_v, ← trightCochainMap_ofHom, key _ _ (zero_add 1),
      mappingCone.inr_fst, trightCochainMap_zero, HomComplex.Cochain.zero_v,
        mappingCone.inr_f_fst_v]
  · rw [← HomComplex.Cochain.ofHom_v, ← trightCochainMap_ofHom, key _ _ (zero_add 0),
      mappingCone.inr_snd, trightCochainMap_ofHom, HomComplex.Cochain.ofHom_v,
      CategoryTheory.Functor.map_id, HomologicalComplex.id_f, mappingCone.inr_f_snd_v]

/-- The isomorphism of cochain complexes `Tot(C(φ) ⊗ G) ≅ C(Tot(φ ⊗ id_G))` between the image under
`trightCochain G` of the mapping cone of `φ` and the mapping cone of `(trightCochain G).map φ`. -/
noncomputable def trightCochainMappingConeIso (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    (trightCochain G).obj (mappingCone φ) ≅
      mappingCone ((trightCochain G).map φ) where
  hom := trightCochainMappingConeHom G φ
  inv := trightCochainMappingConeInv G φ
  hom_inv_id := trightCochainMappingConeHom_inv G φ
  inv_hom_id := trightCochainMappingConeInv_hom G φ

omit [HasZeroObject C] in
/-- The inverse of `trightCochainMappingConeIso` on the first summand of the cone. -/
@[reassoc]
theorem inl_v_comp_trightCochainMappingConeIso_inv_f (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n n' : ℤ) (h : n + (-1) = n') :
    (mappingCone.inl ((trightCochain G).map φ)).v n n' h ≫ (trightCochainMappingConeIso G φ).inv.f
      n' =
      (trightCochainMap G (mappingCone.inl φ)).v n n' h := by
  simp only [trightCochainMappingConeIso, trightCochainMappingConeInv, mappingCone.inl_v_desc_f]

omit [HasZeroObject C] in
/-- The inverse of `trightCochainMappingConeIso` on the second summand of the cone. -/
@[reassoc]
theorem inr_comp_trightCochainMappingConeIso_inv (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    mappingCone.inr ((trightCochain G).map φ) ≫ (trightCochainMappingConeIso G φ).inv =
      (trightCochain G).map (mappingCone.inr φ) := by
  simp only [trightCochainMappingConeIso, trightCochainMappingConeInv, mappingCone.inr_desc]

omit [HasZeroObject C] in
/-- On the first summand of the cone of `Tot(φ ⊗ id_G)`, the third morphism of the triangle of `φ`
is minus the identification with the shift. -/
private theorem trightCochainMap_inl_v_comp_mor₃ (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) :
    letI : (trightCochain G).CommShift ℤ := by unfold trightCochain; infer_instance
    (trightCochainMap G (mappingCone.inl φ)).v (n + 1) n (by lia) ≫
        ((trightCochain G).map (mappingCone.triangle φ).mor₃).f n ≫
          (((trightCochain G).commShiftIso (1 : ℤ)).hom.app K).f n =
      -(((trightCochain G).obj K).shiftFunctorObjXIso 1 n (n + 1) rfl).inv := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  have hpq' : p + q = n + 1 := hpq
  rw [ι_trightCochainMap_v_assoc G _ hpq (by lia) (p' := p - 1) (by lia),
    ι_trightCochain_map_assoc G _ (by lia)]
  have hcs := ι_mapBifunctorShift₁Iso_hom_f K G (curriedTensor C) 1 (p - 1) q n
    (by lia) p (n + 1) (by lia) (by lia)
  have hinl := mappingCone.inl_v_triangle_mor₃_f φ p (p - 1) (by lia)
  refine (_ ≫= (_ ≫= hcs)).trans ?_
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, hinl]
  simp only [shiftFunctorObjXIso, Preadditive.comp_neg]
  simp only [curriedTensor_obj_obj, shiftFunctor_obj_X', shiftFunctor_obj_X, Functor.map_neg,
    NatTrans.app_neg, curriedTensor_map_app, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv,
    Category.comp_id, Preadditive.neg_comp, inv_hom_whiskerRight_assoc, Functor.comp_obj, neg_inj]
  exact (Category.comp_id _).symm

omit [HasZeroObject C] in
/-- The isomorphism `Tot(C(φ) ⊗ G) ≅ C(Tot(φ ⊗ id_G))` is compatible with the third morphisms of the
triangles. -/
private theorem trightCochain_map_mor₃_comp_commShiftIso (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    letI : (trightCochain G).CommShift ℤ := by unfold trightCochain; infer_instance
    (trightCochain G).map (mappingCone.triangle φ).mor₃ ≫
      ((trightCochain G).commShiftIso (1 : ℤ)).hom.app K =
      (trightCochainMappingConeIso G φ).hom ≫
        (mappingCone.triangle ((trightCochain G).map φ)).mor₃ := by
  let : (trightCochain G).CommShift ℤ := by unfold trightCochain; infer_instance
  rw [← Iso.inv_comp_eq]
  ext n
  apply mappingCone.ext_from ((trightCochain G).map φ) (n + 1) n rfl
  · rw [mappingCone.inl_v_triangle_mor₃_f, HomologicalComplex.comp_f,
      inl_v_comp_trightCochainMappingConeIso_inv_f_assoc]
    exact trightCochainMap_inl_v_comp_mor₃ G φ n
  · rw [mappingCone.inr_f_triangle_mor₃_f, ← HomologicalComplex.comp_f,
      inr_comp_trightCochainMappingConeIso_inv_assoc, ← Functor.map_comp_assoc,
        mappingCone.inr_triangleδ,
      Functor.map_zero, zero_comp, HomologicalComplex.zero_f]

omit [HasZeroObject C] in
/-- The image under `trightCochain G` of the mapping-cone triangle of `φ` is isomorphic to the
mapping-cone triangle of `(trightCochain G).map φ`. -/
theorem trightCochain_mapTriangle_triangle_iso (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    letI : (trightCochain G).CommShift ℤ := by unfold trightCochain; infer_instance
    Nonempty ((trightCochain G).mapTriangle.obj (mappingCone.triangle φ) ≅
      mappingCone.triangle ((trightCochain G).map φ)) := by
  let : (trightCochain G).CommShift ℤ := by unfold trightCochain; infer_instance
  refine ⟨Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    (trightCochainMappingConeIso G φ) ?_ ?_ ?_⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine ((Iso.eq_comp_inv _).1 ?_).trans (Category.id_comp _).symm
    exact (inr_comp_trightCochainMappingConeIso_inv G φ).symm
  · refine .trans ?_ (trightCochain_map_mor₃_comp_commShiftIso G φ)
    exact congr(_ ≫ $(CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

omit [HasZeroObject C] in
/-- The image under `tright G` of the triangle `triangleh φ` of the homotopy category is isomorphic
to `triangleh ((trightCochain G).map φ)`. -/
theorem tright_mapTriangle_triangleh_iso (G : CochainComplex C ℤ)
    {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    letI := trightCommShift G
    Nonempty ((tright G).mapTriangle.obj (mappingCone.triangleh φ) ≅
      mappingCone.triangleh ((trightCochain G).map φ)) := by
  let := trightCommShift G
  let hcs : (trightCochain G).CommShift ℤ := by unfold trightCochain; infer_instance
  obtain ⟨Φ⟩ := trightCochain_mapTriangle_triangle_iso G φ
  refine ⟨?_⟩
  refine ?_ ≪≫ (HomotopyCategory.quotient C (ComplexShape.up ℤ)).mapTriangle.mapIso Φ
  refine (Functor.mapTriangleCompIso _ _).symm.app _ ≪≫ ?_ ≪≫ (Functor.mapTriangleCompIso _ _).app _
  change ((HomotopyCategory.quotient C (ComplexShape.up ℤ)) ⋙ tright G).mapTriangle.obj _ ≅
       ((trightCochain G) ⋙ (HomotopyCategory.quotient C (ComplexShape.up ℤ))).mapTriangle.obj _
  let : (trightCochain G ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ)).CommShift ℤ :=
    inferInstance
  let hlift : (HomotopyCategory.quotient C (ComplexShape.up ℤ)) ⋙ tright G ≅
      (trightCochain G) ⋙ (HomotopyCategory.quotient C (ComplexShape.up ℤ)) :=
    CategoryTheory.Quotient.lift.isLift (homotopic C (ComplexShape.up ℤ))
      (trightCochain G ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound _ (trightCochain_preservesHomotopyRel G h))
  have : NatTrans.CommShift hlift.hom ℤ :=
    CategoryTheory.Quotient.liftCommShift_compatibility
      (trightCochain G ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ))
      (homotopic C (ComplexShape.up ℤ)) ℤ _
  exact (Functor.mapTriangleIso hlift).app _

/-- The functor `tright G` preserves distinguished triangles. See also [SGA, 4 XVII 7.3.3]. -/
theorem tright_mapTriangle_distinguished (G : CochainComplex C ℤ)
    (T : Triangle (HomotopyCategory C (ComplexShape.up ℤ)))
    (hT : T ∈ distTriang (HomotopyCategory C (ComplexShape.up ℤ))) :
    letI := trightCommShift G
    (tright G).mapTriangle.obj T ∈ distTriang (HomotopyCategory C (ComplexShape.up ℤ)) := by
  let := trightCommShift G
  obtain ⟨K, L, φ, ⟨e⟩⟩ := hT
  obtain ⟨ι⟩ := tright_mapTriangle_triangleh_iso G φ
  exact ⟨_, _, _, ⟨(tright G).mapTriangle.mapIso e ≪≫ ι⟩⟩

end CochainComplex
