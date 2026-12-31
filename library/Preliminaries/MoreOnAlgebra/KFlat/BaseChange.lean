/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.MoreOnAlgebra.TensorComplex.MapSummand

/-!
# Base change of K-flat complexes

If `R → R'` is a homomorphism of commutative rings and `K` a K-flat complex of `R`-modules, then
`K ⊗_R R'` is a K-flat complex of `R'`-modules ([stacks 06Y1]).
-/

@[expose] public section

-- needed below: the cofan index `⟨(q, pp), h⟩` identifies `q + pp = i` with
-- `(q, pp) ∈ p ⁻¹' {i}`, a defeq the default transparency setting rejects
set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

variable {R R' : Type u} [CommRing R] [CommRing R']

/-! ### The projection formula for complexes -/

/-- The projection formula `ρ(V ⊗_{R'} (R' ⊗_R W)) ≅ ρ(V) ⊗_R W` for an `R'`-module `V` and an
`R`-module `W`, where `ρ` is restriction of scalars; it maps `v ⊗ (r' ⊗ w)` to `(r' • v) ⊗ w`. -/
noncomputable def projectionFormulaIso (φ : R →+* R') (V : ModuleCat R') (W : ModuleCat R) :
    (ModuleCat.restrictScalars φ).obj (V ⊗ (ModuleCat.extendScalars φ).obj W)
      ≅ (ModuleCat.restrictScalars φ).obj V ⊗ W :=
  letI : Algebra R R' := φ.toAlgebra
  letI : Module R V := ((ModuleCat.restrictScalars φ).obj V).isModule
  letI : IsScalarTower R R' V := .of_algebraMap_smul fun _ _ ↦ rfl
  LinearEquiv.toModuleIso
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange R R' R' V W).restrictScalars R)

/-- The isomorphism `baseChangeTensorIso` in degree `n`: the direct sum of
`projectionFormulaIso φ (L.X q) (K.X p)` over `q + p = n`. -/
noncomputable def baseChangeTensorIsoX (φ : R →+* R')
    (K : CochainComplex (ModuleCat R) ℤ) (L : CochainComplex (ModuleCat R') ℤ) (n : ℤ) :
    ((CochainComplex.restrictScalars φ).obj (L ⊗ (CochainComplex.extendScalars φ).obj K)).X n
      ≅ ((CochainComplex.restrictScalars φ).obj L ⊗ K).X n :=
  { hom := GradedObject.Monoidal.mapTensorObjDesc (ModuleCat.restrictScalars φ) fun q pp h ↦
      (projectionFormulaIso φ (L.X q) (K.X pp)).hom ≫
        GradedObject.Monoidal.ιTensorObj ((CochainComplex.restrictScalars φ).obj L).X K.X q pp n h
    inv := GradedObject.Monoidal.tensorObjDesc (X₁ := ((CochainComplex.restrictScalars φ).obj L).X)
      fun q pp h ↦
      (projectionFormulaIso φ (L.X q) (K.X pp)).inv ≫ (ModuleCat.restrictScalars φ).map
        (GradedObject.Monoidal.ιTensorObj L.X
          ((CochainComplex.extendScalars φ).obj K).X q pp n h)
    hom_inv_id := GradedObject.Monoidal.map_tensorObj_ext (ModuleCat.restrictScalars φ) fun q pp h
      ↦ by
      rw [GradedObject.Monoidal.map_ιTensorObj_mapTensorObjDesc_assoc, Category.assoc,
        GradedObject.Monoidal.ι_tensorObjDesc, Iso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm
    inv_hom_id := GradedObject.Monoidal.tensorObj_ext _ _ fun q pp h ↦ by
      rw [← Category.assoc, GradedObject.Monoidal.ι_tensorObjDesc, Category.assoc,
        GradedObject.Monoidal.map_ιTensorObj_mapTensorObjDesc, Iso.inv_hom_id_assoc]
      exact (Category.comp_id _).symm }

/-- The characterizing factorization of `baseChangeTensorIsoX`'s `inv`: on the right-hand
summand inclusion at bidegree `(q,pp)` it is the inverse projection-formula iso followed by the
restricted summand inclusion on the left-hand side. -/
theorem baseChangeTensorIsoX_inv_ι (φ : R →+* R')
    (K : CochainComplex (ModuleCat R) ℤ) (L : CochainComplex (ModuleCat R') ℤ) (n : ℤ)
    (q pp : ℤ) (h : q + pp = n) :
    HomologicalComplex.ιTensorObj ((CochainComplex.restrictScalars φ).obj L) K q pp n h
      ≫ (baseChangeTensorIsoX φ K L n).inv
      = (projectionFormulaIso φ (L.X q) (K.X pp)).inv ≫
        (ModuleCat.restrictScalars φ).map
          (HomologicalComplex.ιTensorObj L ((CochainComplex.extendScalars φ).obj K) q pp n h) :=
  GradedObject.Monoidal.ι_tensorObjDesc (fun q pp h ↦
      (projectionFormulaIso φ (L.X q) (K.X pp)).inv ≫
        (ModuleCat.restrictScalars φ).map
          (HomologicalComplex.ιTensorObj L ((CochainComplex.extendScalars φ).obj K) q pp n h))
    q pp h

/-- The characterizing factorization of `baseChangeTensorIsoX`'s `hom`: it sends the
restricted summand inclusion at bidegree `(q,pp)` to the projection-formula iso followed by
the corresponding summand inclusion on the right-hand side. -/
theorem baseChangeTensorIsoX_hom_ι (φ : R →+* R')
    (K : CochainComplex (ModuleCat R) ℤ) (L : CochainComplex (ModuleCat R') ℤ) (n : ℤ)
    (q pp : ℤ) (h : q + pp = n) :
    (ModuleCat.restrictScalars φ).map
        (HomologicalComplex.ιTensorObj L ((CochainComplex.extendScalars φ).obj K) q pp n h)
      ≫ (baseChangeTensorIsoX φ K L n).hom
      = (projectionFormulaIso φ (L.X q) (K.X pp)).hom ≫
        HomologicalComplex.ιTensorObj ((CochainComplex.restrictScalars φ).obj L) K q pp n h := by
  rw [← Iso.eq_comp_inv, Category.assoc, baseChangeTensorIsoX_inv_ι, Iso.hom_inv_id_assoc]

/-- The action of `(projectionFormulaIso φ V W).hom` on a pure tensor `v ⊗ (r' ⊗ w)`:
it sends it to `(r' • v) ⊗ w`, matching the informal description of the projection formula. -/
theorem projectionFormulaIso_hom_tmul (φ : R →+* R') (V : ModuleCat R') (W : ModuleCat R)
    (v : V) (r' : R') (w : W) :
    (ModuleCat.Hom.hom (projectionFormulaIso φ V W).hom)
        (v ⊗ₜ[R'] ((r' : ((ModuleCat.restrictScalars φ).obj (ModuleCat.of R' R'))) ⊗ₜ[R] w))
      = (letI : Module R V := ((ModuleCat.restrictScalars φ).obj V).isModule; (r' • v) ⊗ₜ[R] w) :=
  rfl

/-- Naturality of `projectionFormulaIso` in `V` (the `L`-direction). For an `R'`-linear
map `f : V ⟶ V'`, the projection-formula iso intertwines `restrict (f ▷ EW)` and `(restrict f) ▷
W`. -/
theorem projectionFormulaIso_natural_left (φ : R →+* R') {V V' : ModuleCat R'} (W : ModuleCat R)
    (f : V ⟶ V') :
    (ModuleCat.restrictScalars φ).map (f ▷ (ModuleCat.extendScalars φ).obj W)
        ≫ (projectionFormulaIso φ V' W).hom
      = (projectionFormulaIso φ V W).hom ≫ ((ModuleCat.restrictScalars φ).map f ▷ W) := by
  apply ModuleCat.hom_ext
  ext x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul v y =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul r' w =>
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.restrictScalars.map_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
        projectionFormulaIso_hom_tmul, projectionFormulaIso_hom_tmul,
        ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.restrictScalars.map_apply,
        map_smul]

/-- Naturality of `projectionFormulaIso` in `W` (the `K`-direction). For an `R`-linear
map `g : W ⟶ W'`, the projection-formula iso intertwines `restrict (V ◁ E g)` and `(restrict V) ◁
g`. -/
theorem projectionFormulaIso_natural_right (φ : R →+* R') (V : ModuleCat R') {W W' : ModuleCat R}
    (g : W ⟶ W') :
    (ModuleCat.restrictScalars φ).map (V ◁ (ModuleCat.extendScalars φ).map g)
        ≫ (projectionFormulaIso φ V W').hom
      = (projectionFormulaIso φ V W).hom ≫ ((ModuleCat.restrictScalars φ).obj V ◁ g) := by
  let : Algebra R R' := φ.toAlgebra
  apply ModuleCat.hom_ext
  ext x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul v y =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | tmul r' w =>
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.restrictScalars.map_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply]
      have hg : (ModuleCat.Hom.hom ((ModuleCat.extendScalars φ).map g))
          (r' ⊗ₜ[R] w : (ModuleCat.extendScalars φ).obj W) = r' ⊗ₜ[R] (g w) := rfl
      rw [hg, projectionFormulaIso_hom_tmul, projectionFormulaIso_hom_tmul,
        ModuleCat.MonoidalCategory.whiskerLeft_apply]

/-- Decomposition of `ιTensorObj ≫ d` on a tensor of homological complexes into the two
summand differentials `d₁ + d₂`. -/
theorem HomologicalComplex.ι_tensorObj_d {C : Type*} [Category C] [MonoidalCategory C]
    [Preadditive C] [Limits.HasZeroObject C] [(curriedTensor C).Additive]
    [∀ (X₁ : C), ((curriedTensor C).obj X₁).Additive]
    {I : Type*} [AddMonoid I] [DecidableEq I] {c : ComplexShape I} [c.TensorSigns]
    [∀ (X₁ X₂ : GradedObject I C), GradedObject.HasTensor X₁ X₂]
    [∀ (X₁ : C), Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X₁)]
    [∀ (X₂ : C), Limits.PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject I C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
    [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ : GradedObject I C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
    (A B : HomologicalComplex C c) (q pp i j : I) (h : q + pp = i) :
    HomologicalComplex.ιTensorObj A B q pp i h ≫ (A ⊗ B).d i j
      = HomologicalComplex.mapBifunctor.d₁ A B (curriedTensor C) c q pp j
        + HomologicalComplex.mapBifunctor.d₂ A B (curriedTensor C) c q pp j := by
  rw [show (A ⊗ B).d i j = HomologicalComplex.mapBifunctor.D₁ A B (curriedTensor C) c i j
      + HomologicalComplex.mapBifunctor.D₂ A B (curriedTensor C) c i j from
      HomologicalComplex.mapBifunctor.d_eq _ _ _ _ _ _,
    Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
    HomologicalComplex.mapBifunctor.ι_D₂]

/-- The isomorphisms `baseChangeTensorIsoX` commute with the differentials of the total complexes.
-/
theorem baseChangeTensorIsoX_comm (φ : R →+* R')
    (K : CochainComplex (ModuleCat R) ℤ) (L : CochainComplex (ModuleCat R') ℤ)
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    (baseChangeTensorIsoX φ K L i).hom ≫ ((CochainComplex.restrictScalars φ).obj L ⊗ K).d i j
      = ((CochainComplex.restrictScalars φ).obj (L ⊗ (CochainComplex.extendScalars φ).obj K)).d i j
        ≫ (baseChangeTensorIsoX φ K L j).hom := by
  refine GradedObject.Monoidal.map_tensorObj_ext (ModuleCat.restrictScalars φ) fun q pp h ↦ ?_
  change (ModuleCat.restrictScalars φ).map (HomologicalComplex.ιTensorObj L _ q pp i h) ≫ _ ≫ _ =
    (ModuleCat.restrictScalars φ).map (HomologicalComplex.ιTensorObj L _ q pp i h) ≫
      (ModuleCat.restrictScalars φ).map ((L ⊗ (CochainComplex.extendScalars φ).obj K).d i j) ≫ _
  have hij' : i + 1 = j := hij
  have hq : (q + 1) + pp = j := by lia
  have hp : q + (pp + 1) = j := by lia
  rw [reassoc_of% baseChangeTensorIsoX_hom_ι φ K L i q pp h, HomologicalComplex.ι_tensorObj_d _ K,
    ← Functor.map_comp_assoc, HomologicalComplex.ι_tensorObj_d L, Functor.map_add,
    Preadditive.add_comp, Preadditive.comp_add]
  congr 1
  · rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ rfl pp j hq,
      HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ rfl pp j hq,
      Linear.comp_units_smul, Functor.map_units_smul, Linear.units_smul_comp, Functor.map_comp,
      Category.assoc, baseChangeTensorIsoX_hom_ι φ K L j (q + 1) pp hq]
    exact congr(_ • $((projectionFormulaIso_natural_left φ (K.X pp) (L.d q (q + 1))).symm =≫ _))
  · rw [HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ q rfl j hp,
      HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ q rfl j hp,
      Linear.comp_units_smul, Functor.map_units_smul, Linear.units_smul_comp, Functor.map_comp,
      Category.assoc, baseChangeTensorIsoX_hom_ι φ K L j q (pp + 1) hp]
    exact congr(_ • $((projectionFormulaIso_natural_right φ (L.X q) (K.d pp (pp + 1))).symm =≫ _))

/-- The projection formula `ρ(L ⊗_{R'} (K ⊗_R R')) ≅ ρ(L) ⊗_R K` for complexes, where `ρ` is
restriction of scalars. -/
noncomputable def baseChangeTensorIso (φ : R →+* R')
    (K : CochainComplex (ModuleCat R) ℤ) (L : CochainComplex (ModuleCat R') ℤ) :
    ((CochainComplex.restrictScalars φ).obj (L ⊗ (CochainComplex.extendScalars φ).obj K))
      ≅ ((CochainComplex.restrictScalars φ).obj L ⊗ K) :=
  HomologicalComplex.Hom.isoOfComponents (baseChangeTensorIsoX φ K L)
    (baseChangeTensorIsoX_comm φ K L)

/-! ### Main statement -/

/-- Stacks Lemma 15.60.3 (tag 06Y1), for two rings in one universe.
Let `φ : R → R'` be a ring map. If `K` is a K-flat complex of `R`-modules, then
`K ⊗_R R'` is a K-flat complex of `R'`-modules. -/
theorem kFlat_baseChange (φ : R →+* R') (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : K.KFlat) : ((CochainComplex.extendScalars φ).obj K).KFlat := by
  intro L hL
  have hLR : ((CochainComplex.restrictScalars φ).obj L).Acyclic :=
    (CochainComplex.restrictScalars_acyclic_iff φ L).mpr hL
  have hac : (((CochainComplex.restrictScalars φ).obj L) ⊗ K).Acyclic := hK _ hLR
  have hrestr : ((CochainComplex.restrictScalars φ).obj
      (L ⊗ (CochainComplex.extendScalars φ).obj K)).Acyclic :=
    HomologicalComplex.Acyclic.of_iso (baseChangeTensorIso φ K L).symm hac
  exact (CochainComplex.restrictScalars_acyclic_iff φ
    (L ⊗ (CochainComplex.extendScalars φ).obj K)).mp hrestr
