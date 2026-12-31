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

/-- Two maps `f : X ⟶ Y` and `g : Y ⟶ X` that are given by an isomorphism `e` and its inverse on
`a : S ⟶ X` and `b : T ⟶ Y` have a composition that is the identity on `a`. -/
theorem _root_.CategoryTheory.Iso.comp_comp_eq_comp_id {C : Type*} [Category* C] {S T X Y : C}
    (e : S ≅ T) {a : S ⟶ X} {b : T ⟶ Y} {f : X ⟶ Y} {g : Y ⟶ X} (hf : a ≫ f = e.hom ≫ b)
    (hg : b ≫ g = e.inv ≫ a) : a ≫ f ≫ g = a ≫ 𝟙 X := by
  rw [reassoc_of% hf, hg, e.hom_inv_id_assoc, Category.comp_id]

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
      exact (projectionFormulaIso φ (L.X q) (K.X pp)).comp_comp_eq_comp_id
        (GradedObject.Monoidal.map_ιTensorObj_mapTensorObjDesc _ _ q pp h)
        (GradedObject.Monoidal.ι_tensorObjDesc _ q pp h)
    inv_hom_id := GradedObject.Monoidal.tensorObj_ext _ _ fun q pp h ↦ by
      exact (projectionFormulaIso φ (L.X q) (K.X pp)).symm.comp_comp_eq_comp_id
        (GradedObject.Monoidal.ι_tensorObjDesc _ q pp h)
        (GradedObject.Monoidal.map_ιTensorObj_mapTensorObjDesc _ _ q pp h) }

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
  exact (Iso.eq_comp_inv _).1 ((Category.assoc _ _ _).trans
    ((_ ≫= baseChangeTensorIsoX_inv_ι φ K L n q pp h).trans (Iso.hom_inv_id_assoc _ _))).symm

/-- The action of `(projectionFormulaIso φ V W).hom` on a pure tensor `v ⊗ (r' ⊗ w)`:
it sends it to `(r' • v) ⊗ w`, matching the informal description of the projection formula. -/
theorem projectionFormulaIso_hom_tmul (φ : R →+* R') (V : ModuleCat R') (W : ModuleCat R)
    (v : V) (r' : R') (w : W) :
    (ModuleCat.Hom.hom (projectionFormulaIso φ V W).hom)
        (v ⊗ₜ[R'] ((r' : ((ModuleCat.restrictScalars φ).obj (ModuleCat.of R' R'))) ⊗ₜ[R] w))
      = (letI : Module R V := ((ModuleCat.restrictScalars φ).obj V).isModule; (r' • v) ⊗ₜ[R] w) :=
  rfl

/-- Two additive maps on `A ⊗ (B ⊗ C)` that agree on the elements `a ⊗ (b ⊗ c)` are equal. -/
theorem _root_.TensorProduct.apply_eq_of_tmul_tmul {A B C P F : Type*} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] [AddCommGroup P] {S T : Type*} [CommRing S] [CommRing T]
    [Module T A] [Module S B] [Module S C] [Module T (B ⊗[S] C)]
    [FunLike F (A ⊗[T] (B ⊗[S] C)) P] [AddHomClass F (A ⊗[T] (B ⊗[S] C)) P] {u v : F}
    (h : ∀ a b c, u (a ⊗ₜ[T] (b ⊗ₜ[S] c)) = v (a ⊗ₜ[T] (b ⊗ₜ[S] c)))
    (x : A ⊗[T] (B ⊗[S] C)) : u x = v x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a y =>
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
    | tmul b c => exact h a b c

/-- Naturality of `projectionFormulaIso` in `V` (the `L`-direction). For an `R'`-linear
map `f : V ⟶ V'`, the projection-formula iso intertwines `restrict (f ▷ EW)` and `(restrict f) ▷
W`. -/
theorem projectionFormulaIso_natural_left (φ : R →+* R') {V V' : ModuleCat R'} (W : ModuleCat R)
    (f : V ⟶ V') :
    (ModuleCat.restrictScalars φ).map (f ▷ (ModuleCat.extendScalars φ).obj W)
        ≫ (projectionFormulaIso φ V' W).hom
      = (projectionFormulaIso φ V W).hom ≫ ((ModuleCat.restrictScalars φ).map f ▷ W) := by
  let : Module R' ((ModuleCat.restrictScalars φ).obj (ModuleCat.of R' R') ⊗[R] W) :=
    ((ModuleCat.extendScalars φ).obj W).isModule
  refine ModuleCat.hom_ext (LinearMap.ext (TensorProduct.apply_eq_of_tmul_tmul
    fun (v : _) (r' : R') w ↦ ?_))
  exact (projectionFormulaIso_hom_tmul φ V' W (f.hom v) r' w).trans
    ((congrArg (fun z : (ModuleCat.restrictScalars φ).obj V' ↦ z ⊗ₜ[R] w)
      (map_smul f.hom r' v).symm).trans
      (congrArg ((ModuleCat.restrictScalars φ).map f ▷ W).hom
        (projectionFormulaIso_hom_tmul φ V W v r' w).symm))

/-- Naturality of `projectionFormulaIso` in `W` (the `K`-direction). For an `R`-linear
map `g : W ⟶ W'`, the projection-formula iso intertwines `restrict (V ◁ E g)` and `(restrict V) ◁
g`. -/
theorem projectionFormulaIso_natural_right (φ : R →+* R') (V : ModuleCat R') {W W' : ModuleCat R}
    (g : W ⟶ W') :
    (ModuleCat.restrictScalars φ).map (V ◁ (ModuleCat.extendScalars φ).map g)
        ≫ (projectionFormulaIso φ V W').hom
      = (projectionFormulaIso φ V W).hom ≫ ((ModuleCat.restrictScalars φ).obj V ◁ g) := by
  let : Module R' ((ModuleCat.restrictScalars φ).obj (ModuleCat.of R' R') ⊗[R] W) :=
    ((ModuleCat.extendScalars φ).obj W).isModule
  refine ModuleCat.hom_ext (LinearMap.ext (TensorProduct.apply_eq_of_tmul_tmul
    fun (v : _) (r' : R') w ↦ ?_))
  exact (projectionFormulaIso_hom_tmul φ V W' v r' (g.hom w)).trans
    (congrArg ((ModuleCat.restrictScalars φ).obj V ◁ g).hom
      (projectionFormulaIso_hom_tmul φ V W v r' w).symm)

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

/-- The differential of the total complex `K ⊗ L` on the summand `K^q ⊗ L^p`. -/
private theorem ι_tensorObj_d_eq {S : Type u} [CommRing S] (K L : CochainComplex (ModuleCat S) ℤ)
    {i j q p : ℤ} (h : q + p = i) (hij : i + 1 = j) :
    HomologicalComplex.ιTensorObj K L q p i h ≫ (K ⊗ L).d i j =
      ComplexShape.ε₁ (.up ℤ) (.up ℤ) (.up ℤ) (q, p) • (K.d q (q + 1) ▷ L.X p ≫
        HomologicalComplex.ιTensorObj K L (q + 1) p j (by lia)) +
      ComplexShape.ε₂ (.up ℤ) (.up ℤ) (.up ℤ) (q, p) • (K.X q ◁ L.d p (p + 1) ≫
        HomologicalComplex.ιTensorObj K L q (p + 1) j (by lia)) :=
  (HomologicalComplex.ι_tensorObj_d K L q p i j h).trans (congrArg₂ (· + ·)
    (HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ rfl p j _)
    (HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ q rfl j _))

/-- A family `e` is compatible with the differentials on the image of `ι` under `F`, when the
differentials are given on the summands by `a`, `b` and `a'`, `b'` and `e` by maps `π` compatible
with these. -/
theorem _root_.CategoryTheory.Functor.map_comp_comp_eq {C D : Type*} [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] {S S₁ S₂ X X' : C}
    {T T₁ T₂ Y Y' : D}
    {ι : S ⟶ X} {ι₁ : S₁ ⟶ X'} {ι₂ : S₂ ⟶ X'} {d : X ⟶ X'} {a : S ⟶ S₁} {b : S ⟶ S₂} {r s : ℤˣ}
    (hd : ι ≫ d = r • (a ≫ ι₁) + s • (b ≫ ι₂)) {κ : T ⟶ Y} {κ₁ : T₁ ⟶ Y'} {κ₂ : T₂ ⟶ Y'}
    {d' : Y ⟶ Y'} {a' : T ⟶ T₁} {b' : T ⟶ T₂} (hd' : κ ≫ d' = r • (a' ≫ κ₁) + s • (b' ≫ κ₂))
    {e : F.obj X ⟶ Y} {e' : F.obj X' ⟶ Y'} {π : F.obj S ⟶ T} {π₁ : F.obj S₁ ⟶ T₁}
    {π₂ : F.obj S₂ ⟶ T₂} (he : F.map ι ≫ e = π ≫ κ) (h₁ : F.map ι₁ ≫ e' = π₁ ≫ κ₁)
    (h₂ : F.map ι₂ ≫ e' = π₂ ≫ κ₂) (ha : F.map a ≫ π₁ = π ≫ a') (hb : F.map b ≫ π₂ = π ≫ b') :
    F.map ι ≫ e ≫ d' = F.map ι ≫ F.map d ≫ e' := by
  rw [reassoc_of% he, hd', ← F.map_comp_assoc, hd, F.map_add, Preadditive.add_comp,
    Preadditive.comp_add, F.map_units_smul, F.map_units_smul, Linear.comp_units_smul,
    Linear.comp_units_smul, Linear.units_smul_comp, Linear.units_smul_comp, F.map_comp, F.map_comp,
    Category.assoc, Category.assoc, h₁, h₂, reassoc_of% ha, reassoc_of% hb]

/-- The isomorphisms `baseChangeTensorIsoX` commute with the differentials of the total complexes.
-/
theorem baseChangeTensorIsoX_comm (φ : R →+* R')
    (K : CochainComplex (ModuleCat R) ℤ) (L : CochainComplex (ModuleCat R') ℤ)
    (i j : ℤ) (hij : (ComplexShape.up ℤ).Rel i j) :
    (baseChangeTensorIsoX φ K L i).hom ≫ ((CochainComplex.restrictScalars φ).obj L ⊗ K).d i j
      = ((CochainComplex.restrictScalars φ).obj (L ⊗ (CochainComplex.extendScalars φ).obj K)).d i j
        ≫ (baseChangeTensorIsoX φ K L j).hom := by
  refine GradedObject.Monoidal.map_tensorObj_ext (ModuleCat.restrictScalars φ) fun q p h ↦ ?_
  have hij' : i + 1 = j := hij
  exact Functor.map_comp_comp_eq (ModuleCat.restrictScalars φ) (ι_tensorObj_d_eq L _ h hij')
    (ι_tensorObj_d_eq ((CochainComplex.restrictScalars φ).obj L) K h hij')
    (baseChangeTensorIsoX_hom_ι φ K L i q p h) (baseChangeTensorIsoX_hom_ι φ K L j _ _ _)
    (baseChangeTensorIsoX_hom_ι φ K L j _ _ _) (projectionFormulaIso_natural_left φ (K.X p) _)
    (projectionFormulaIso_natural_right φ (L.X q) _)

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
