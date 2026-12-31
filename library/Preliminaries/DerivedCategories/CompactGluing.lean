/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/CompactGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.CompactObjects.ThickSubcategory
public import Preliminaries.DerivedCategories.CompactObjects.CellStructure
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.DerivedCategories.CoproductComparison

/-!
# Gluing objects and compact objects

Let `T` be a pretriangulated category with functors `a_U : T ⥤ T_U` and `a_V : T ⥤ T_V` that have
fully faithful right adjoints `R_U` and `R_V`, and let `b_U : T_U ⥤ T_W` and `b_V : T_V ⥤ T_W` have
right adjoints `S_U` and `S_V`. An example are the restrictions of the derived categories of
quasi-coherent modules for a scheme `X = U ∪ V` with `W = U ∩ V`.

## Main results

* `CategoryTheory.Pretriangulated.exists_glue`: objects `A` of `T_U` and `Q` of `T_V` with
  `b_U(A) ≅ b_V(Q)` are the images of one object of `T`.
* `CategoryTheory.Pretriangulated.isCompactObject_of_isCompactObject_restrict`: an object of `T`
  with compact images in `T_U` and `T_V` is compact.

## References

* [Stacks Project, Tag 08DG](https://stacks.math.columbia.edu/tag/08DG)
* [Stacks Project, Tag 09IM](https://stacks.math.columbia.edu/tag/09IM)
* [Stacks Project, Tag 09IS](https://stacks.math.columbia.edu/tag/09IS)
-/

@[expose] public section

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory.Pretriangulated

open Category Limits Preadditive

/-! ### The fibre of a map out of a direct sum -/

section Fibre

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Let `R ⟶ M₁ ⊞ M₂ ⟶ M₃ ⟶ R⟦1⟧` be a distinguished triangle such that `M₂ ⟶ M₃` is an isomorphism.
Then `R ⟶ M₁` is an isomorphism. -/
lemma isIso_comp_fst_of_isIso_inr_comp {R M₁ M₂ M₃ : D} (B : BinaryBicone M₁ M₂)
    (hB : B.fst ≫ B.inl + B.snd ≫ B.inr = 𝟙 B.pt) (u : R ⟶ B.pt) (d : B.pt ⟶ M₃)
    (w : M₃ ⟶ R⟦(1 : ℤ)⟧) (hT : Triangle.mk u d w ∈ distTriang D) (hd : IsIso (B.inr ≫ d)) :
    IsIso (u ≫ B.fst) := by
  have hud : u ≫ d = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hu : u ≫ B.fst ≫ B.inl + u ≫ B.snd ≫ B.inr = u := by rw [← comp_add, hB, comp_id]
  have : Epi d := epi_of_epi_fac (rfl : B.inr ≫ d = _)
  have : Mono u := (Triangle.mor₃_eq_zero_iff_mono₁ _ hT).1
    ((Triangle.mor₃_eq_zero_iff_epi₂ _ hT).2 ‹_›)
  have hsnd : u ≫ B.fst ≫ B.inl ≫ d ≫ inv (B.inr ≫ d) = -(u ≫ B.snd) := by
    rw [eq_neg_iff_add_eq_zero, ← cancel_mono (B.inr ≫ d), add_comp, zero_comp]
    simpa [hud] using congrArg (· ≫ d) hu
  obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ hT
    (B.inl - B.inl ≫ d ≫ inv (B.inr ≫ d) ≫ B.inr) (by simp)
  dsimp at a ha
  refine ⟨a, ?_, ?_⟩
  · rw [← cancel_mono u, assoc, assoc, ← ha, id_comp, comp_sub, comp_sub, reassoc_of% hsnd,
      neg_comp, sub_neg_eq_add, assoc, hu]
  · rw [← assoc, ← ha, sub_comp, B.inl_fst]
    simp

/-- Let `R ⟶ M₁ ⊞ M₂ ⟶ M₃ ⟶ R⟦1⟧` be a distinguished triangle such that `M₁ ⟶ M₃` is an isomorphism.
Then `R ⟶ M₂` is an isomorphism. -/
lemma isIso_comp_snd_of_isIso_inl_comp {R M₁ M₂ M₃ : D} (B : BinaryBicone M₁ M₂)
    (hB : B.fst ≫ B.inl + B.snd ≫ B.inr = 𝟙 B.pt) (u : R ⟶ B.pt) (d : B.pt ⟶ M₃)
    (w : M₃ ⟶ R⟦(1 : ℤ)⟧) (hT : Triangle.mk u d w ∈ distTriang D) (hd : IsIso (B.inl ≫ d)) :
    IsIso (u ≫ B.snd) :=
  isIso_comp_fst_of_isIso_inr_comp
    { pt := B.pt, fst := B.snd, snd := B.fst, inl := B.inr, inr := B.inl }
    ((add_comm _ _).trans hB) u d w hT hd

end Fibre

/-! ### Units of an adjunction with invertible counit -/

section Unit

variable {C : Type u₁} [Category.{v₁} C] {E : Type u₂} [Category.{v₂} E]
  {a : C ⥤ E} {R : E ⥤ C} (adj : a ⊣ R)

/-- If the counit of an adjunction is an isomorphism, then so is the image of the unit under the
left adjoint. -/
private lemma isIso_map_unit_app [IsIso adj.counit] (X : C) : IsIso (a.map (adj.unit.app X)) :=
  isIso_of_comp_hom_eq_id (adj.counit.app (a.obj X)) (adj.left_triangle_components X)

include adj in
/-- If the counit of an adjunction is an isomorphism, then so is the unit at the objects in the
image of the right adjoint. -/
lemma isIso_unit_app_obj [IsIso adj.counit] (Y : E) : IsIso (adj.unit.app (R.obj Y)) :=
  isIso_of_comp_hom_eq_id (R.map (adj.counit.app Y)) (adj.right_triangle_components Y)

include adj in
/-- If the unit of an adjunction is an isomorphism at an object, then so it is at every isomorphic
one. -/
lemma isIso_unit_app_of_iso {X X' : C} (e : X ≅ X') (h : IsIso (adj.unit.app X')) :
    IsIso (adj.unit.app X) := by
  have hη : adj.unit.app X = e.hom ≫ adj.unit.app X' ≫ R.map (a.map e.inv) := by
    have := adj.unit.naturality e.hom
    dsimp at this
    rw [reassoc_of% this, ← R.map_comp, ← a.map_comp, e.hom_inv_id, a.map_id, R.map_id,
      comp_id]
  rw [hη]
  infer_instance

include adj in
/-- Let the counit of an adjunction be an isomorphism and let the right adjoint commute with the
shift. If the unit is an isomorphism at `X`, then so it is at `X⟦n⟧`. -/
lemma isIso_unit_app_shift [IsIso adj.counit] [HasShift C ℤ] [HasShift E ℤ] [R.CommShift ℤ]
    {X : C} (h : IsIso (adj.unit.app X)) (n : ℤ) : IsIso (adj.unit.app (X⟦n⟧)) :=
  isIso_unit_app_of_iso adj
    ((shiftFunctor C n).mapIso (asIso (adj.unit.app X)) ≪≫ (R.commShiftIso n).symm.app _)
    (isIso_unit_app_obj adj _)

include adj in
/-- Let the right adjoint preserve a coproduct. If the unit is an isomorphism at the summands, then
so it is at the coproduct. -/
lemma isIso_unit_app_of_isColimit {I : Type*} {A : I → C} {S : C} (j : ∀ i, A i ⟶ S)
    (hc : IsColimit (Cofan.mk S j)) [PreservesColimitsOfShape (Discrete I) R]
    (hA : ∀ i, IsIso (adj.unit.app (A i))) : IsIso (adj.unit.app S) := by
  have := adj.leftAdjoint_preservesColimits
  let hc' : IsColimit (Cofan.mk ((a ⋙ R).obj S) fun i ↦ (a ⋙ R).map (j i)) :=
    isColimitCofanMkObjOfIsColimit (a ⋙ R) A j hc
  let ψ : (a ⋙ R).obj S ⟶ S := Cofan.IsColimit.desc hc' fun i ↦ inv (adj.unit.app (A i)) ≫ j i
  have hψ : ∀ i, R.map (a.map (j i)) ≫ ψ = inv (adj.unit.app (A i)) ≫ j i := fun i ↦
    Cofan.IsColimit.fac hc' _ i
  have hnat : ∀ i, j i ≫ adj.unit.app S = adj.unit.app (A i) ≫ R.map (a.map (j i)) := fun i ↦
    adj.unit.naturality (j i)
  refine ⟨ψ, ?_, ?_⟩
  · refine Cofan.IsColimit.hom_ext hc _ _ fun i ↦ ?_
    change j i ≫ _ = j i ≫ _
    rw [reassoc_of% (hnat i), hψ, IsIso.hom_inv_id_assoc]
    exact (comp_id _).symm
  · refine Cofan.IsColimit.hom_ext hc' _ _ fun i ↦ ?_
    change R.map (a.map (j i)) ≫ _ = R.map (a.map (j i)) ≫ _
    rw [reassoc_of% (hψ i), hnat, IsIso.inv_hom_id_assoc]
    exact (comp_id _).symm

end Unit

/-! ### Glueing -/

section Glue

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {TU : Type u₂} [Category.{v₂} TU] [Preadditive TU] [HasZeroObject TU] [HasShift TU ℤ]
  [∀ n : ℤ, (shiftFunctor TU n).Additive] [Pretriangulated TU]
  {TV : Type u₃} [Category.{v₃} TV] [Preadditive TV] [HasZeroObject TV] [HasShift TV ℤ]
  [∀ n : ℤ, (shiftFunctor TV n).Additive] [Pretriangulated TV]
  {TW : Type u₄} [Category.{v₄} TW] [Preadditive TW] [HasZeroObject TW] [HasShift TW ℤ]
  [∀ n : ℤ, (shiftFunctor TW n).Additive] [Pretriangulated TW]
  {aU : T ⥤ TU} {aV : T ⥤ TV} {RU : TU ⥤ T} {RV : TV ⥤ T}
  {bU : TU ⥤ TW} {bV : TV ⥤ TW} {SU : TW ⥤ TU} {SV : TW ⥤ TV}

/-- Let the counit of `b_V ⊣ S_V` be an isomorphism, and let `a_U(R_V(Q)) ≅ S_U(b_V(Q))` for all
`Q`. Then the image under `a_U` and `R_V` of the unit of `b_V ⊣ S_V` is an isomorphism. -/
private lemma isIso_map_map_unit_app (adjV' : bV ⊣ SV) [SU.PreservesZeroMorphisms]
    [aU.CommShift ℤ] [aU.IsTriangulated] [bV.CommShift ℤ] [bV.IsTriangulated]
    [RV.CommShift ℤ] [RV.IsTriangulated] [IsIso adjV'.counit]
    (βUV : ∀ Q : TV, aU.obj (RV.obj Q) ≅ SU.obj (bV.obj Q)) (Q : TV) :
    IsIso (aU.map (RV.map (adjV'.unit.app Q))) := by
  obtain ⟨C, g, h, hC⟩ := distinguished_cocone_triangle (adjV'.unit.app Q)
  have hbC : IsZero (bV.obj C) := Triangle.isZero₃_of_isIso₁ _ (bV.map_distinguished _ hC)
    (isIso_map_unit_app adjV' Q)
  exact (Triangle.isZero₃_iff_isIso₁ _ (aU.map_distinguished _ (RV.map_distinguished _ hC))).1
    ((SU.map_isZero hbC).of_iso (βUV C))

/-- Let `a_U ⊣ R_U`, `a_V ⊣ R_V` and `b_V ⊣ S_V` be adjunctions such that the counits are
isomorphisms and `a_U`, `a_V`, `b_V` and `R_V` are exact, with `a_V(R_U(A)) ≅ S_V(b_U(A))` and
`a_U(R_V(Q)) ≅ S_U(b_V(Q))` for all `A` and `Q`. Then objects `A` of `T_U` and `Q` of `T_V` with
`b_U(A) ≅ b_V(Q)` are the images of one object of `T`. -/
theorem exists_glue (adjU : aU ⊣ RU) (adjV : aV ⊣ RV) (adjV' : bV ⊣ SV)
    [aU.Additive] [aV.Additive] [SU.PreservesZeroMorphisms]
    [aU.CommShift ℤ] [aU.IsTriangulated] [aV.CommShift ℤ] [aV.IsTriangulated]
    [bV.CommShift ℤ] [bV.IsTriangulated] [RV.CommShift ℤ] [RV.IsTriangulated]
    [IsIso adjU.counit] [IsIso adjV.counit] [IsIso adjV'.counit]
    (βVU : ∀ A : TU, aV.obj (RU.obj A) ≅ SV.obj (bU.obj A))
    (βUV : ∀ Q : TV, aU.obj (RV.obj Q) ≅ SU.obj (bV.obj Q))
    (A : TU) (Q : TV) (φ : bU.obj A ≅ bV.obj Q) :
    ∃ R : T, Nonempty (aU.obj R ≅ A) ∧ Nonempty (aV.obj R ≅ Q) := by
  let d₁ : RU.obj A ⟶ RV.obj (SV.obj (bV.obj Q)) :=
    adjV.homEquiv _ _ ((βVU A).hom ≫ SV.map φ.hom)
  let d₂ : RV.obj Q ⟶ RV.obj (SV.obj (bV.obj Q)) := RV.map (adjV'.unit.app Q)
  obtain ⟨R, u, w, hT⟩ := distinguished_cocone_triangle₁ (biprod.desc d₁ d₂)
  refine ⟨R, ⟨?_⟩, ⟨?_⟩⟩
  · have hB := congrArg aU.map (biprod.total (X := RU.obj A) (Y := RV.obj Q))
    rw [aU.map_add, aU.map_comp, aU.map_comp, aU.map_id] at hB
    have hd : IsIso (aU.map biprod.inr ≫ aU.map (biprod.desc d₁ d₂)) := by
      rw [← aU.map_comp, biprod.inr_desc]
      exact isIso_map_map_unit_app adjV' βUV Q
    have : IsIso (aU.map u ≫ aU.map biprod.fst) :=
      isIso_comp_fst_of_isIso_inr_comp (aU.mapBinaryBicone (BinaryBiproduct.bicone _ _)) hB
        (aU.map u) (aU.map (biprod.desc d₁ d₂)) _ (aU.map_distinguished _ hT) hd
    exact asIso (aU.map u ≫ aU.map biprod.fst) ≪≫ asIso (adjU.counit.app A)
  · have hB := congrArg aV.map (biprod.total (X := RU.obj A) (Y := RV.obj Q))
    rw [aV.map_add, aV.map_comp, aV.map_comp, aV.map_id] at hB
    have hd : IsIso (aV.map biprod.inl ≫ aV.map (biprod.desc d₁ d₂)) := by
      rw [← aV.map_comp, biprod.inl_desc]
      have h₁ : (adjV.homEquiv _ _).symm d₁ = (βVU A).hom ≫ SV.map φ.hom :=
        Equiv.symm_apply_apply _ _
      rw [Adjunction.homEquiv_counit] at h₁
      have h₂ : aV.map d₁ = ((βVU A).hom ≫ SV.map φ.hom) ≫ inv (adjV.counit.app _) := by
        rw [← h₁, assoc, IsIso.hom_inv_id, comp_id]
      rw [h₂]
      infer_instance
    have : IsIso (aV.map u ≫ aV.map biprod.snd) :=
      isIso_comp_snd_of_isIso_inl_comp (aV.mapBinaryBicone (BinaryBiproduct.bicone _ _)) hB
        (aV.map u) (aV.map (biprod.desc d₁ d₂)) _ (aV.map_distinguished _ hT) hd
    exact asIso (aV.map u ≫ aV.map biprod.snd) ≪≫ asIso (adjV.counit.app Q)

end Glue

/-! ### Compactness from two restrictions -/

section Compact

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T]
  {TU : Type u₂} [Category.{v₂} TU] [Preadditive TU]
  {a : T ⥤ TU} {R : TU ⥤ T}

/-- Let `a ⊣ R` be an adjunction of additive functors and `K` an object with `a(K)` compact. Then
`Hom(K, -)` preserves a coproduct if the unit is an isomorphism at the summands and at the
coproduct. -/
lemma bijective_cofanMap_of_isIso_unit (adj : a ⊣ R) [a.Additive] [R.Additive] (K : T)
    (hK : IsCompactObject.{w} (a.obj K)) {I : Type w} [DecidableEq I] {A : I → T} {S : T}
    (j : ∀ i, A i ⟶ S) (hc : IsColimit (Cofan.mk S j))
    (hA : ∀ i, IsIso (adj.unit.app (A i))) (hS : IsIso (adj.unit.app S)) :
    Function.Bijective (cofanMap K j) := by
  have := adj.leftAdjoint_preservesColimits
  refine bijective_cofanMap_of_iso K _ j (fun i ↦ (asIso (adj.unit.app (A i))).symm)
    (asIso (adj.unit.app S)).symm (fun i ↦ ?_)
    (bijective_cofanMap_of_adjunction adj K hK (fun i ↦ a.map (j i))
      (isColimitCofanMkObjOfIsColimit a A j hc))
  have := adj.unit.naturality (j i)
  dsimp at this ⊢
  rw [← cancel_epi (adj.unit.app (A i)), IsIso.hom_inv_id_assoc, ← reassoc_of% this,
    IsIso.hom_inv_id, comp_id]

variable [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T]
  {TV : Type u₃} [Category.{v₃} TV] [Preadditive TV] [HasZeroObject TV] [HasShift TV ℤ]
  [∀ n : ℤ, (shiftFunctor TV n).Additive] [Pretriangulated TV] [HasShift TU ℤ]
  {aU : T ⥤ TU} {aV : T ⥤ TV} {RU : TU ⥤ T} {RV : TV ⥤ T}

/-- Let `a_U ⊣ R_U` and `a_V ⊣ R_V` be adjunctions of additive functors such that the counits are
isomorphisms, `a_V` is exact, `R_U` commutes with the shift, and `R_U` and `R_V` preserve
coproducts. Let the unit of `a_U ⊣ R_U` be an isomorphism at the objects `N` with `a_V(N) = 0`. Then
an object `K` with `a_U(K)` and `a_V(K)` compact is compact. -/
theorem isCompactObject_of_isCompactObject_restrict [HasCoproducts.{w} T]
    (adjU : aU ⊣ RU) (adjV : aV ⊣ RV) [aU.Additive] [aV.Additive] [RU.Additive] [RV.Additive]
    [aV.CommShift ℤ] [aV.IsTriangulated] [RU.CommShift ℤ]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) RU]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) RV]
    [IsIso adjU.counit] [IsIso adjV.counit]
    (hker : ∀ N : T, IsZero (aV.obj N) → IsIso (adjU.unit.app N))
    (K : T) (hU : IsCompactObject.{w} (aU.obj K)) (hV : IsCompactObject.{w} (aV.obj K)) :
    IsCompactObject.{w} K := by
  constructor
  intro I _ E _
  change Function.Bijective (cofanMap K (Limits.Sigma.ι E))
  refine ⟨injective_cofanMap K _ (coproductIsCoproduct E), ?_⟩
  choose N g h hT using fun i ↦ distinguished_cocone_triangle (adjV.unit.app (E i))
  let Tt : I → Triangle T := fun i ↦ Triangle.mk (adjV.unit.app (E i)) (g i) (h i)
  let φ : ∀ i, Tt i ⟶ coproductTriangle Tt := fun i ↦
    { hom₁ := Limits.Sigma.ι (fun i ↦ (Tt i).obj₁) i
      hom₂ := Limits.Sigma.ι (fun i ↦ (Tt i).obj₂) i
      hom₃ := Limits.Sigma.ι (fun i ↦ (Tt i).obj₃) i
      comm₁ := by simp [coproductTriangle]
      comm₂ := by simp [coproductTriangle]
      comm₃ := by simp [coproductTriangle] }
  have hNzero : ∀ i, IsZero (aV.obj (N i)) := fun i ↦
    Triangle.isZero₃_of_isIso₁ _ (aV.map_distinguished _ (hT i)) (isIso_map_unit_app adjV _)
  have hNU : ∀ i, IsIso (adjU.unit.app (N i)) := fun i ↦ hker _ (hNzero i)
  have hsumN : IsIso (adjU.unit.app (∐ N)) :=
    isIso_unit_app_of_isColimit adjU _ (coproductIsCoproduct N) hNU
  refine surjective_cofanMap_of_triangleHom K Tt (coproductTriangle Tt) φ hT
    (coproductTriangle_distinguished Tt hT) ?_ (injective_cofanMap K _ (coproductIsCoproduct _)) ?_
  · exact (bijective_cofanMap_of_isIso_unit adjV K hV _ (coproductIsCoproduct _)
      (fun i ↦ isIso_unit_app_obj adjV _) (isIso_unit_app_of_isColimit adjV _
        (coproductIsCoproduct _) fun i ↦ isIso_unit_app_obj adjV _)).2
  · have hc : IsColimit (Cofan.mk ((∐ N)⟦(-1 : ℤ)⟧)
        fun i ↦ (Limits.Sigma.ι N i)⟦(-1 : ℤ)⟧') :=
      isColimitCofanMkObjOfIsColimit (shiftFunctor T (-1 : ℤ)) N _ (coproductIsCoproduct N)
    exact (bijective_cofanMap_of_isIso_unit adjU K hU _ hc
      (fun i ↦ isIso_unit_app_shift adjU (hNU i) _) (isIso_unit_app_shift adjU hsumN _)).2

end Compact

end CategoryTheory.Pretriangulated
