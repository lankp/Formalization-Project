/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisGlueObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionModulePushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleDerivedPushforwardAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisGlueing
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplementClauses
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension

/-!
# The glued object of an elementary distinguished square

Let `(U ⊆ X, j_V : V ⟶ X)` be an elementary distinguished square of algebraic spaces and `P = U ×_X
V`.  An object `A` of `D(𝒪_U)`, an object `B` of `D(𝒪_V)` and an isomorphism `A|_P ≅ B|_P` come from
an object of `D(𝒪_X)`.

## Main results

* `CategoryTheory.isIso_fst_of_distinguished_triangle`,
  `CategoryTheory.isIso_map_fst_of_distinguished_triangle`
* `CategoryTheory.isIso_of_isIso_map_of_bijective_comp_on_kernel`: a criterion for a morphism that a
  triangulated functor inverts to be an isomorphism.
* `CategoryTheory.exists_glue_of_restrictionData`: glueing in pretriangulated categories.
* `AlgebraicGeometry.Space.isIso_etaleModuleLowerShriekAdjunction_unit`,
  `AlgebraicGeometry.Space.isIso_counit_mapDerivedCategory_of_isOpenImmersion`: the adjunctions of
  the restriction along an open immersion.
* `AlgebraicGeometry.Space.exists_glued_object`

## References

* [Stacks Project, Tag 08GG](https://stacks.math.columbia.edu/tag/08GG)
* [Stacks Project, Tag 08HA](https://stacks.math.columbia.edu/tag/08HA)
* [Stacks Project, Tag 08HB](https://stacks.math.columbia.edu/tag/08HB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

namespace CategoryTheory

section Construct

/-- Let `L ⊣ R`.  If `L Z` is zero, then every morphism `Z ⟶ R A` is zero. -/
theorem hom_eq_zero_of_isZero_leftAdjoint {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] [Preadditive C] [Preadditive D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [L.Additive] {Z : C} (hZ : IsZero (L.obj Z)) {A : D} (f : Z ⟶ R.obj A) : f = 0 := by
  apply (adj.homEquiv Z A).symm.injective
  rw [adj.homAddEquiv_symm_zero]
  exact hZ.eq_of_src _ _

/-- Let `L ⊣ R`.  If `R A` is zero, then every morphism `L Z ⟶ A` is zero. -/
theorem hom_eq_zero_of_isZero_rightAdjoint {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] [HasZeroMorphisms D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) {A : D} (hA : IsZero (R.obj A)) {Z : C} (f : L.obj Z ⟶ A) : f = 0 :=
  (adj.homEquiv Z A).injective (hA.eq_of_tgt _ _)

/-- Let `L ⊣ R` with `R` additive.  A morphism `X ⟶ R Y` is zero if its transpose is. -/
private theorem eq_zero_of_homEquiv_symm_eq_zero {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] [Preadditive C] [Preadditive D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [R.Additive] {X : C} {Y : D} (f : X ⟶ R.obj Y) (h : (adj.homEquiv X Y).symm f = 0) :
    f = 0 := by
  rw [← (adj.homEquiv X Y).apply_symm_apply f, h, Adjunction.homEquiv_unit, Functor.map_zero,
    comp_zero]

/-- Let `sh_U ⊣ r_U`, `r_V ⊣ R_V` and `sh_P ⊣ r_{VP}` be adjunctions with `r_{UP} ⋙ sh_P ≅ sh_U ⋙
r_V`. If `r_{VP} Z` is zero, then `r_U (R_V Z)` is zero. -/
theorem isZero_restrict_rightAdjoint_of_isZero_restrict {DX : Type u₁} [Category.{v₁} DX]
    [Preadditive DX] {DU : Type u₂} [Category.{v₂} DU] [Preadditive DU] {DV : Type u₃}
    [Category.{v₃} DV] [Preadditive DV] {DP : Type u₄} [Category.{v₄} DP]
    {rU : DX ⥤ DU} {shU : DU ⥤ DX} (adjU : shU ⊣ rU)
    {rV : DX ⥤ DV} {RV : DV ⥤ DX} (adjV : rV ⊣ RV)
    {rVP : DV ⥤ DP} {shP : DP ⥤ DV} (adjP : shP ⊣ rVP)
    {rUP : DU ⥤ DP} (e : rUP ⋙ shP ≅ shU ⋙ rV) [rU.Additive] [RV.Additive]
    {Z : DV} (hZ : IsZero (rVP.obj Z)) : IsZero (rU.obj (RV.obj Z)) := by
  rw [IsZero.iff_id_eq_zero]
  have hV : ∀ β : rV.obj (shU.obj (rU.obj (RV.obj Z))) ⟶ Z, β = 0 := by
    intro β
    have h := hom_eq_zero_of_isZero_rightAdjoint adjP hZ (e.hom.app (rU.obj (RV.obj Z)) ≫ β)
    calc β = e.inv.app (rU.obj (RV.obj Z)) ≫ e.hom.app (rU.obj (RV.obj Z)) ≫ β := by simp
      _ = 0 := by rw [h, comp_zero]
  have hX : ∀ α : shU.obj (rU.obj (RV.obj Z)) ⟶ RV.obj Z, α = 0 := fun α ↦
    eq_zero_of_homEquiv_symm_eq_zero adjV α (hV _)
  exact eq_zero_of_homEquiv_symm_eq_zero adjU (𝟙 _) (hX _)

/-- Let `F ⟶ A ⊞ B ⟶ W ⟶ F[1]` be distinguished.  If `B ⟶ W` is an isomorphism, then so is `F ⟶ A`.
-/
theorem isIso_fst_of_distinguished_triangle {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {F A B W : C} (f : F ⟶ A ⊞ B) (a : A ⟶ W) (b : B ⟶ W) (δ : W ⟶ F⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f (biprod.desc a b) δ ∈ distTriang C) [IsIso b] :
    IsIso (f ≫ biprod.fst) := by
  have hb : Epi (biprod.desc a b) := by
    have : IsSplitEpi (biprod.desc a b) :=
      IsSplitEpi.mk' ⟨inv b ≫ biprod.inr, by simp⟩
    infer_instance
  have hf : Mono f := Triangle.mono₁ _ hT (Triangle.mor₃_eq_zero_of_epi₂ _ hT hb)
  have hz : f ≫ biprod.desc a b = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hf₂ : f ≫ biprod.snd = -(f ≫ biprod.fst ≫ a ≫ inv b) := by
    apply (cancel_mono b).1
    have h : f ≫ biprod.fst ≫ a + f ≫ biprod.snd ≫ b = 0 := by
      simpa only [biprod.desc_eq, Preadditive.comp_add, Category.assoc] using hz
    simpa using eq_neg_of_add_eq_zero_right h
  apply isIso_of_yoneda_map_bijective
  intro Z
  constructor
  · intro x y hxy
    apply (cancel_mono f).1
    apply biprod.hom_ext
    · simpa only [Category.assoc] using hxy
    · simp only [Category.assoc, hf₂, Preadditive.comp_neg]
      simpa only [← Category.assoc] using congrArg (fun q ↦ -(q ≫ a ≫ inv b)) hxy
  · intro x
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ hT
      (biprod.lift x (-(x ≫ a ≫ inv b))) (by simp)
    refine ⟨y, ?_⟩
    simpa only [Triangle.mk_mor₁, Category.assoc, biprod.lift_fst] using
      (congrArg (fun q ↦ q ≫ biprod.fst) hy).symm

/-- Let `F ⟶ A ⊞ B ⟶ W ⟶ F[1]` be distinguished and `L` a triangulated functor.  If `L` inverts `B ⟶
W`, then it inverts `F ⟶ A`. -/
theorem isIso_map_fst_of_distinguished_triangle {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (L : C ⥤ D) [L.CommShift ℤ] [L.IsTriangulated]
    {F A B W : C} (t : F ⟶ A ⊞ B) (a : A ⟶ W) (b : B ⟶ W) (δ : W ⟶ F⟦(1 : ℤ)⟧)
    (hT : Triangle.mk t (biprod.desc a b) δ ∈ distTriang C) [IsIso (L.map b)] :
    IsIso (L.map (t ≫ biprod.fst)) := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts L
  have hmap : Triangle.mk (L.map t) (L.map (biprod.desc a b))
      (L.map δ ≫ (L.commShiftIso (1 : ℤ)).hom.app F) ∈ distTriang D :=
    L.map_distinguished _ hT
  have hT' : Triangle.mk (L.map t ≫ (L.mapBiprod A B).hom)
      (biprod.desc (L.map a) (L.map b))
      (L.map δ ≫ (L.commShiftIso (1 : ℤ)).hom.app F) ∈ distTriang D := by
    refine isomorphic_distinguished _ hmap _
      (Triangle.isoMk _ _ (Iso.refl _) (L.mapBiprod A B).symm (Iso.refl _) ?_ ?_ ?_)
    · simp only [Triangle.mk_mor₁, Triangle.mk_obj₁, Iso.symm_hom, Iso.refl_hom,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    · simp only [Triangle.mk_mor₂, Triangle.mk_obj₃, Iso.symm_hom, Iso.refl_hom,
        Category.comp_id, biprod.mapBiprod_inv_map_desc]
    · simp
  have h := isIso_fst_of_distinguished_triangle _ _ _ _ hT'
  simpa only [Functor.map_comp, Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst] using h

/-- Let `P` be a triangulated functor and `g : X ⟶ Y` a morphism with `P g` an isomorphism.  If
`Hom(Z, X) ⟶ Hom(Z, Y)` is bijective for each `Z` with `P Z = 0`, then `g` is an isomorphism. -/
theorem isIso_of_isIso_map_of_bijective_comp_on_kernel {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (P : C ⥤ D) [P.CommShift ℤ] [P.IsTriangulated]
    {X Y : C} (g : X ⟶ Y) [IsIso (P.map g)]
    (hg : ∀ Z, IsZero (P.obj Z) → Function.Bijective (fun a : Z ⟶ X ↦ a ≫ g)) : IsIso g := by
  obtain ⟨K, b, δ, hT⟩ := distinguished_cocone_triangle g
  let T := Triangle.mk g b δ
  have hK : IsZero (P.obj K) :=
    (P.mapTriangle.obj T).isZero₃_of_isIso₁ (P.map_distinguished T hT)
      (by change IsIso (P.map g); infer_instance)
  have hK' : IsZero (P.obj (K⟦(-1 : ℤ)⟧)) :=
    ((shiftFunctor D (-1)).map_isZero hK).of_iso ((P.commShiftIso (-1)).app K)
  have hα : T.invRotate.mor₁ = 0 := by
    apply (hg _ hK').1
    exact (comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang T hT)).trans zero_comp.symm
  have hm : Mono g := T.invRotate.mono₂ (inv_rot_of_distTriang T hT) hα
  have hδ : δ = 0 := T.mor₃_eq_zero_of_mono₁ hT hm
  obtain ⟨a, ha⟩ := T.coyoneda_exact₃ hT (𝟙 K) (by change 𝟙 K ≫ δ = 0; simp [hδ])
  obtain ⟨a', ha'⟩ := (hg K hK).2 a
  have hid : 𝟙 K = 0 := by
    rw [ha, ← ha', Category.assoc]
    change a' ≫ (g ≫ b) = 0
    have hgb : g ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [hgb, comp_zero]
  exact (T.isZero₃_iff_isIso₁ hT).mp ((IsZero.iff_id_eq_zero K).mpr hid)

/-- Let `F ⟶ A ⊞ B ⟶ W ⟶ F[1]` be distinguished with first map `(u, v)`, and let `Z` have no nonzero
morphism to `A`, `W` or `W[-1]`.  Then `v` gives a bijection `Hom(Z, F) ⟶ Hom(Z, B)`. -/
theorem bijective_comp_snd_of_distinguished_triangle {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {F A B W Z : C} (u : F ⟶ A) (v : F ⟶ B) (d : A ⊞ B ⟶ W) (δ : W ⟶ F⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (biprod.lift u v) d δ ∈ distTriang C)
    (hA : ∀ a : Z ⟶ A, a = 0) (hW : ∀ a : Z ⟶ W, a = 0)
    (hW' : ∀ a : Z ⟶ W⟦(-1 : ℤ)⟧, a = 0) :
    Function.Bijective (fun a : Z ⟶ F ↦ a ≫ v) := by
  constructor
  · intro a b hab
    apply sub_eq_zero.mp
    have ht : (a - b) ≫ biprod.lift u v = 0 := by
      apply biprod.hom_ext
      · simpa only [Category.assoc, biprod.lift_fst, zero_comp] using hA ((a - b) ≫ u)
      · simp only [Category.assoc, biprod.lift_snd, zero_comp, Preadditive.sub_comp, hab, sub_self]
    obtain ⟨c, hc⟩ := (Triangle.mk (biprod.lift u v) d δ).invRotate.coyoneda_exact₂
      (inv_rot_of_distTriang _ hT) (a - b) ht
    rw [hc, hW' c]
    exact zero_comp
  · intro b
    obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ hT (biprod.lift 0 b)
      (hW (biprod.lift 0 b ≫ d))
    refine ⟨a, ?_⟩
    simpa only [Triangle.mk_mor₁, Category.assoc, biprod.lift_snd] using
      (congrArg (fun t ↦ t ≫ biprod.snd) ha).symm

/-- Let `a : L ⊣ R` and `b : E ⊣ L`, and let the unit of `b` at `Z` be an isomorphism.  If `v : F ⟶
R B` gives a bijection on morphisms from `E Z`, then its transpose `L F ⟶ B` gives a bijection on
morphisms from `Z`. -/
theorem bijective_comp_of_adjunctions {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {L : C ⥤ D} {R E : D ⥤ C} (a : L ⊣ R) (b : E ⊣ L)
    (Z : D) [IsIso (b.unit.app Z)] {F : C} {B : D} (v : F ⟶ R.obj B)
    (hv : Function.Bijective (fun x : E.obj Z ⟶ F ↦ x ≫ v)) :
    Function.Bijective (fun x : Z ⟶ L.obj F ↦ x ≫ (a.homEquiv F B).symm v) := by
  let eL := b.homEquiv Z F
  let eR : (E.obj Z ⟶ R.obj B) ≃ (Z ⟶ B) :=
    (a.homEquiv (E.obj Z) B).symm.trans
      { toFun := fun x ↦ b.unit.app Z ≫ x
        invFun := fun x ↦ inv (b.unit.app Z) ≫ x
        left_inv := by intro x; simp
        right_inv := by intro x; simp }
  have ht (x : E.obj Z ⟶ F) : eR (x ≫ v) = eL x ≫ (a.homEquiv F B).symm v := by
    dsimp only [eR, Equiv.trans_apply, Equiv.coe_fn_mk, eL]
    rw [a.homEquiv_naturality_left_symm]
    simp only [Adjunction.homEquiv_apply, Category.assoc]
  simpa only [Function.comp_def, ht, Equiv.apply_symm_apply] using
    eR.bijective.comp (hv.comp eL.symm.bijective)

/-- Let `L ⊣ R`, `H ⊣ T` and `e : L ⋙ Q ≅ H`.  Let `α : R A ⟶ T Z` be the transpose of the composite
of `Q` of the counit with `c : Q A ⟶ Z`.  The transpose of `x ≫ α`, for `x : F ⟶ R A`, is the
composite of `Q` of the transpose of `x` with `c`. -/
theorem adjoint_restriction_map {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {L : C ⥤ D} {R : D ⥤ C} {H : C ⥤ E} {T : E ⥤ C}
    (Q : D ⥤ E) (adjL : L ⊣ R) (adjH : H ⊣ T) (e : L ⋙ Q ≅ H)
    {F : C} {A : D} {Z : E} (x : F ⟶ R.obj A) (c : Q.obj A ⟶ Z) :
    (adjH.homEquiv F Z).symm
        (x ≫ adjH.homEquiv (R.obj A) Z
          (e.inv.app (R.obj A) ≫ Q.map (adjL.counit.app A) ≫ c)) =
      e.inv.app F ≫ Q.map ((adjL.homEquiv F A).symm x) ≫ c := by
  rw [adjH.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
  simpa only [Adjunction.homEquiv_symm_apply, Functor.map_comp, Category.assoc, Functor.comp_map]
    using e.inv.naturality_assoc x (Q.map (adjL.counit.app A) ≫ c)

/-- Let `r_U ⊣ R_U`, `r_V ⊣ R_V` and `r_P ⊣ R_P` be adjunctions out of a pretriangulated category
`C`, let `r_U ⋙ Q_U ≅ r_P` and `r_V ⋙ Q_V ≅ r_P`, and let `c : Q_U A ≅ Q_V B`.  The fibre `F` of the
difference of the maps `R_U A ⟶ R_P (Q_V B)` and `R_V B ⟶ R_P (Q_V B)` has maps to `R_U A` and `R_V
B` whose transposes `r_U F ⟶ A` and `r_V F ⟶ B` give `c`. -/
theorem exists_gluing_triangle {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {W : Type u₄} [Category.{v₄} W]
    [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {LU : C ⥤ D} {RU : D ⥤ C} {LV : C ⥤ E} {RV : E ⥤ C} {H : C ⥤ W} {R : W ⥤ C}
    (PU : D ⥤ W) (PV : E ⥤ W) (adjU : LU ⊣ RU) (adjV : LV ⊣ RV) (adjH : H ⊣ R)
    (eU : LU ⋙ PU ≅ H) (eV : LV ⋙ PV ≅ H)
    (A : D) (B : E) (c : PU.obj A ≅ PV.obj B) :
    let aU := adjH.homEquiv (RU.obj A) (PV.obj B)
      (eU.inv.app (RU.obj A) ≫ PU.map (adjU.counit.app A) ≫ c.hom)
    let aV := adjH.homEquiv (RV.obj B) (PV.obj B)
      (eV.inv.app (RV.obj B) ≫ PV.map (adjV.counit.app B) ≫ 𝟙 _)
    ∃ (F : C) (u : F ⟶ RU.obj A) (v : F ⟶ RV.obj B) (δ : R.obj (PV.obj B) ⟶ F⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.lift u v) (biprod.desc aU (-aV)) δ ∈ distTriang C ∧
        PU.map ((adjU.homEquiv F A).symm u) ≫ c.hom =
          eU.hom.app F ≫ eV.inv.app F ≫ PV.map ((adjV.homEquiv F B).symm v) := by
  dsimp only
  let aU := adjH.homEquiv (RU.obj A) (PV.obj B)
    (eU.inv.app (RU.obj A) ≫ PU.map (adjU.counit.app A) ≫ c.hom)
  let aV := adjH.homEquiv (RV.obj B) (PV.obj B)
    (eV.inv.app (RV.obj B) ≫ PV.map (adjV.counit.app B) ≫ 𝟙 _)
  obtain ⟨F, t, δ, hT⟩ := distinguished_cocone_triangle₁ (biprod.desc aU (-aV))
  have ht : biprod.lift (t ≫ biprod.fst) (t ≫ biprod.snd) = t := by
    apply biprod.hom_ext <;> simp
  refine ⟨F, t ≫ biprod.fst, t ≫ biprod.snd, δ, ?_, ?_⟩
  · simpa only [ht] using hT
  · have hz : t ≫ biprod.desc aU (-aV) = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have he : (t ≫ biprod.fst) ≫ aU = (t ≫ biprod.snd) ≫ aV := by
      rw [← ht, biprod.lift_desc, Preadditive.comp_neg, ← sub_eq_add_neg] at hz
      exact sub_eq_zero.mp hz
    have h := congrArg (adjH.homEquiv F (PV.obj B)).symm he
    rw [adjoint_restriction_map, adjoint_restriction_map] at h
    have h' := congrArg (fun q ↦ eU.hom.app F ≫ q) h
    dsimp only [Functor.id_obj] at h'
    simpa only [Category.assoc, Iso.hom_inv_id_app_assoc, Category.comp_id] using h'

/-- Let `a : L ⊣ R`, `b : Q ⊣ S`, `d : H ⊣ T` and `e : L ⋙ Q ≅ H`.  The transpose under `d` of `Q`
of the counit of `a` is `R` of the unit of `b`, followed by the isomorphism of the right adjoints of
`L ⋙ Q`. -/
theorem adjoint_factor {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {W : Type u₄} [Category.{v₄} W] {L : C ⥤ D} {R : D ⥤ C} {Q : D ⥤ W} {S : W ⥤ D}
    {H : C ⥤ W} {T : W ⥤ C} (a : L ⊣ R) (b : Q ⊣ S) (d : H ⊣ T) (e : L ⋙ Q ≅ H) (B : D) :
    d.homEquiv (R.obj B) (Q.obj B) (e.inv.app (R.obj B) ≫ Q.map (a.counit.app B)) =
      R.map (b.unit.app B) ≫
        (Adjunction.rightAdjointUniq ((a.comp b).ofNatIsoLeft e) d).hom.app (Q.obj B) := by
  apply (d.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, d.homEquiv_naturality_left_symm]
  have key : (d.homEquiv (R.obj ((Q ⋙ S).obj B)) (Q.obj B)).symm
      ((Adjunction.rightAdjointUniq ((a.comp b).ofNatIsoLeft e) d).hom.app (Q.obj B)) =
      ((a.comp b).ofNatIsoLeft e).counit.app (Q.obj B) :=
    Adjunction.homEquiv_symm_rightAdjointUniq_hom_app _ _ _
  rw [key]
  have hcounit : ((a.comp b).ofNatIsoLeft e).counit.app (Q.obj B) =
      e.inv.app (R.obj (S.obj (Q.obj B))) ≫
        Q.map (a.counit.app (S.obj (Q.obj B))) ≫ b.counit.app (Q.obj B) := by
    simp only [Adjunction.ofNatIsoLeft_counit, Adjunction.comp_counit, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, NatTrans.comp_app, Functor.associator_inv_app,
      Functor.associator_hom_app, Functor.rightUnitor_hom_app, Functor.comp_obj,
      Functor.map_id, Category.id_comp]
    simp
  rw [hcounit]
  have hnatE : H.map (R.map (b.unit.app B)) ≫ e.inv.app (R.obj (S.obj (Q.obj B))) =
      e.inv.app (R.obj B) ≫ Q.map (L.map (R.map (b.unit.app B))) :=
    e.inv.naturality (R.map (b.unit.app B))
  have hnatC : L.map (R.map (b.unit.app B)) ≫ a.counit.app (S.obj (Q.obj B)) =
      a.counit.app B ≫ b.unit.app B := a.counit.naturality (b.unit.app B)
  have htri : Q.map (b.unit.app B) ≫ b.counit.app (Q.obj B) = 𝟙 (Q.obj B) :=
    b.left_triangle_components B
  rw [reassoc_of% hnatE, ← Q.map_comp_assoc, hnatC, Q.map_comp, Category.assoc, htri]
  simp

/-- Let `L ⊣ R` with `L` triangulated and the counit an isomorphism, and let `F` be a triangulated
functor with `F Z = 0` if `L Z = 0`.  Then `F` inverts the unit. -/
theorem isIso_map_unit_of_kernel_le {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
    [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [L.CommShift ℤ] [L.IsTriangulated] [IsIso adj.counit]
    (F : C ⥤ E) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ Z, IsZero (L.obj Z) → IsZero (F.obj Z)) (A : C) :
    IsIso (F.map (adj.unit.app A)) := by
  have : IsIso (L.map (adj.unit.app A)) := by
    have : IsIso (L.map (adj.unit.app A) ≫ adj.counit.app (L.obj A)) := by
      rw [adj.left_triangle_components A]
      exact (Iso.refl (L.obj A)).isIso_hom
    exact IsIso.of_isIso_comp_right _ (adj.counit.app (L.obj A))
  obtain ⟨Z, b, δ, hT⟩ := distinguished_cocone_triangle (adj.unit.app A)
  have hL : IsZero (L.obj Z) :=
    (L.mapTriangle.obj _).isZero₃_of_isIso₁ (L.map_distinguished _ hT) (by
      change IsIso (L.map (adj.unit.app A))
      assumption)
  exact ((F.mapTriangle.obj _).isZero₃_iff_isIso₁ (F.map_distinguished _ hT)).mp (hF Z hL)

end Construct

section Glueing

variable {DX : Type u₁} [Category.{v₁} DX] [Preadditive DX] [HasZeroObject DX]
  [HasBinaryBiproducts DX] [HasShift DX ℤ] [∀ n : ℤ, (shiftFunctor DX n).Additive]
  [Pretriangulated DX]
  {DU : Type u₂} [Category.{v₂} DU] [Preadditive DU] [HasZeroObject DU] [HasShift DU ℤ]
  [∀ n : ℤ, (shiftFunctor DU n).Additive] [Pretriangulated DU]
  {DV : Type u₃} [Category.{v₃} DV] [Preadditive DV] [HasZeroObject DV] [HasShift DV ℤ]
  [∀ n : ℤ, (shiftFunctor DV n).Additive] [Pretriangulated DV]
  {DP : Type u₄} [Category.{v₄} DP] [Preadditive DP] [HasZeroObject DP] [HasShift DP ℤ]
  [∀ n : ℤ, (shiftFunctor DP n).Additive] [Pretriangulated DP]

omit [HasBinaryBiproducts DX] in
/-- Let `rV ⊣ RV`, `rVP ⊣ RVP` and `rP ⊣ RP` with `rV ⋙ rVP ≅ rP`, and suppose that the counit of
`rVP ⊣ RVP` is an isomorphism and that `RV ⋙ rU` vanishes on the kernel of `rVP`.  Then `rU` takes
the canonical map `RV B ⟶ RP (rVP B)` to an isomorphism. -/
private theorem isIso_map_homEquiv_of_kernel_le (rU : DX ⥤ DU)
    {rV : DX ⥤ DV} {RV : DV ⥤ DX} (adjV : rV ⊣ RV)
    {rP : DX ⥤ DP} {RP : DP ⥤ DX} (adjP : rP ⊣ RP)
    {rVP : DV ⥤ DP} {RVP : DP ⥤ DV} (adjQ : rVP ⊣ RVP) (cmpV : rV ⋙ rVP ≅ rP)
    [rU.CommShift ℤ] [rU.IsTriangulated] [rVP.CommShift ℤ] [rVP.IsTriangulated]
    [RV.CommShift ℤ] [RV.IsTriangulated] [IsIso adjQ.counit]
    (hvanPush : ∀ Z : DV, IsZero (rVP.obj Z) → IsZero (rU.obj (RV.obj Z))) (B : DV) :
    IsIso (rU.map (adjP.homEquiv (RV.obj B) (rVP.obj B)
      (cmpV.inv.app (RV.obj B) ≫ rVP.map (adjV.counit.app B) ≫ 𝟙 _))) := by
  rw [Category.comp_id, adjoint_factor adjV adjQ adjP cmpV, rU.map_comp]
  have : IsIso (rU.map (RV.map (adjQ.unit.app B))) :=
    isIso_map_unit_of_kernel_le adjQ (RV ⋙ rU) hvanPush B
  infer_instance

omit [Preadditive DX] [HasZeroObject DX] [HasBinaryBiproducts DX] [HasShift DX ℤ]
  [∀ n : ℤ, (shiftFunctor DX n).Additive] [Pretriangulated DX] [Preadditive DU] [HasZeroObject DU]
  [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DU n).Additive] [Pretriangulated DU] [Preadditive DV]
  [HasZeroObject DV] [HasShift DV ℤ] [∀ n : ℤ, (shiftFunctor DV n).Additive] [Pretriangulated DV]
  [Preadditive DP] [HasZeroObject DP] [HasShift DP ℤ] [∀ n : ℤ, (shiftFunctor DP n).Additive]
  [Pretriangulated DP] in
/-- If `f` and `g` are isomorphisms with `f|_P ≫ c = g|_P` on `F|_P`, then `c = f⁻¹|_P ≫ g|_P`. -/
private theorem exists_iso_of_map_comp_eq {rU : DX ⥤ DU} {rV : DX ⥤ DV} {rP : DX ⥤ DP}
    {rVP : DV ⥤ DP} (rUP : DU ⥤ DP) (cmpU : rU ⋙ rUP ≅ rP) (cmpV : rV ⋙ rVP ≅ rP)
    {A : DU} {B : DV} (c : rUP.obj A ≅ rVP.obj B) {F : DX} (f : rU.obj F ⟶ A) (g : rV.obj F ⟶ B)
    [IsIso f] [IsIso g]
    (h : rUP.map f ≫ c.hom = cmpU.hom.app F ≫ cmpV.inv.app F ≫ rVP.map g) :
    ∃ (F : DX) (f : rU.obj F ≅ A) (g : rV.obj F ≅ B),
      c.hom = rUP.map f.inv ≫ cmpU.hom.app F ≫ cmpV.inv.app F ≫ rVP.map g.hom := by
  refine ⟨F, asIso f, asIso g, ?_⟩
  rw [asIso_hom, ← h, ← Category.assoc, ← Functor.map_comp, asIso_inv, IsIso.inv_hom_id, rUP.map_id,
    Category.id_comp]

omit [HasZeroObject DU] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DU n).Additive] [Pretriangulated DU]
  [Preadditive DV] [HasZeroObject DV] [HasShift DV ℤ] [∀ n : ℤ, (shiftFunctor DV n).Additive]
  [Pretriangulated DV] [HasZeroObject DP] [∀ n : ℤ, (shiftFunctor DP n).Additive]
  [Pretriangulated DP] in
/-- Let `F ⟶ RU A ⊞ RV B ⟶ RP W` be part of a distinguished triangle, with right adjoints `RU`, `RV`
and `RP` of `rU`, `rV` and `rP`, and let `shV` be left adjoint to `rV`.  If `Z ≅ rV (shV Z)` and
`shV Z` is killed by `rU` and `rP`, then the map `rV F ⟶ B` is bijective on the morphisms out of
`Z`. -/
private theorem bijective_comp_of_isZero_shriek {rU : DX ⥤ DU} {RU : DU ⥤ DX} (adjU : rU ⊣ RU)
    {rV : DX ⥤ DV} {RV : DV ⥤ DX} (adjV : rV ⊣ RV) {rP : DX ⥤ DP} {RP : DP ⥤ DX} (adjP : rP ⊣ RP)
    {shV : DV ⥤ DX} (adjShV : shV ⊣ rV) [rU.Additive] [rP.Additive] [RP.CommShift ℤ]
    {F : DX} {A : DU} {B : DV} {W : DP}
    {u : F ⟶ RU.obj A} {v : F ⟶ RV.obj B} {d : RU.obj A ⊞ RV.obj B ⟶ RP.obj W}
    {δ : RP.obj W ⟶ F⟦(1 : ℤ)⟧} (hT : Triangle.mk (biprod.lift u v) d δ ∈ distTriang DX)
    (Z : DV) [IsIso (adjShV.unit.app Z)] (hU : IsZero (rU.obj (shV.obj Z)))
    (hP : IsZero (rP.obj (shV.obj Z))) :
    Function.Bijective (fun x : Z ⟶ rV.obj F ↦ x ≫ (adjV.homEquiv F B).symm v) := by
  apply bijective_comp_of_adjunctions adjV adjShV Z v
  apply bijective_comp_snd_of_distinguished_triangle u v _ δ hT
  · exact hom_eq_zero_of_isZero_leftAdjoint adjU hU
  · exact hom_eq_zero_of_isZero_leftAdjoint adjP hP
  · intro a
    let iW := (RP.commShiftIso (-1 : ℤ)).app W
    apply (cancel_mono iW.inv).1
    rw [zero_comp]
    exact hom_eq_zero_of_isZero_leftAdjoint adjP hP (a ≫ iW.inv)

/-- Let `DX`, `DU`, `DV`, `DP` be pretriangulated categories with adjunctions `r_U ⊣ R_U`, `r_V ⊣
R_V`, `r_P ⊣ R_P` out of `DX`, `r_{VP} ⊣ R_{VP}` from `DV` to `DP` and `sh_V ⊣ r_V`, and with `r_U ⋙
r_{UP} ≅ r_P` and `r_V ⋙ r_{VP} ≅ r_P`.  Suppose that the counits of `r_U ⊣ R_U` and `r_{VP} ⊣
R_{VP}` are isomorphisms, and that for each `Z` with `r_{VP} Z = 0`

* `r_U (R_V Z)` and `r_U (sh_V Z)` are zero,
* the unit `Z ⟶ r_V (sh_V Z)` is an isomorphism.

Then for `A` in `DU`, `B` in `DV` and `c : r_{UP} A ≅ r_{VP} B` there are an object `F` of `DX` and
isomorphisms `r_U F ≅ A` and `r_V F ≅ B` that give `c`. -/
theorem exists_glue_of_restrictionData
    {rU : DX ⥤ DU} {RU : DU ⥤ DX} (adjU : rU ⊣ RU)
    {rV : DX ⥤ DV} {RV : DV ⥤ DX} (adjV : rV ⊣ RV)
    {rP : DX ⥤ DP} {RP : DP ⥤ DX} (adjP : rP ⊣ RP)
    {rVP : DV ⥤ DP} {RVP : DP ⥤ DV} (adjQ : rVP ⊣ RVP)
    {shV : DV ⥤ DX} (adjShV : shV ⊣ rV)
    (rUP : DU ⥤ DP) (cmpU : rU ⋙ rUP ≅ rP) (cmpV : rV ⋙ rVP ≅ rP)
    [rU.Additive] [rU.CommShift ℤ] [rU.IsTriangulated]
    [rP.Additive] [rUP.Additive]
    [rVP.CommShift ℤ] [rVP.IsTriangulated]
    [RV.CommShift ℤ] [RV.IsTriangulated] [RP.CommShift ℤ]
    (hcU : IsIso adjU.counit) (hcQ : IsIso adjQ.counit)
    (hvanPush : ∀ Z : DV, IsZero (rVP.obj Z) → IsZero (rU.obj (RV.obj Z)))
    (hvanShriek : ∀ Z : DV, IsZero (rVP.obj Z) → IsZero (rU.obj (shV.obj Z)))
    (hunit : ∀ Z : DV, IsZero (rVP.obj Z) → IsIso (adjShV.unit.app Z))
    (A : DU) (B : DV) (c : rUP.obj A ≅ rVP.obj B) :
    ∃ (F : DX) (f : rU.obj F ≅ A) (g : rV.obj F ≅ B),
      c.hom = rUP.map f.inv ≫ cmpU.hom.app F ≫ cmpV.inv.app F ≫ rVP.map g.hom := by
  have := hcU
  have := hcQ
  obtain ⟨F, u, v, δ, hT, hcompat⟩ :=
    exists_gluing_triangle rUP rVP adjU adjV adjP cmpU cmpV A B c
  let f := (adjU.homEquiv F A).symm u
  let g := (adjV.homEquiv F B).symm v
  change rUP.map f ≫ c.hom = cmpU.hom.app F ≫ cmpV.inv.app F ≫ rVP.map g at hcompat
  have haV := isIso_map_homEquiv_of_kernel_le rU adjV adjP adjQ cmpV hvanPush B
  have hneg := (-asIso (rU.map (adjP.homEquiv (RV.obj B) (rVP.obj B)
    (cmpV.inv.app (RV.obj B) ≫ rVP.map (adjV.counit.app B) ≫ 𝟙 _)))).isIso_hom
  rw [Preadditive.neg_iso_hom, asIso_hom, ← rU.map_neg] at hneg
  have hu : IsIso (rU.map u) := by
    have h := isIso_map_fst_of_distinguished_triangle rU _ _ _ δ hT
    rwa [show biprod.lift u v ≫ biprod.fst = u from biprod.lift_fst u v] at h
  have hf : IsIso f := inferInstanceAs (IsIso (rU.map u ≫ adjU.counit.app A))
  have hgP : IsIso (rVP.map g) := by
    have : IsIso ((cmpU.hom.app F ≫ cmpV.inv.app F) ≫ rVP.map g) := by
      rw [Category.assoc, ← hcompat]
      infer_instance
    exact IsIso.of_isIso_comp_left (cmpU.hom.app F ≫ cmpV.inv.app F) (rVP.map g)
  suffices IsIso g from exists_iso_of_map_comp_eq rUP cmpU cmpV c f g hcompat
  refine isIso_of_isIso_map_of_bijective_comp_on_kernel rVP g fun Z hZ ↦ ?_
  have := hunit Z hZ
  exact bijective_comp_of_isZero_shriek adjU adjV adjP adjShV hT Z (hvanShriek Z hZ)
    ((rUP.map_isZero (hvanShriek Z hZ)).of_iso (cmpU.app (shV.obj Z)).symm)

end Glueing

end CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section OpenImmersion

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback
  CategoryTheory.Limits.comp_preservesFiniteLimits
  CategoryTheory.Limits.comp_preservesFiniteColimits

variable {U X : AlgebraicSpaces B S hS} (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
  [HasSheafify (smallEtaleRingedSite B S hS U.1 U.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS U.1 U.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (smallEtaleRingedSite B S hS X.1 X.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS X.1 X.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]

omit [HasSheafify (smallEtaleRingedSite B S hS U.1 U.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS U.1 U.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (smallEtaleRingedSite B S hS X.1 X.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS X.1 X.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Let `j : U ⟶ X` be an open immersion of algebraic spaces.  The unit `M ⟶ (j_!M)|_U` is an
isomorphism. -/
theorem isIso_etaleModuleLowerShriekAdjunction_unit :
    IsIso (etaleModuleLowerShriekAdjunction B S hS j
      (isEtale_of_isOpenImmersion B S hS hj)).unit := by
  have hff := fullyFaithfulModulePushforwardOfIsOpenImmersion B S hS j hj
  have := hff.full
  have := hff.faithful
  exact (Adjunction.Triple.isIso_unit_iff_isIso_counit
    { adj₁ := etaleModuleLowerShriekAdjunction B S hS j (isEtale_of_isOpenImmersion B S hS hj)
      adj₂ := etaleModulePullbackAdjunction B S hS j
        (isEtale_of_isOpenImmersion B S hS hj) }).2 inferInstance

/-- Let `j : U ⟶ X` be an open immersion of algebraic spaces.  The unit `E ⟶ (j_!E)|_U` on derived
categories is an isomorphism. -/
theorem isIso_derivedEtaleModuleLowerShriekAdjunction_unit :
    IsIso ((etaleModuleLowerShriekAdjunction B S hS j
      (isEtale_of_isOpenImmersion B S hS hj)).mapDerivedCategory).unit := by
  have h := isIso_etaleModuleLowerShriekAdjunction_unit B S hS j hj
  exact CategoryTheory.Adjunction.isIso_unit_of_iso _
    ((Functor.mapDerivedCategoryComp (etaleModuleLowerShriek B S hS j
        (isEtale_of_isOpenImmersion B S hS hj))
      (etaleModulePullback.{u, u} B S hS j (isEtale_of_isOpenImmersion B S hS hj))).symm ≪≫
      asIso (NatTrans.mapDerivedCategory (asIso (etaleModuleLowerShriekAdjunction B S hS j
        (isEtale_of_isOpenImmersion B S hS hj)).unit).inv) ≪≫
      Functor.mapDerivedCategoryIdIso _)

/-- Let `j : U ⟶ X` be an open immersion of algebraic spaces and `R` right adjoint to the
restriction on derived categories.  The counit `(R E)|_U ⟶ E` is an isomorphism. -/
theorem isIso_counit_mapDerivedCategory_of_isOpenImmersion
    {R : DerivedCategory (Modules.{u, u} B S hS U.1 U.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (adj : (etaleModulePullback.{u, u} B S hS j
      (isEtale_of_isOpenImmersion B S hS hj)).mapDerivedCategory ⊣ R) :
    IsIso adj.counit :=
  (Adjunction.Triple.isIso_unit_iff_isIso_counit
    { adj₁ := (etaleModuleLowerShriekAdjunction B S hS j
        (isEtale_of_isOpenImmersion B S hS hj)).mapDerivedCategory
      adj₂ := adj }).1 (isIso_derivedEtaleModuleLowerShriekAdjunction_unit B S hS j hj)

end OpenImmersion

section Square

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback
  smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

variable {W : AlgebraicSpaces B S hS} {Ve : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : Ve ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- If an object `F` of `D(𝒪_V)` restricts to zero on `U ×_X V`, then `j_!F` restricts to zero on
`U`. -/
private theorem isZero_restrictOpen_lowerShriek_of_isZero_edsRestrictSnd
    (F : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1
      (edsEtale B S hS hsq).2))
    (hF : IsZero ((edsRestrictSnd B S hS hsq).mapDerivedCategory.obj F)) :
    IsZero ((edsRestrictOpen B S hS hsq).mapDerivedCategory.obj
      ((etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj F)) := by
  have hbc := isIso_derivedRestrictExtensionByZeroMap B S hS
    (isPullback_edsInter B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq)
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq))
    (etaleModuleLowerShriekAdjunction B S hS (edsFst B S hS hsq) (isEtale_edsFst B S hS hsq))
  exact ((etaleModuleLowerShriek B S hS (edsFst B S hS hsq)
      (isEtale_edsFst B S hS hsq)).mapDerivedCategory.map_isZero hF).of_iso
    ((asIso (derivedRestrictExtensionByZeroMap B S hS (isPullback_edsInter B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)
      (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq))
      (etaleModuleLowerShriekAdjunction B S hS (edsFst B S hS hsq)
        (isEtale_edsFst B S hS hsq)))).app F).symm

/-- If an object `F` of `D(𝒪_V)` restricts to zero on `U ×_X V`, then `j_!F` is supported on `|X| \
|U|`. -/
theorem cohomologySupportedOn_lowerShriek_of_isZero_edsRestrictSnd
    (F : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1
      (edsEtale B S hS hsq).2))
    (hF : IsZero ((edsRestrictSnd B S hS hsq).mapDerivedCategory.obj F)) :
    CohomologySupportedOn B S hS W.1 W.2 (edsComplementPoints B S hS Uo)
      ((etaleModuleLowerShriek B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj F) := by
  exact cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback B S hS
    (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq) _
    (isZero_restrictOpen_lowerShriek_of_isZero_edsRestrictSnd B S hS hsq F hF)

/-- If an object `F` of `D(𝒪_V)` restricts to zero on `U ×_X V`, then the unit `F ⟶ (j_!F)|_V` is an
isomorphism. -/
theorem isIso_unit_mapDerivedCategory_lowerShriek_of_isZero_edsRestrictSnd
    (F : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1
      (edsEtale B S hS hsq).2))
    (hF : IsZero ((edsRestrictSnd B S hS hsq).mapDerivedCategory.obj F)) :
    IsIso ((etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.unit.app F) := by
  have hcounit := isIso_counit_derivedRestrict_of_cohomologySupportedOn B S hS hsq
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory _
    (cohomologySupportedOn_lowerShriek_of_isZero_edsRestrictSnd B S hS hsq F hF)
  have hmap := Adjunction.isIso_map_unit_app_of_isIso_counit_app
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory F
  exact isIso_of_isIso_mapDerivedCategory_map_leftAdjoint_etaleModulePullback B S hS
    (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)) _ hmap

/-- Let `(-)|_V ⊣ R_V` on derived categories.  If an object `Z` of `D(𝒪_V)` restricts to zero on
`U ×_X V`, then `R_V Z` restricts to zero on `U`. -/
private theorem isZero_restrictOpen_rightAdjoint_of_isZero_edsRestrictSnd
    {RV : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2) ⥤
      DerivedCategory (Modules.{u, u} B S hS W.1 W.2)} [RV.Additive]
    (adjV : (edsRestrictEtale B S hS hsq).mapDerivedCategory ⊣ RV)
    (Z : DerivedCategory (Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2))
    (hZ : IsZero ((edsRestrictSnd B S hS hsq).mapDerivedCategory.obj Z)) :
    IsZero ((edsRestrictOpen B S hS hsq).mapDerivedCategory.obj (RV.obj Z)) := by
  let adjU := etaleModuleLowerShriekAdjunction B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq)
  let adjP := etaleModuleLowerShriekAdjunction B S hS (edsSnd B S hS hsq)
    (isEtale_edsSnd B S hS hsq)
  have := isIso_derivedRestrictExtensionByZeroMap B S hS (isPullback_edsInter B S hS hsq).flip
    (isEtale_edsOpenHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq) adjU adjP
  exact isZero_restrict_rightAdjoint_of_isZero_restrict adjU.mapDerivedCategory adjV
    adjP.mapDerivedCategory (asIso (derivedRestrictExtensionByZeroMap B S hS
      (isPullback_edsInter B S hS hsq).flip (isEtale_edsOpenHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq) adjU adjP)) hZ

/-- Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square and `P = U ×_X V`.  For `A` in
`D(𝒪_U)`, `Bo` in `D(𝒪_V)` and an isomorphism `c : A|_P ⟶ Bo|_P` there are an object `F` of `D(𝒪_X)`
and isomorphisms `f : F|_U ⟶ A` and `g : F|_V ⟶ Bo` with `c = g|_P ∘ f^{-1}|_P`. -/
theorem exists_glued_object
    (A : DerivedCategory
      (Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2))
    (Bo : DerivedCategory
      (Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2))
    (c : (edsRestrictFst B S hS hsq).mapDerivedCategory.obj A ≅
      (edsRestrictSnd B S hS hsq).mapDerivedCategory.obj Bo) :
    ∃ (F : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
      (f : (edsRestrictOpen B S hS hsq).mapDerivedCategory.obj F ≅ A)
      (g : (edsRestrictEtale B S hS hsq).mapDerivedCategory.obj F ≅ Bo),
      c.hom = (edsRestrictFst B S hS hsq).mapDerivedCategory.map f.inv ≫
        (edsDerivedRestrictCompOpen B S hS hsq).hom.app F ≫
          (edsDerivedRestrictCompEtale B S hS hsq).inv.app F ≫
          (edsRestrictSnd B S hS hsq).mapDerivedCategory.map g.hom := by
  obtain ⟨RU, ⟨adjU⟩⟩ := nonempty_etaleModulePullback_mapDerivedCategory_adjunction B S hS
    (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)
  obtain ⟨RV, ⟨adjV⟩⟩ := nonempty_etaleModulePullback_mapDerivedCategory_adjunction B S hS
    (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)
  obtain ⟨RP, ⟨adjP⟩⟩ := nonempty_etaleModulePullback_mapDerivedCategory_adjunction B S hS
    (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq)
  obtain ⟨RQ, ⟨adjQ⟩⟩ := nonempty_etaleModulePullback_mapDerivedCategory_adjunction B S hS
    (edsSnd B S hS hsq) (isEtale_edsSnd B S hS hsq)
  have : RV.Additive := adjV.right_adjoint_additive
  let : RV.CommShift ℤ := adjV.rightAdjointCommShift ℤ
  have := adjV.commShift_of_leftAdjoint ℤ
  have : RV.IsTriangulated := adjV.isTriangulated_rightAdjoint
  let : RP.CommShift ℤ := adjP.rightAdjointCommShift ℤ
  have hcOpen : IsIso adjU.counit :=
    isIso_counit_mapDerivedCategory_of_isOpenImmersion B S hS (edsOpenHom B S hS hsq)
      hsq.isOpenSubspace.2 _
  have hcSnd : IsIso adjQ.counit :=
    isIso_counit_mapDerivedCategory_of_isOpenImmersion B S hS (edsSnd B S hS hsq)
      (isOpenImmersion_of_isPullback B S hS (isPullback_edsInter B S hS hsq)
        hsq.isOpenSubspace.2) _
  exact exists_glue_of_restrictionData adjU adjV adjP adjQ
    (etaleModuleLowerShriekAdjunction B S hS (edsEtaleHom B S hS hsq)
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory
    (edsRestrictFst B S hS hsq).mapDerivedCategory
    (edsDerivedRestrictCompOpen B S hS hsq) (edsDerivedRestrictCompEtale B S hS hsq)
    hcOpen hcSnd (isZero_restrictOpen_rightAdjoint_of_isZero_edsRestrictSnd B S hS hsq adjV)
    (isZero_restrictOpen_lowerShriek_of_isZero_edsRestrictSnd B S hS hsq)
    (isIso_unit_mapDerivedCategory_lowerShriek_of_isZero_edsRestrictSnd B S hS hsq) A Bo c

end Square

end AlgebraicGeometry.Space
