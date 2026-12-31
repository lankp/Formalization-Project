/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.BaseChangeIsomorphism
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.ChangeOfRingsTranspose
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import Preliminaries.MoreOnAlgebra.ComparisonMate
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.RestrictScalarsLaxTensor
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensor

/-!
# Change of rings for the tensor product with restricted scalars

Consider commutative squares of commutative rings with sides `q : A → B`, `h : C → D`, `a : A → C`,
`b : B → D` and with sides `q' : A' → B'`, `h`, `j : A' → C`, `i : B' → D`.  For a complex `K` of
`D`-modules and a complex `M` of `A'`-modules there is an isomorphism
`K ⊗_{A'} M ≅ K ⊗_{B'} (B' ⊗_{A'} M)` of complexes of `A`-modules, natural in `K`; here `M` is
tensored over `j` on the left and `B' ⊗_{A'} M` over `i` on the right.  It is AxiomMath's projection
formula `CochainComplex.KFlat.ScalarBaseChange.baseChangeTensorIso` (Stacks 06Y6) for `h`,
followed by the isomorphism `D ⊗_C (C ⊗_{A'} M) ≅ D ⊗_{B'} (B' ⊗_{A'} M)`.

## Main definitions

* `CochainComplex.ExtendScalars.restrictTensorChangeIso`: the isomorphism.

## Main results

* `CochainComplex.ExtendScalars.restrictTensor_hom_ext`: a morphism out of `Y ⊗_R M` is determined
  by its values on the elements `y ⊗ m`.
* `CochainComplex.ExtendScalars.restrictTensorChangeIso_hom_f_mk`: the isomorphism sends `x ⊗ m` to
  `x ⊗ (1 ⊗ m)`.
* `CochainComplex.ExtendScalars.restrictTensorChangeIso_hom_naturality`: naturality in `K`.

## References

* [Stacks, Tag 06Y6]
-/

@[expose] public section

open CategoryTheory MonoidalCategory ModuleCat

open scoped TensorProduct

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

open CochainComplex.KFlatBifunctor

section Ext

variable {A C R : Type u} [CommRing A] [CommRing C] [CommRing R] (a : A →+* C) (j : R →+* C)
  (Y : CochainComplex (ModuleCat.{u} C) ℤ) (M : CochainComplex (ModuleCat.{u} R) ℤ)

/-- In each degree, the total tensor product `Y ⊗_C (C ⊗_R M)` is spanned over `C` by the elements
`y ⊗ (1 ⊗ m)`. -/
lemma span_restrictTensorMk (n : ℤ) :
    Submodule.span C {t : (totalComplex (curriedTensor (ModuleCat.{u} C)) Y
      ((mapCochainComplex j).obj M)).X n | ∃ (p q : ℤ) (h : p + q = n) (y : Y.X p) (m : M.X q),
        restrictTensorMk a j Y M p q n h y m = t} = ⊤ := by
  let T := totalComplex (curriedTensor (ModuleCat.{u} C)) Y ((mapCochainComplex j).obj M)
  let S : Submodule C (T.X n) := Submodule.span C {t | ∃ (p q : ℤ) (h : p + q = n) (y : Y.X p)
    (m : M.X q), restrictTensorMk a j Y M p q n h y m = t}
  let π : T.X n ⟶ ModuleCat.of C (T.X n ⧸ S) := ModuleCat.ofHom S.mkQ
  have hπ : π = 0 := by
    refine HomologicalComplex.mapBifunctor.hom_ext (f := π) (g := 0) fun p q h ↦ ?_
    refine ModuleCat.hom_ext (TensorProduct.ext' fun y l ↦ ?_)
    induction l using ExtendScalars.induction_on with
    | add l l' hl hl' => rw [TensorProduct.tmul_add, map_add, map_add, hl, hl']
    | mk c m =>
      have hl : c • ExtendScalars.mk j 1 m = ExtendScalars.mk j c m := by
        rw [ExtendScalars.smul_mk, mul_one]
      have hm : restrictTensorMk a j Y M p q n h (c • y) m ∈ S :=
        Submodule.subset_span ⟨p, q, h, c • y, m, rfl⟩
      have hc := (TensorProduct.smul_tmul c y (ExtendScalars.mk j 1 m)).trans
        (congrArg (y ⊗ₜ[C] ·) hl)
      exact (congrArg (fun z ↦ π (HomologicalComplex.ιTensorObj Y _ p q n h z)) hc.symm).trans
        ((Submodule.Quotient.mk_eq_zero S).2 hm)
  refine (Submodule.eq_top_iff').2 fun t ↦ ?_
  exact (Submodule.Quotient.mk_eq_zero S).1 (congrArg (fun r : T.X n ⟶ _ ↦ r t) hπ)

/-- The map `m ↦ y ⊗ m` into the degree `n` part of `Y ⊗_R M`, as a homomorphism of groups. -/
def restrictTensorMkRight (p q n : ℤ) (h : p + q = n) (y : Y.X p) :
    M.X q →+ (restrictTensor a j Y M).X n where
  toFun := restrictTensorMk a j Y M p q n h y
  map_zero' := (congrArg (fun z ↦ HomologicalComplex.ιTensorObj Y ((mapCochainComplex j).obj M)
    p q n h (y ⊗ₜ[C] z)) (map_zero (ExtendScalars.mk j 1))).trans ((congrArg _
      (TensorProduct.tmul_zero _ _)).trans (map_zero _))
  map_add' m m' := (congrArg (fun z ↦ HomologicalComplex.ιTensorObj Y ((mapCochainComplex j).obj M)
    p q n h (y ⊗ₜ[C] z)) (map_add (ExtendScalars.mk j 1) m m')).trans ((congrArg _
      (TensorProduct.tmul_add _ _ _)).trans (map_add _ _ _))

variable {a j Y M} in
/-- Two homomorphisms of groups out of the degree `n` part of `Y ⊗_R M` are equal if they agree on
the elements `y ⊗ m`. -/
lemma restrictTensor_addHom_ext {n : ℤ} {G : Type*} [AddCommGroup G]
    {r s : (restrictTensor a j Y M).X n →+ G}
    (hrs : ∀ (p q : ℤ) (h : p + q = n) (y : Y.X p) (m : M.X q),
      r (restrictTensorMk a j Y M p q n h y m) = s (restrictTensorMk a j Y M p q n h y m)) :
    r = s := by
  let T := totalComplex (curriedTensor (ModuleCat.{u} C)) Y ((mapCochainComplex j).obj M)
  let r' : T.X n →+ G := r
  let s' : T.X n →+ G := s
  have key : ∀ (t : T.X n) (c : C), r' (c • t) = s' (c • t) := by
    intro t
    have ht := (span_restrictTensorMk a j Y M n).ge (Submodule.mem_top (x := t))
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨p, q, h, y, m, rfl⟩ := ht
      intro c
      have hc : c • (show T.X n from restrictTensorMk a j Y M p q n h y m) =
          restrictTensorMk a j Y M p q n h (c • y) m :=
        ((HomologicalComplex.ιTensorObj Y ((mapCochainComplex j).obj M) p q n h).hom.map_smul c
          (ExtendScalars.tmulOne j y m)).symm
      exact (congrArg r' hc).trans ((hrs p q h (c • y) m).trans (congrArg s' hc).symm)
    | zero => intro c; rw [smul_zero, map_zero, map_zero]
    | add x y _ _ hx hy => intro c; rw [smul_add, map_add, map_add, hx, hy]
    | smul d x _ hx => intro c; rw [smul_smul, hx]
  have h₁ : ∀ t : T.X n, r' t = s' t := fun t ↦ by simpa only [one_smul] using key t 1
  exact AddMonoidHom.ext h₁

variable {a j Y M} in
/-- Two morphisms of complexes of `A`-modules out of `Y ⊗_R M` are equal if they agree on the
elements `y ⊗ m`. -/
lemma restrictTensor_hom_ext {N : CochainComplex (ModuleCat.{u} A) ℤ}
    {r s : restrictTensor a j Y M ⟶ N}
    (hrs : ∀ (p q n : ℤ) (h : p + q = n) (y : Y.X p) (m : M.X q),
      r.f n (restrictTensorMk a j Y M p q n h y m) =
        s.f n (restrictTensorMk a j Y M p q n h y m)) : r = s :=
  HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.toAddMonoidHom_injective
    (restrictTensor_addHom_ext (r := (r.f n).hom.toAddMonoidHom)
      (s := (s.f n).hom.toAddMonoidHom) fun p q h ↦ hrs p q n h))

end Ext

section Projection

variable {C D : Type u} [CommRing C] [CommRing D] (h : C →+* D)

/-- For a complex `K` of `D`-modules and a complex `L` of `C`-modules, the isomorphism
`K ⊗_C L ≅ K ⊗_D (D ⊗_C L)` of complexes of `C`-modules: AxiomMath's projection formula (Stacks
06Y6). -/
def projectionIso (K : CochainComplex (ModuleCat.{u} D) ℤ)
    (L : CochainComplex (ModuleCat.{u} C) ℤ) :
    totalComplex (curriedTensor (ModuleCat.{u} C)) (((ModuleCat.restrictScalars.{u, u, u}
        h).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) L ≅
      ((ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (totalComplex (curriedTensor (ModuleCat.{u} D)) K ((mapCochainComplex h).obj L)) :=
  (KFlat.ScalarBaseChange.baseChangeTensorIso.{u, u, u} h L K).symm

/-- The isomorphism `K ⊗_C L ≅ K ⊗_D (D ⊗_C L)` corresponds, under the adjunction between extension
and restriction of scalars along `h : C → D`, to the isomorphism
`D ⊗_C (K ⊗_C L) ≅ (D ⊗_C K) ⊗_D (D ⊗_C L)` followed by the morphism induced by the counit
`D ⊗_C K ⟶ K`. -/
lemma projectionIso_hom_eq_homEquiv (K : CochainComplex (ModuleCat.{u} D) ℤ)
    (L : CochainComplex (ModuleCat.{u} C) ℤ) :
    (projectionIso h K L).hom = (extendRestrictScalarsComplexAdj h).homEquiv _ _
      ((extendScalarsMonoidalIso h (((ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) L).inv ≫
        ((extendRestrictScalarsComplexAdj h).counit.app K ⊗ₘ 𝟙 ((mapCochainComplex h).obj L))) :=
  baseChange_tensor_iso_inv_eq_homEquiv h L K

/-- The isomorphism `K ⊗_C L ≅ K ⊗_D (D ⊗_C L)` sends `x ⊗ y` to `x ⊗ (1 ⊗ y)`. -/
lemma projectionIso_hom_f_mk (K : CochainComplex (ModuleCat.{u} D) ℤ)
    (L : CochainComplex (ModuleCat.{u} C) ℤ) (p q n : ℤ) (hn : p + q = n)
    (x : (((ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).X p)
    (y : L.X q) :
    (projectionIso h K L).hom.f n
        (HomologicalComplex.ιTensorObj (((ModuleCat.restrictScalars.{u, u, u}
          h).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) L p q n hn (x ⊗ₜ[C] y)) =
      HomologicalComplex.ιTensorObj K ((mapCochainComplex h).obj L) p q n hn
        ((show K.X p from x) ⊗ₜ[D] ExtendScalars.mk h 1 y) := by
  let K' := ((ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K
  let ε := (extendRestrictScalarsComplexAdj h).counit.app K
  let L' := (mapCochainComplex h).obj L
  have h₁ := HomologicalComplex.congr_hom ((projectionIso_hom_eq_homEquiv h K L).trans
    (Adjunction.homEquiv_unit (extendRestrictScalarsComplexAdj h) _ _ _)) n
  have h₂ := extendScalarsMonoidalIso_inv_f_mk h K' L p q n hn x y
  have h₃ : HomologicalComplex.ιTensorObj ((mapCochainComplex h).obj K') L' p q n hn ≫
      (ε ⊗ₘ 𝟙 L').f n = (ε.f p ▷ L'.X q) ≫ HomologicalComplex.ιTensorObj K L' p q n hn := by
    refine (HomologicalComplex.ι_mapBifunctorMap ε (𝟙 L') (curriedTensor _) (ComplexShape.up ℤ)
      p q n hn).trans ?_
    rw [HomologicalComplex.id_f, CategoryTheory.Functor.map_id]
    exact congrArg (_ ≫ ·) (Category.id_comp _)
  have h₄ : ε.f p (ExtendScalars.mk h 1 x) = x :=
    (ExtendScalars.counit_app_mk h (K.X p) 1 x).trans (one_smul _ _)
  have h₅ := congrArg (fun r ↦ r (ExtendScalars.mk h 1 x ⊗ₜ[D] ExtendScalars.mk h 1 y)) h₃
  have h₆ := congrArg (fun z ↦ HomologicalComplex.ιTensorObj K L' p q n hn
    (z ⊗ₜ[D] ExtendScalars.mk h 1 y)) h₄
  exact (congrArg (fun r ↦ r (HomologicalComplex.ιTensorObj K' L p q n hn (x ⊗ₜ[C] y))) h₁).trans
    ((congrArg ((ε ⊗ₘ 𝟙 L').f n) h₂).trans (h₅.trans h₆))

end Projection

section Change

variable {A A' B B' C D : Type u} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
  [CommRing C] [CommRing D] {q : A →+* B} {q' : A' →+* B'} {h : C →+* D} {a : A →+* C}
  {j : A' →+* C} {b : B →+* D} {i : B' →+* D} (ha : h.comp a = b.comp q)
  (hj : h.comp j = i.comp q')

/-- For a commutative square of rings `h ∘ j = i ∘ q'`, the isomorphism
`D ⊗_C (C ⊗_{A'} M) ≅ D ⊗_{B'} (B' ⊗_{A'} M)`, natural in the `A'`-module `M`. -/
def extendSquareIso :
    ModuleCat.extendScalars.{u, u, u} j ⋙ ModuleCat.extendScalars.{u, u, u} h ≅
      ModuleCat.extendScalars.{u, u, u} q' ⋙ ModuleCat.extendScalars.{u, u, u} i :=
  extendScalarsComp' hj ≪≫ (extendScalarsComp' rfl).symm

/-- For a commutative square of rings `h ∘ j = i ∘ q'`, the isomorphism
`D ⊗_C (C ⊗_{A'} M) ≅ D ⊗_{B'} (B' ⊗_{A'} M)` sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`. -/
lemma extendSquareIso_hom_app_mk_one (M : ModuleCat.{u} A') (m : M) :
    (extendSquareIso hj).hom.app M (ExtendScalars.mk h 1 (ExtendScalars.mk j 1 m)) =
      ExtendScalars.mk i 1 (ExtendScalars.mk q' 1 m) := by
  have h₁ := extendScalarsComp'_hom_app_mk_one hj M m
  have h₂ := extendScalarsComp'_hom_app_mk_one (f₁₂ := q') (f₂₃ := i) rfl M m
  have h₃ := congrArg (fun r ↦ r (ExtendScalars.mk i 1 (ExtendScalars.mk q' 1 m)))
    ((extendScalarsComp' (f₁₂ := q') (f₂₃ := i) rfl).hom_inv_id_app M)
  exact (congrArg ((extendScalarsComp' (f₁₂ := q') (f₂₃ := i) rfl).inv.app M)
    (h₁.trans h₂.symm)).trans h₃

variable (K : CochainComplex (ModuleCat.{u} D) ℤ) (M : CochainComplex (ModuleCat.{u} A') ℤ)

/-- The isomorphism `K ⊗_{A'} M ≅ K ⊗_{B'} (B' ⊗_{A'} M)` of complexes of `A`-modules, for a
complex `K` of `D`-modules and a complex `M` of `A'`-modules. -/
def restrictTensorChangeIso :
    restrictTensor a j (((ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) M ≅
      ((ModuleCat.restrictScalars.{u, u, u} q).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (restrictTensor b i K ((mapCochainComplex q').obj M)) :=
  ((ModuleCat.restrictScalars.{u, u, u} a).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (projectionIso h K ((mapCochainComplex j).obj M) ≪≫
        ((ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
          (((totalBifunctor (curriedTensor (ModuleCat.{u} D))).obj K).mapIso
            ((NatIso.mapHomologicalComplex (extendSquareIso hj) (ComplexShape.up ℤ)).app M))) ≪≫
    (NatIso.mapHomologicalComplex
        (RingTheory.TorIndependence.restrictSquareIso.{u, u, u, u, u} a q h b ha)
        (ComplexShape.up ℤ)).app
      (totalComplex (curriedTensor (ModuleCat.{u} D)) K
        ((mapCochainComplex i).obj ((mapCochainComplex q').obj M)))

/-- The isomorphism `K ⊗_{A'} M ≅ K ⊗_{B'} (B' ⊗_{A'} M)` sends `x ⊗ m` to `x ⊗ (1 ⊗ m)`. -/
lemma restrictTensorChangeIso_hom_f_mk (p r n : ℤ) (hn : p + r = n)
    (x : (((ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K).X p) (m : M.X r) :
    (restrictTensorChangeIso ha hj K M).hom.f n (restrictTensorMk a j _ M p r n hn x m) =
      restrictTensorMk b i K ((mapCochainComplex q').obj M) p r n hn (show K.X p from x)
        (ExtendScalars.mk q' 1 m) := by
  let L := (mapCochainComplex j).obj M
  let L' := (mapCochainComplex i).obj ((mapCochainComplex q').obj M)
  let s := ((NatIso.mapHomologicalComplex (extendSquareIso hj) (ComplexShape.up ℤ)).app M).hom
  have h₁ := projectionIso_hom_f_mk h K L p r n hn x (ExtendScalars.mk j 1 m)
  have h₂ : HomologicalComplex.ιTensorObj K ((mapCochainComplex h).obj L) p r n hn ≫
      (((totalBifunctor (curriedTensor (ModuleCat.{u} D))).obj K).map s).f n =
        (K.X p ◁ s.f r) ≫ HomologicalComplex.ιTensorObj K L' p r n hn :=
    ιTensorObj_comp_map_right_f K s p r n hn
  have h₃ := congrArg (fun t ↦ t ((show K.X p from x) ⊗ₜ[D]
    ExtendScalars.mk h 1 (ExtendScalars.mk j 1 m))) h₂
  have h₄ := congrArg (fun l ↦ HomologicalComplex.ιTensorObj K L' p r n hn
    ((show K.X p from x) ⊗ₜ[D] l)) (extendSquareIso_hom_app_mk_one hj (M.X r) m)
  exact (congrArg (((totalBifunctor (curriedTensor (ModuleCat.{u} D))).obj K).map s |>.f n)
    h₁).trans (h₃.trans h₄)

/-- The isomorphism `K ⊗_{A'} M ≅ K ⊗_{B'} (B' ⊗_{A'} M)` is natural in `K`. -/
lemma restrictTensorChangeIso_hom_naturality {K K' : CochainComplex (ModuleCat.{u} D) ℤ}
    (x : K ⟶ K') (M : CochainComplex (ModuleCat.{u} A') ℤ) :
    restrictTensorMap a j (((ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex
        (ComplexShape.up ℤ)).map x) M ≫ (restrictTensorChangeIso ha hj K' M).hom =
      (restrictTensorChangeIso ha hj K M).hom ≫
        ((ModuleCat.restrictScalars.{u, u, u} q).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (restrictTensorMap b i x ((mapCochainComplex q').obj M)) := by
  refine restrictTensor_hom_ext fun p r n hn y m ↦ ?_
  have h₁ := restrictTensorMap_f_mk a j (((ModuleCat.restrictScalars.{u, u, u}
    h).mapHomologicalComplex (ComplexShape.up ℤ)).map x) M p r n hn y m
  have h₂ := restrictTensorChangeIso_hom_f_mk ha hj K' M p r n hn (x.f p y) m
  have h₃ := restrictTensorChangeIso_hom_f_mk ha hj K M p r n hn y m
  have h₄ := restrictTensorMap_f_mk b i x ((mapCochainComplex q').obj M) p r n hn y
    (ExtendScalars.mk q' 1 m)
  exact ((congrArg ((restrictTensorChangeIso ha hj K' M).hom.f n) h₁).trans h₂).trans
    (((congrArg ((restrictTensorMap b i x ((mapCochainComplex q').obj M)).f n) h₃).trans h₄).symm)

/-- The isomorphism `K ⊗_{A'} M ≅ K ⊗_{B'} (B' ⊗_{A'} M)`, as an isomorphism of functors of the
complex `K` of `D`-modules. -/
def restrictTensorChangeNatIso :
    (ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        restrictTensorFunctor a j M ≅
      restrictTensorFunctor b i ((mapCochainComplex q').obj M) ⋙
        (ModuleCat.restrictScalars.{u, u, u} q).mapHomologicalComplex (ComplexShape.up ℤ) :=
  NatIso.ofComponents (fun K ↦ restrictTensorChangeIso ha hj K M)
    fun x ↦ restrictTensorChangeIso_hom_naturality ha hj x M

/-- The isomorphism `K ⊗_{A'} M ≅ K ⊗_{B'} (B' ⊗_{A'} M)` commutes with the shifts of `K`. -/
instance instCommShiftRestrictTensorChangeNatIsoHom :
    NatTrans.CommShift (restrictTensorChangeNatIso ha hj M).hom ℤ where
  shift_comm s := by
    refine NatTrans.ext (funext fun K ↦ ?_)
    let H := (ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex (ComplexShape.up ℤ)
    let G := (ModuleCat.restrictScalars.{u, u, u} q).mapHomologicalComplex (ComplexShape.up ℤ)
    let M' := (mapCochainComplex q').obj M
    let e : H.obj (K⟦s⟧) ⟶ (H.obj K)⟦s⟧ := (H.commShiftIso s).hom.app K
    have h₁ : ((H ⋙ restrictTensorFunctor a j M).commShiftIso s).hom.app K =
        restrictTensorMap a j e M ≫ (restrictTensorShiftIso a j (H.obj K) M s).hom :=
      Functor.commShiftIso_comp_hom_app _ _ _ _
    have h₂ : ((restrictTensorFunctor b i M' ⋙ G).commShiftIso s).hom.app K =
        G.map (restrictTensorShiftIso b i K M' s).hom ≫ (G.commShiftIso s).hom.app _ :=
      Functor.commShiftIso_comp_hom_app _ _ _ _
    have key : (restrictTensorMap a j e M ≫ (restrictTensorShiftIso a j (H.obj K) M s).hom) ≫
        (restrictTensorChangeIso ha hj K M).hom⟦s⟧' =
          (restrictTensorChangeIso ha hj (K⟦s⟧) M).hom ≫
            G.map (restrictTensorShiftIso b i K M' s).hom ≫ (G.commShiftIso s).hom.app _ := by
      refine restrictTensor_hom_ext fun p r n hn x m ↦ ?_
      have hn' : p + s + r = n + s := by lia
      have e₁ := restrictTensorMap_f_mk a j e M p r n hn x m
      have e₂ := restrictTensorShiftIso_hom_f_mk a j (H.obj K) M s p r n hn (e.f p x) m
      have e₃ := restrictTensorChangeIso_hom_f_mk ha hj K M (p + s) r (n + s) hn' x m
      have e₄ := restrictTensorChangeIso_hom_f_mk ha hj (K⟦s⟧) M p r n hn x m
      have e₅ := restrictTensorShiftIso_hom_f_mk b i K M' s p r n hn x (ExtendScalars.mk q' 1 m)
      have l₁ := (congrArg ((restrictTensorShiftIso a j (H.obj K) M s).hom.f n) e₁).trans e₂
      have l₂ := (congrArg ((restrictTensorChangeIso ha hj K M).hom.f (n + s)) l₁).trans e₃
      have r₁ := (congrArg ((restrictTensorShiftIso b i K M' s).hom.f n) e₄).trans e₅
      exact l₂.trans r₁.symm
    exact (congrArg (· ≫ _) h₁).trans (key.trans (congrArg (_ ≫ ·) h₂.symm))

end Change

end CochainComplex.ExtendScalars
