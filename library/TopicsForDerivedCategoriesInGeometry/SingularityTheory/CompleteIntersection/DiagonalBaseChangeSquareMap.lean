/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.CategoryOfModules.ExtendScalarsMap
public import Preliminaries.HomologicalAlgebra.RestrictScalarsHomologyClass
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeConormal
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeMap

/-!
# The morphism $\mathcal T_{S/A} \to \mathcal T_{R/A'}$ of a morphism of extensions over `S → R`

Let `A → S` and `A' → R` be surjections of commutative `k`-algebras with kernels `I'` and `I`,
given as extensions `P` of `S` and `P'` of `R`, and let `g : P.Hom P'` be a morphism of
extensions over a homomorphism `q : S → R`.  The maps
$S \otimes_k A^{\otimes_k n} \otimes_k S \to R \otimes_k (A')^{\otimes_k n} \otimes_k R$, which
are `q` on the two outer factors and `g` on the inner ones, commute with the bar differentials.
They define a morphism $\mathcal T_{S/A} \to \mathcal T_{R/A'}$ in `D(S ⊗[k] S)`, where the
target is regarded as an object of `D(S ⊗[k] S)` by restriction of scalars.  It induces `q` on
$H^0$ and the natural map $I' / (I')^2 \to I / I^2$ on $H^{-1}$ ([Lan26l, proof of Lemma 4.4]).

## Main definitions

* `DCAG.CompleteIntersection.diagonalBaseChangeSquareMap`: the morphism
  $\mathcal T_{S/A} \to \mathcal T_{R/A'}$.
* `DCAG.CompleteIntersection.conormalSquareMap`: the map $I' / (I')^2 \to I / I^2$ of
  diagonal bimodules.

## Main results

* `DCAG.CompleteIntersection.homologyFunctor_map_diagonalBaseChangeSquareMap_zero`,
  `DCAG.CompleteIntersection.homologyFunctor_map_diagonalBaseChangeSquareMap_negOne`:
  the effect on $H^0$ and $H^{-1}$.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 4.4.
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat DCAG.DerivedIndexing

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k S R : Type u} [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]
  [Algebra S R] [IsScalarTower k S R]
  {P : Algebra.Extension.{u} k S} {P' : Algebra.Extension.{u} k R} (g : P.Hom P')

/-- The square of rings `A ⊗[k] A → S ⊗[k] S → R ⊗[k] R`, `A ⊗[k] A → A' ⊗[k] A' → R ⊗[k] R`
commutes. -/
lemma map_comp_extensionTensorMap :
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k S R)
        (IsScalarTower.toAlgHom k S R)).toRingHom.comp (extensionTensorMap P) =
      (extensionTensorMap P').comp
        (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom).toRingHom := by
  refine RingHom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b => simp [Algebra.Extension.Hom.toAlgHom_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable [Module.Projective k P.Ring] [Module.Projective k P'.Ring]

/-- The morphism of tensored bar complexes that is `q : S → R` on the two outer factors and
`A → A'` on the inner ones, linear over `S ⊗[k] S`. -/
def diagonalBaseChangeBarComplexSquareMap :
    ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex _).obj
        (diagonalBarResolution k P.Ring).complex ⟶
      ((tensorRestrict k S R).mapHomologicalComplex _).obj
        (((extendScalars.{u, u, u} (extensionTensorMap P')).mapHomologicalComplex _).obj
          (diagonalBarResolution k P'.Ring).complex) :=
  extendScalarsSquareMapComplex (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom).toRingHom
    (extensionTensorMap P) (extensionTensorMap P') _ (map_comp_extensionTensorMap g)
    (diagonalBarResolutionMap g.toAlgHom)

/-- The components of the morphism of tensored bar complexes are induced by those of the morphism of
bar resolutions. -/
lemma diagonalBaseChangeBarComplexSquareMap_f (n : ℕ) :
    (diagonalBaseChangeBarComplexSquareMap g).f n =
      extendScalarsSquareMap (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom).toRingHom
        (extensionTensorMap P) (extensionTensorMap P') _ (map_comp_extensionTensorMap g)
        ((diagonalBarResolutionMap g.toAlgHom).f n) :=
  extendScalarsSquareMapComplex_f ..

/-- In degree one, the morphism of tensored bar complexes sends the cycle
$1 \otimes a \otimes 1$ to $1 \otimes g(a) \otimes 1$. -/
lemma diagonalBaseChangeBarComplexSquareMap_f_one_conormalCycle (a : P.Ring) :
    (diagonalBaseChangeBarComplexSquareMap g).f 1 (conormalCycle P a) =
      conormalCycle P' (g.toAlgHom a) := by
  rw [conormalCycle_eq, conormalCycle_eq]
  exact (ConcreteCategory.congr_hom (diagonalBaseChangeBarComplexSquareMap_f g 1) _).trans <|
    (extendScalarsSquareMap_mk _ _ _ _ (map_comp_extensionTensorMap g) _ 1 _).trans
      (congrArg₂ (fun t y ↦ ExtendScalars.mk (extensionTensorMap P') t y) (map_one _)
        ((ConcreteCategory.congr_hom (diagonalBarResolutionMap_f g.toAlgHom 1) _).trans
          ((diagonalBarObjMap_barOne g.toAlgHom 1 (a ⊗ₜ[k] 1)).trans
            (congrArg₂ (barOne k P'.Ring) (map_one _) (by simp)))))

/-- The morphism $\mathcal T_{S/A} \to \mathcal T_{R/A'}$ of `D(S ⊗[k] S)` induced by a morphism
of extensions over `q : S → R`, where $\mathcal T_{R/A'}$ is regarded as an object of
`D(S ⊗[k] S)` by restriction of scalars. -/
def diagonalBaseChangeSquareMap :
    diagonalBaseChange P ⟶ (tensorRestrict k S R).mapDerivedCategory.obj (diagonalBaseChange P') :=
  (diagonalBaseChangeIsoExtend P).hom ≫
    (tensorRestrict k S R).extendToMapDerivedCategory (diagonalBaseChangeBarComplexSquareMap g) ≫
      (tensorRestrict k S R).mapDerivedCategory.map (diagonalBaseChangeIsoExtend P').inv

/-- The diagram chase in the proof of `homologyFunctor_map_diagonalBaseChangeSquareMap`. -/
private lemma homology_squareMap_diagram {𝒟 : Type*} [Category* 𝒟] {A B C D E G T T' : 𝒟}
    (p : A ⟶ B) (e : B ⟶ C) (v : C ⟶ D) (v' : D ⟶ C) (t : D ⟶ E) (y : E ⟶ G) (z : G ⟶ T)
    (t' : C ⟶ G) (o : B ⟶ T') (r : T' ⟶ T) (e₁ : v' ≫ t' = t ≫ y) (e₂ : v ≫ v' = 𝟙 _)
    (e₃ : e ≫ t' ≫ z = o ≫ r) : (p ≫ e ≫ v) ≫ t ≫ y ≫ z = (p ≫ o) ≫ r := by
  simp only [Category.assoc, ← reassoc_of% e₁, reassoc_of% e₂, e₃]

/-- On cohomology in degree `-n`, the morphism $\mathcal T_{S/A} \to \mathcal T_{R/A'}$ is the
map induced on the homology in degree `n` of the tensored bar complexes. -/
lemma homologyFunctor_map_diagonalBaseChangeSquareMap (n : ℕ) :
    (DerivedCategory.homologyFunctor _ (-(n : ℤ))).map (diagonalBaseChangeSquareMap g) ≫
        ((tensorRestrict k S R).mapDerivedCategoryHomologyIso (-(n : ℤ))).hom.app _ ≫
          (tensorRestrict k S R).map (diagonalBaseChangeHomologyIsoBarComplex P' n).hom =
      (diagonalBaseChangeHomologyIsoBarComplex P n).hom ≫
        HomologicalComplex.homologyMap (diagonalBaseChangeBarComplexSquareMap g) n ≫
          (mapExactHomologyIso (tensorRestrict k S R) _ n).hom := by
  let F := tensorRestrict k S R
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (S ⊗[k] S)) (-(n : ℤ))
  let i' := diagonalBaseChangeIsoExtend P'
  have h := F.homologyFunctor_map_extendToMapDerivedCategory
    (diagonalBaseChangeBarComplexSquareMap g) n
  have nat := (F.mapDerivedCategoryHomologyIso (-(n : ℤ))).hom.naturality i'.hom
  have c : H.map (F.mapDerivedCategory.map i'.inv) ≫ H.map (F.mapDerivedCategory.map i'.hom) =
      𝟙 _ := by
    rw [← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id]
    exact (congrArg H.map (F.mapDerivedCategory.map_id _)).trans (H.map_id _)
  rw [← map_diagonalBaseChangeIsoExtend_hom_comp_homologyExtendIso_hom P' n,
    ← map_diagonalBaseChangeIsoExtend_hom_comp_homologyExtendIso_hom P n,
    diagonalBaseChangeSquareMap, Functor.map_comp, Functor.map_comp]
  exact (congrArg (fun w ↦ _ ≫ _ ≫ w) (F.map_comp _ _)).trans
    (homology_squareMap_diagram _ _ _ _ _ _ _ _ _ _ nat c h)

/-! ### Degree zero -/

omit [Module.Projective k P.Ring] [Module.Projective k P'.Ring] in
/-- The multiplication maps `(S ⊗[k] S) ⊗[A ⊗[k] A] A ⟶ S` and
`(R ⊗[k] R) ⊗[A' ⊗[k] A'] A' ⟶ R` are compatible with `A → A'` and `S → R`. -/
lemma extendScalarsSquareMap_comp_map_extendScalarsDiagonalModuleHom :
    extendScalarsSquareMap (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom).toRingHom
        (extensionTensorMap P) (extensionTensorMap P') _ (map_comp_extensionTensorMap g)
        (diagonalModuleMap g.toAlgHom) ≫
      (tensorRestrict k S R).map (extendScalarsDiagonalModuleHom P') =
        extendScalarsDiagonalModuleHom P ≫ diagonalModuleMap (IsScalarTower.toAlgHom k S R) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  induction z using ExtendScalars.induction_on with
  | mk t a =>
    refine (congrArg (extendScalarsDiagonalModuleHom P').hom
      (extendScalarsSquareMap_mk _ _ _ _ (map_comp_extensionTensorMap g) _ t a)).trans
        ((extendScalarsDiagonalModuleHom_mk P' _ _).trans (Eq.trans ?_
          (congrArg (diagonalModuleMap (IsScalarTower.toAlgHom k S R)).hom
            (extendScalarsDiagonalModuleHom_mk P t a)).symm))
    refine Eq.trans ?_ (map_smul (diagonalModuleMap (IsScalarTower.toAlgHom k S R)).hom t
      ((diagonalModuleEquiv k S).symm (algebraMap P.Ring S (diagonalModuleEquiv k P.Ring a)))).symm
    exact congrArg (fun r : R ↦ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k S R)
      (IsScalarTower.toAlgHom k S R) t) • (diagonalModuleEquiv k R).symm r)
        (g.algebraMap_toRingHom _)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The diagram chase in the proof of `homologyMap_diagonalBaseChangeBarComplexSquareMap_zero`. -/
private lemma barComplexSquareMap_zero_diagram {𝒟 : Type*} [Category* 𝒟]
    {Z Z₂ H H₂ FZ FH O I FX S₀ FO T : 𝒟} (π : Z ⟶ H) (φH : H ⟶ H₂) (φZ : Z ⟶ Z₂) (π₂ : Z₂ ⟶ H₂)
    (M : H₂ ⟶ FH) (Mz : Z₂ ⟶ FZ) (π' : FZ ⟶ FH) (z' : FH ⟶ FO) (i' : FZ ⟶ FX) (ε' : FX ⟶ FO)
    (i₂ : Z₂ ⟶ FX) (i : Z ⟶ I) (φ₀ : I ⟶ FX) (ε : I ⟶ O) (s : O ⟶ FO) (e' : FO ⟶ T) (e : O ⟶ S₀)
    (m : S₀ ⟶ T) (z : H ⟶ O) (e₁ : π ≫ φH = φZ ≫ π₂) (e₂ : π₂ ≫ M = Mz ≫ π')
    (e₃ : π' ≫ z' = i' ≫ ε') (e₄ : Mz ≫ i' = i₂) (e₅ : φZ ≫ i₂ = i ≫ φ₀) (e₆ : φ₀ ≫ ε' = ε ≫ s)
    (e₇ : s ≫ e' = e ≫ m) (e₈ : π ≫ z = i ≫ ε) : π ≫ φH ≫ M ≫ z' ≫ e' = π ≫ (z ≫ e) ≫ m := by
  rw [reassoc_of% e₁, reassoc_of% e₂, reassoc_of% e₃, reassoc_of% e₄, reassoc_of% e₅,
    reassoc_of% e₆, e₇, Category.assoc, reassoc_of% e₈]

/-- The augmentations of the tensored bar complexes to `S` and `R` are compatible with `A → A'`
and `S → R`. -/
lemma homologyMap_diagonalBaseChangeBarComplexSquareMap_zero :
    HomologicalComplex.homologyMap (diagonalBaseChangeBarComplexSquareMap g) 0 ≫
        (mapExactHomologyIso (tensorRestrict k S R) _ 0).hom ≫
          (tensorRestrict k S R).map ((diagonalBarResolution k P'.Ring).homologyZeroToObj
            (extendScalars.{u, u, u} (extensionTensorMap P')) ≫
              extendScalarsDiagonalModuleHom P') =
      ((diagonalBarResolution k P.Ring).homologyZeroToObj
          (extendScalars.{u, u, u} (extensionTensorMap P)) ≫
        extendScalarsDiagonalModuleHom P) ≫
          diagonalModuleMap (IsScalarTower.toAlgHom k S R) := by
  let F := tensorRestrict k S R
  have nat := extendScalarsSquareMap_naturality
    (Algebra.TensorProduct.map g.toAlgHom g.toAlgHom).toRingHom (extensionTensorMap P)
    (extensionTensorMap P') _ (map_comp_extensionTensorMap g)
    ((diagonalBarResolutionMap g.toAlgHom).f 0) (diagonalModuleMap g.toAlgHom)
    ((diagonalBarResolution k P.Ring).π.f 0) ((diagonalBarResolution k P'.Ring).π.f 0)
    (by
      rw [diagonalBarResolution_π, diagonalBarResolution_π, barResolutionAugmentation_f_zero,
        barResolutionAugmentation_f_zero, diagonalBarResolutionMap_f, ← diagonalBarObjMap_zero]
      exact diagonalBarObjMap_comp_map_barD g.toAlgHom 0)
  rw [← diagonalBaseChangeBarComplexSquareMap_f] at nat
  have base := extendScalarsSquareMap_comp_map_extendScalarsDiagonalModuleHom g
  have h₁ := (diagonalBarResolution k P'.Ring).homologyπ_comp_homologyZeroToObj
    (extendScalars.{u, u, u} (extensionTensorMap P'))
  have h₂ := (diagonalBarResolution k P.Ring).homologyπ_comp_homologyZeroToObj
    (extendScalars.{u, u, u} (extensionTensorMap P))
  have p₁ := HomologicalComplex.homologyπ_naturality (diagonalBaseChangeBarComplexSquareMap g) 0
  have p₂ := homologyπ_mapExactHomologyIso_hom F
    (((extendScalars.{u, u, u} (extensionTensorMap P')).mapHomologicalComplex _).obj
      (diagonalBarResolution k P'.Ring).complex) 0
  have p₃ := mapExactCyclesIso_hom_iCycles F
    (((extendScalars.{u, u, u} (extensionTensorMap P')).mapHomologicalComplex _).obj
      (diagonalBarResolution k P'.Ring).complex) 0
  have p₄ := HomologicalComplex.cyclesMap_i (diagonalBaseChangeBarComplexSquareMap g) 0
  have h₁' := (F.map_comp _ _).symm.trans ((congrArg F.map h₁).trans (F.map_comp _ _))
  refine (cancel_epi (HomologicalComplex.homologyπ _ 0)).1 ?_
  exact (congrArg (fun w ↦ _ ≫ _ ≫ _ ≫ w) (F.map_comp _ _)).trans
    (barComplexSquareMap_zero_diagram _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p₁ p₂ h₁' p₃ p₄ nat
      base h₂)

/-- The diagram chase in the proof of `homologyFunctor_map_diagonalBaseChangeSquareMap_zero`. -/
private lemma homology_squareMap_zero_diagram {𝒟 : Type*} [Category* 𝒟] {A B C D E G T W : 𝒟}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (z : D ⟶ T) (o : A ⟶ E) (y : E ⟶ G) (x : G ⟶ D) (r : E ⟶ W)
    (m : W ⟶ T) (e₁ : a ≫ b ≫ c = o ≫ y ≫ x) (e₂ : y ≫ x ≫ z = r ≫ m) :
    a ≫ b ≫ c ≫ z = (o ≫ r) ≫ m := by
  rw [reassoc_of% e₁, e₂, Category.assoc]

/-- **Lemma 4.4** (`lem:theta_functorial`), a step of the proof: the morphism
$\mathcal T_{S/A} \to \mathcal T_{R/A'}$ induces `q : S → R` on $H^0$. -/
lemma homologyFunctor_map_diagonalBaseChangeSquareMap_zero :
    (DerivedCategory.homologyFunctor _ 0).map (diagonalBaseChangeSquareMap g) ≫
        ((tensorRestrict k S R).mapDerivedCategoryHomologyIso 0).hom.app _ ≫
          (tensorRestrict k S R).map (diagonalBaseChangeHomologyZeroIso P').hom =
      (diagonalBaseChangeHomologyZeroIso P).hom ≫
        diagonalModuleMap (IsScalarTower.toAlgHom k S R) := by
  let F := tensorRestrict k S R
  have h := homologyFunctor_map_diagonalBaseChangeSquareMap g 0
  have h' := homologyMap_diagonalBaseChangeBarComplexSquareMap_zero g
  rw [diagonalBaseChangeHomologyZeroIso_hom, diagonalBaseChangeHomologyZeroIso_hom]
  exact (congrArg (fun w ↦ _ ≫ _ ≫ w) (F.map_comp _ _)).trans
    (homology_squareMap_zero_diagram _ _ _ _ _ _ _ _ _ h h')

/-! ### Degree minus one -/

section Conormal

omit [Module.Projective k P.Ring] [Module.Projective k P'.Ring]

/-- For a morphism of presentations over `S → R`, the induced map of conormal modules is semilinear
over `S ⊗[k] S → R ⊗[k] R`, where the tensor squares act through the multiplications to `S` and
`R`. -/
lemma cotangentMap_lmul'_smul (x : S ⊗[k] S) (c : P.Cotangent) :
    Algebra.Extension.Cotangent.map g (Algebra.TensorProduct.lmul' k (S := S) x • c) =
      Algebra.TensorProduct.lmul' k (S := R) (Algebra.TensorProduct.map
        (IsScalarTower.toAlgHom k S R) (IsScalarTower.toAlgHom k S R) x) •
          Algebra.Extension.Cotangent.map g c := by
  rw [map_smul, Algebra.TensorProduct.lmul'_map]
  exact (algebraMap_smul R _ _).symm

/-- The natural map $I' / (I')^2 \to I / I^2$ of a morphism of extensions over `S → R`, as a
morphism of `S ⊗[k] S`-modules between diagonal bimodules. -/
def conormalSquareMap :
    (restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := S)).toRingHom).obj
        (ModuleCat.of S P.Cotangent) ⟶
      (tensorRestrict k S R).obj
        ((restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
          (ModuleCat.of R P'.Cotangent)) :=
  ModuleCat.ofHom
    (X := (restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := S)).toRingHom).obj
      (ModuleCat.of S P.Cotangent))
    (Y := (tensorRestrict k S R).obj
      ((restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
        (ModuleCat.of R P'.Cotangent)))
    { toFun := fun c ↦ Algebra.Extension.Cotangent.map g c
      map_add' := map_add (Algebra.Extension.Cotangent.map g)
      map_smul' := cotangentMap_lmul'_smul g }

/-- The morphism `conormalSquareMap g` of `S ⊗[k] S`-modules is, on elements, the map of conormal
modules induced by the morphism `g` of presentations. -/
lemma conormalSquareMap_apply (c : P.Cotangent) :
    conormalSquareMap g c = Algebra.Extension.Cotangent.map g c :=
  rfl

end Conormal

/-- The maps `[i] ↦ [1 ⊗ i ⊗ 1]` are compatible with `A → A'` and `S → R`. -/
lemma cotangentToHomology_comp_homologyMap_square :
    cotangentToHomology P ≫
        HomologicalComplex.homologyMap (diagonalBaseChangeBarComplexSquareMap g) 1 ≫
          (mapExactHomologyIso (tensorRestrict k S R) _ 1).hom =
      conormalSquareMap g ≫ (tensorRestrict k S R).map (cotangentToHomology P') := by
  refine ModuleCat.hom_ext (LinearMap.ext fun c ↦ ?_)
  obtain ⟨i, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective c
  have hz := algebraMap_toAlgHom_eq_zero_of_mem_ker g i
  have hc : (diagonalBaseChangeBarComplexSquareMap g).f 1 (conormalCycleKer P i).1 =
      conormalCycle P' (g.toAlgHom i) := by
    rw [coe_conormalCycleKer]
    exact diagonalBaseChangeBarComplexSquareMap_f_one_conormalCycle g (i : P.Ring)
  have hd := (congrArg ((diagonalBaseChangeBarComplex P').d 1 0).hom hc).trans
    (d_conormalCycle_eq_zero P' _ hz)
  have h₁ := HomologicalComplex.homologyMap_moduleCatHomologyClass 2 1 0 (by simp) (by simp)
    (diagonalBaseChangeBarComplexSquareMap g) (conormalCycleKer P i) hd
  have h₂ := (diagonalBaseChangeBarComplex
    P').mapExactHomologyIso_restrictScalars_moduleCatHomologyClass
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k S R)
        (IsScalarTower.toAlgHom k S R)).toRingHom 2 1 0 (by simp) (by simp)
      ⟨(diagonalBaseChangeBarComplexSquareMap g).f 1 (conormalCycleKer P i).1, hd⟩ hd
  refine (congrArg (fun w ↦ (mapExactHomologyIso (tensorRestrict k S R) _ 1).hom.hom
    ((HomologicalComplex.homologyMap (diagonalBaseChangeBarComplexSquareMap g) 1).hom w))
      ((cotangentToHomology_mk P i).trans (conormalHomologyClass_eq P i))).trans ?_
  refine (congrArg (mapExactHomologyIso (tensorRestrict k S R) _ 1).hom.hom h₁).trans
    (h₂.trans ?_)
  refine (congrArg ((diagonalBaseChangeBarComplex P').moduleCatHomologyClass 2 1 0 (by simp)
    (by simp)) (Subtype.ext (hc.trans
      (coe_conormalCycleKer P' ⟨g.toAlgHom i, RingHom.mem_ker.2 hz⟩).symm) :
      _ = conormalCycleKer P' ⟨g.toAlgHom i, RingHom.mem_ker.2 hz⟩)).trans ?_
  exact ((conormalHomologyClass_eq P' _).symm.trans (cotangentToHomology_mk P' _).symm).trans
    (congrArg (cotangentToHomology P').hom (Algebra.Extension.Cotangent.map_mk g i).symm)

variable [Module.Projective k S] [Module.Projective k R]

/-- The diagram chase in the proof of `homologyFunctor_map_diagonalBaseChangeSquareMap_negOne`. -/
private lemma homology_squareMap_negOne_diagram {𝒟 : Type*} [Category* 𝒟] {A B C D E G K W : 𝒟}
    (a : A ⟶ B) (b : B ⟶ C) (n' : C ⟶ W) (t' : W ⟶ D) (b' : C ⟶ D) (o : A ⟶ E) (y : E ⟶ G)
    (x : G ⟶ D) (n : A ⟶ K) (t : K ⟶ E) (m : K ⟶ W) (e₁ : a ≫ b ≫ b' = o ≫ y ≫ x)
    (e₂ : n' ≫ t' = b') (e₃ : n ≫ t = o) (e₄ : t ≫ y ≫ x = m ≫ t') :
    (a ≫ b ≫ n') ≫ t' = (n ≫ m) ≫ t' := by
  rw [Category.assoc, Category.assoc, e₂, e₁, ← e₃, Category.assoc, e₄, Category.assoc]

/-- **Lemma 4.4** (`lem:theta_functorial`), a step of the proof: the morphism
$\mathcal T_{S/A} \to \mathcal T_{R/A'}$ induces the natural map
$I' / (I')^2 \to I / I^2$ on $H^{-1}$. -/
lemma homologyFunctor_map_diagonalBaseChangeSquareMap_negOne :
    (DerivedCategory.homologyFunctor _ (-1)).map (diagonalBaseChangeSquareMap g) ≫
        ((tensorRestrict k S R).mapDerivedCategoryHomologyIso (-1)).hom.app _ ≫
          (tensorRestrict k S R).map (diagonalBaseChangeHomologyNegOneIso P').hom =
      (diagonalBaseChangeHomologyNegOneIso P).hom ≫ conormalSquareMap g := by
  let F := tensorRestrict k S R
  have h := homologyFunctor_map_diagonalBaseChangeSquareMap g 1
  have h' := cotangentToHomology_comp_homologyMap_square g
  have k₁ := diagonalBaseChangeHomologyNegOneIso_hom_comp_cotangentToHomology P
  have k₂ := (F.map_comp _ _).symm.trans (congrArg F.map
    (diagonalBaseChangeHomologyNegOneIso_hom_comp_cotangentToHomology P'))
  exact (cancel_mono (F.map (cotangentToHomology P'))).1
    (homology_squareMap_negOne_diagram _ _ _ _ _ _ _ _ _ _ _ h k₂ k₁ h')

end DCAG.CompleteIntersection
