/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.BimoduleTensorChangeUnit
import FourierMukai.CompleteIntersection.DiagonalExtAction
import FourierMukai.Tags.Attribute

/-!
# Restriction of scalars of the operators of a complete intersection

Let `S → R` be a homomorphism of commutative `k`-algebras and let `x : S ⟶ S[n]` and
`y : R ⟶ R[n]` be morphisms of the derived categories of bimodules that correspond to each other
under `S → R`.  For `M` in `D(R)`, the restriction of scalars of $y \otimes^{\mathbf L}_R M$ is
$x \otimes^{\mathbf L}_S M$.  Applied to the classes $\nu'[2] \circ \theta_{A'/A}$ and
$\nu[2] \circ \theta_{R/A}$ of surjections `A → A' → R` this is [Lan26l, Lemma 4.6].

## Main results

* `FourierMukai.CompleteIntersection.map_diagonalOperator_comp_commShiftIso`: the restriction of
  the operator of a morphism of bimodules.
* `FourierMukai.CompleteIntersection.map_diagonalExtOperator_conormalExtClass`: Lemma 4.6.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 4.6.
-/

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace FourierMukai.CompleteIntersection

open CochainComplex.ExtendScalars CochainComplex.DerivedExtensionScalars

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k S R : Type u} [CommRing k] [CommRing S] [CommRing R] [Algebra k S] [Algebra k R]
  [Algebra S R] [IsScalarTower k S R]

lemma diagonalOperator_eq {n : ℤ} (x : diagonal k R ⟶ (diagonal k R)⟦n⟧)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    diagonalOperator x M = (bimoduleTensorDiagonalIso k R).inv.app M ≫
      ((bimoduleTensor k R).flip.obj M).map x ≫
        (((bimoduleTensor k R).flip.obj M).commShiftIso n).hom.app (diagonal k R) ≫
          ((bimoduleTensorDiagonalIso k R).hom.app M)⟦n⟧' :=
  rfl

variable {M : CochainComplex (ModuleCat.{u} S) ℤ} (hM : M.KFlat)

variable (k R) in
/-- The morphism $M \cong S \otimes^{\mathbf L}_S M \to R \otimes^{\mathbf L}_S M \cong
R \otimes_S M$ of `D(S)` obtained by tensoring `S → R` with `M` over the right action. -/
def bimoduleTensorUnit : DerivedCategory.Q.obj M ⟶
    (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.obj
      (DerivedCategory.Q.obj ((mapCochainComplex (algebraMap S R)).obj M)) :=
  (bimoduleTensorDiagonalIso k S).inv.app (DerivedCategory.Q.obj M) ≫
    ((bimoduleTensor k S).map (diagonalSquareMap k S R)).app (DerivedCategory.Q.obj M) ≫
      (bimoduleTensorChangeIso k R hM).hom.app (diagonal k R) ≫
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.map
          ((bimoduleTensorDiagonalIso k R).hom.app
            (DerivedCategory.Q.obj ((mapCochainComplex (algebraMap S R)).obj M)))

/-- The image under a functor `F` of the morphism `N ⟶ N⟦n⟧` induced by `y : R ⟶ R⟦n⟧`. -/
lemma map_diagonalOperator {𝒟 : Type*} [Category* 𝒟] (F : DerivedCategory (ModuleCat.{u} R) ⥤ 𝒟)
    {n : ℤ} (y : diagonal k R ⟶ (diagonal k R)⟦n⟧) (N : DerivedCategory (ModuleCat.{u} R)) :
    F.map (diagonalOperator y N) = F.map ((bimoduleTensorDiagonalIso k R).inv.app N) ≫
      F.map (((bimoduleTensor k R).flip.obj N).map y) ≫
        F.map ((((bimoduleTensor k R).flip.obj N).commShiftIso n).hom.app (diagonal k R)) ≫
          F.map (((bimoduleTensorDiagonalIso k R).hom.app N)⟦n⟧') := by
  rw [diagonalOperator_eq]
  exact (F.map_comp _ _).trans (congrArg (_ ≫ ·) ((F.map_comp _ _).trans
    (congrArg (_ ≫ ·) (F.map_comp _ _))))

/-- The isomorphism `P ⊗ᴸ_S M ≅ P ⊗ᴸ_R (R ⊗_S M)` at the diagonal bimodule commutes with the
shifts, written with the shifts of the functors that compose its two sides. -/
lemma bimoduleTensorChangeIso_hom_app_comp_commShiftIso (n : ℤ) :
    (bimoduleTensorChangeIso k R hM).hom.app _ ≫
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.map
          ((((bimoduleTensor k R).flip.obj (DerivedCategory.Q.obj
            ((mapCochainComplex (algebraMap S R)).obj M))).commShiftIso n).hom.app
              (diagonal k R)) ≫
        ((ModuleCat.restrictScalars.{u, u, u}
          (algebraMap S R)).mapDerivedCategory.commShiftIso n).hom.app _ =
      ((bimoduleTensor k S).flip.obj (DerivedCategory.Q.obj M)).map
          (((tensorRestrict k S R).mapDerivedCategory.commShiftIso n).hom.app (diagonal k R)) ≫
        (((bimoduleTensor k S).flip.obj (DerivedCategory.Q.obj M)).commShiftIso n).hom.app _ ≫
          ((bimoduleTensorChangeIso k R hM).hom.app (diagonal k R))⟦n⟧' := by
  have h := NatTrans.shift_app_comm (bimoduleTensorChangeIso k R hM).hom n (diagonal k R)
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app] at h
  exact h.symm.trans (Category.assoc _ _ _)

/-- The diagram chase in the proof of `bimoduleTensorUnit_comp_map_diagonalOperator`. -/
private lemma bimoduleTensorUnit_diagram {𝒟 : Type*} [Category* 𝒟] {T : 𝒟 ⥤ 𝒟}
    {A₀ A A₁ A₂ B B₁ B₂ E F Z : 𝒟} (i : A₀ ⟶ A) (j : A ⟶ A₀) (qU : A ⟶ A₁) (ar : A₁ ⟶ B) (p : B ⟶ E)
    (p' : E ⟶ B) (y₁ : B ⟶ B₁) (cv : B₁ ⟶ B₂) (pn : B₂ ⟶ F) (c₁ : F ⟶ T.obj E) (c₂ : B₂ ⟶ T.obj B)
    (uy : A₁ ⟶ A₂) (ar' : A₂ ⟶ B₁) (uc : A₂ ⟶ Z) (cU' : Z ⟶ T.obj A₁) {W : 𝒟} (ux : A ⟶ W)
    (uq : W ⟶ Z) (cU : W ⟶ T.obj A) (w₁ : j ≫ i = 𝟙 _) (w₂ : p ≫ p' = 𝟙 _)
    (w₃ : pn ≫ c₁ = c₂ ≫ T.map p) (w₄ : uy ≫ ar' = ar ≫ y₁)
    (w₅ : ar' ≫ cv ≫ c₂ = uc ≫ cU' ≫ T.map ar) (w₆ : qU ≫ uy ≫ uc = ux ≫ uq)
    (w₇ : uq ≫ cU' = cU ≫ T.map qU) :
    (i ≫ qU ≫ ar ≫ p) ≫ (p' ≫ y₁ ≫ cv ≫ pn) ≫ c₁ =
      (i ≫ ux ≫ cU ≫ T.map j) ≫ T.map (i ≫ qU ≫ ar ≫ p) := by
  simp only [Category.assoc, reassoc_of% w₂, w₃, ← reassoc_of% w₄, reassoc_of% w₅,
    reassoc_of% w₆, reassoc_of% w₇, ← T.map_comp, reassoc_of% w₁]

/-- The commutative square of [Lan26l, proof of Lemma 4.6]: the morphism
$M \to R \otimes_S M$ intertwines $x \otimes^{\mathbf L}_S M$ with the restriction of
$y \otimes^{\mathbf L}_R (R \otimes_S M)$. -/
lemma bimoduleTensorUnit_comp_map_diagonalOperator {n : ℤ}
    (x : diagonal k S ⟶ (diagonal k S)⟦n⟧) (y : diagonal k R ⟶ (diagonal k R)⟦n⟧)
    (h : x ≫ (diagonalSquareMap k S R)⟦n⟧' =
      diagonalSquareMap k S R ≫ (tensorRestrict k S R).mapDerivedCategory.map y ≫
        ((tensorRestrict k S R).mapDerivedCategory.commShiftIso n).hom.app _) :
    bimoduleTensorUnit k R hM ≫
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.map
            (diagonalOperator y _) ≫
          ((ModuleCat.restrictScalars.{u, u, u}
            (algebraMap S R)).mapDerivedCategory.commShiftIso n).hom.app _ =
      diagonalOperator x (DerivedCategory.Q.obj M) ≫ (bimoduleTensorUnit k R hM)⟦n⟧' := by
  let N := DerivedCategory.Q.obj ((mapCochainComplex (algebraMap S R)).obj M)
  let D := (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory
  let H := (tensorRestrict k S R).mapDerivedCategory
  let U := (bimoduleTensor k S).flip.obj (DerivedCategory.Q.obj M)
  let V := (bimoduleTensor k R).flip.obj N
  let a := (bimoduleTensorChangeIso k R hM).hom
  let q := diagonalSquareMap k S R
  let uS := (bimoduleTensorDiagonalIso k S).app (DerivedCategory.Q.obj M)
  let uR := (bimoduleTensorDiagonalIso k R).app N
  have f₁ : D.map (diagonalOperator y N) = D.map uR.inv ≫ D.map (V.map y) ≫
      D.map ((V.commShiftIso n).hom.app (diagonal k R)) ≫ D.map (uR.hom⟦n⟧') :=
    map_diagonalOperator D y N
  have f₂ : D.map (uR.hom⟦n⟧') ≫ (D.commShiftIso n).hom.app N =
      (D.commShiftIso n).hom.app _ ≫ (D.map uR.hom)⟦n⟧' :=
    (D.commShiftIso n).hom.naturality uR.hom
  have f₃ : U.map (H.map y) ≫ a.app _ = a.app (diagonal k R) ≫ D.map (V.map y) :=
    a.naturality y
  have f₄ : a.app _ ≫ D.map ((V.commShiftIso n).hom.app (diagonal k R)) ≫
      (D.commShiftIso n).hom.app _ = U.map ((H.commShiftIso n).hom.app (diagonal k R)) ≫
        (U.commShiftIso n).hom.app _ ≫ (a.app (diagonal k R))⟦n⟧' :=
    bimoduleTensorChangeIso_hom_app_comp_commShiftIso hM n
  have f₅ : U.map q ≫ U.map (H.map y) ≫ U.map ((H.commShiftIso n).hom.app (diagonal k R)) =
      U.map x ≫ U.map (q⟦n⟧') := by
    rw [← U.map_comp, ← U.map_comp, ← U.map_comp]
    exact congrArg U.map h.symm
  have f₆ : U.map (q⟦n⟧') ≫ (U.commShiftIso n).hom.app _ =
      (U.commShiftIso n).hom.app _ ≫ (U.map q)⟦n⟧' :=
    (U.commShiftIso n).hom.naturality q
  let T := shiftFunctor (DerivedCategory (ModuleCat.{u} S)) n
  have g₁ : uS.hom ≫ uS.inv = 𝟙 _ := uS.hom_inv_id
  have g₂ : D.map uR.hom ≫ D.map uR.inv = 𝟙 _ :=
    (D.map_comp _ _).symm.trans ((congrArg D.map uR.hom_inv_id).trans (D.map_id _))
  exact (congrArg (fun w ↦ bimoduleTensorUnit k R hM ≫ w ≫ _) f₁).trans
    (bimoduleTensorUnit_diagram _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g₁ g₂ f₂ f₃ f₄ f₅ f₆)

/-- The morphism $M \to R \otimes_S M$ is the unit of the adjunction between derived extension and
restriction of scalars along `S → R`. -/
lemma bimoduleTensorUnit_eq_unit :
    bimoduleTensorUnit k R hM =
      (restrictAdjunction (algebraMap S R)).unit.app (DerivedCategory.Q.obj M) ≫
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.map
          ((totalDerivedExtensionScalars.{u, u, u} (algebraMap S R)).comparison.app M) :=
  (bimoduleTensorChange_unit k R hM).trans (restrictAdjunction_unit_app_Q (algebraMap S R) M).symm

variable (k) in
/-- For `M` in `D(R)`, there is a K-flat complex `K` of `S`-modules representing its restriction to
`S`, and a morphism $\varepsilon \colon R \otimes_S K \to M$ whose restriction, after the unit
$K \to R \otimes_S K$, is the isomorphism from `K` to `M`: the counit of the adjunction. -/
lemma exists_kFlat_bimoduleTensorUnit_comp_map (M : DerivedCategory (ModuleCat.{u} R)) :
    ∃ (K : CochainComplex (ModuleCat.{u} S) ℤ) (hK : K.KFlat)
      (i : DerivedCategory.Q.obj K ≅
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.obj M)
      (ε : DerivedCategory.Q.obj ((mapCochainComplex (algebraMap S R)).obj K) ⟶ M),
      bimoduleTensorUnit k R hK ≫
        (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.map ε =
          i.hom := by
  let D := (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory
  let L := (totalDerivedExtensionScalars.{u, u, u} (algebraMap S R)).functor
  let adj := restrictAdjunction (algebraMap S R)
  obtain ⟨K, hK, ⟨i⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative (D.obj M)
  let c := (totalDerivedExtensionScalars.{u, u, u} (algebraMap S R)).comparison.app K
  have : IsIso c := isIso_comparison_app (algebraMap S R) hK
  let ε := inv c ≫ L.map i.hom ≫ adj.counit.app M
  refine ⟨K, hK, i, ε, ?_⟩
  have h₁ : D.map c ≫ D.map ε = D.map (L.map i.hom) ≫ D.map (adj.counit.app M) := by
    rw [← D.map_comp, ← D.map_comp, IsIso.hom_inv_id_assoc]
  have h₂ := adj.unit.naturality i.hom
  have h₃ := adj.right_triangle_components M
  refine (congrArg (· ≫ D.map ε) (bimoduleTensorUnit_eq_unit hK)).trans
    ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₂.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (i.hom ≫ ·) h₃).trans (Category.comp_id _)))))

/-- The diagram chase in the proof of `map_diagonalOperator_comp_commShiftIso`. -/
private lemma map_diagonalOperator_diagram {𝒟 : Type*} [Category* 𝒟] {A B C E F G A' B' : 𝒟}
    (η : A ⟶ B) (dε : B ⟶ C) (i : A ⟶ C) (oM : C ⟶ E) (c : E ⟶ F) (oN : B ⟶ G) (dε' : G ⟶ E)
    (c' : G ⟶ B') (tε : B' ⟶ F) (o : A ⟶ A') (tη : A' ⟶ B') (ti : A' ⟶ F) (w₁ : η ≫ dε = i)
    (w₂ : oN ≫ dε' = dε ≫ oM) (w₃ : dε' ≫ c = c' ≫ tε) (w₄ : η ≫ oN ≫ c' = o ≫ tη)
    (w₅ : tη ≫ tε = ti) : i ≫ oM ≫ c = o ≫ ti := by
  rw [← w₁, Category.assoc, ← reassoc_of% w₂, w₃, reassoc_of% w₄, w₅]

/-- Let `x : S ⟶ S[n]` in `D(S ⊗[k] S)` and `y : R ⟶ R[n]` in `D(R ⊗[k] R)` be morphisms with
`q[n] ∘ x = y ∘ q` for the homomorphism `q : S → R`.  For `M` in `D(R)`, the restriction of scalars
of $y \otimes^{\mathbf L}_R M$ is $x \otimes^{\mathbf L}_S M$. -/
theorem map_diagonalOperator_comp_commShiftIso {n : ℤ}
    (x : diagonal k S ⟶ (diagonal k S)⟦n⟧) (y : diagonal k R ⟶ (diagonal k R)⟦n⟧)
    (h : x ≫ (diagonalSquareMap k S R)⟦n⟧' =
      diagonalSquareMap k S R ≫ (tensorRestrict k S R).mapDerivedCategory.map y ≫
        ((tensorRestrict k S R).mapDerivedCategory.commShiftIso n).hom.app _)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.map
          (diagonalOperator y M) ≫
        ((ModuleCat.restrictScalars.{u, u, u}
          (algebraMap S R)).mapDerivedCategory.commShiftIso n).hom.app M =
      diagonalOperator x
        ((ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.obj M) := by
  let D := (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory
  obtain ⟨K, hK, i, ε, hε⟩ := exists_kFlat_bimoduleTensorUnit_comp_map k (S := S) M
  let η := bimoduleTensorUnit k R hK
  have hs := bimoduleTensorUnit_comp_map_diagonalOperator hK x y h
  have h₁ : D.map (diagonalOperator y _) ≫ D.map (ε⟦n⟧') =
      D.map ε ≫ D.map (diagonalOperator y M) :=
    (D.map_comp _ _).symm.trans ((congrArg D.map (diagonalOperator_naturality y ε).symm).trans
      (D.map_comp _ _))
  have h₂ : D.map (ε⟦n⟧') ≫ (D.commShiftIso n).hom.app M =
      (D.commShiftIso n).hom.app _ ≫ (D.map ε)⟦n⟧' := (D.commShiftIso n).hom.naturality ε
  have h₃ := diagonalOperator_naturality x i.hom
  let T := shiftFunctor (DerivedCategory (ModuleCat.{u} S)) n
  have hT : T.map η ≫ T.map (D.map ε) = T.map i.hom :=
    (T.map_comp _ _).symm.trans (congrArg T.map hε)
  rw [← cancel_epi i.hom]
  refine Eq.trans ?_ h₃.symm
  exact map_diagonalOperator_diagram _ _ _ _ _ _ _ _ _ _ _ _ hε h₁ h₂ hs hT

/-! ### The classes of linear maps on conormal modules -/

variable {P : Algebra.Extension.{u} k S} {P' : Algebra.Extension.{u} k R} (g : P.Hom P')
  [Module.Projective k P.Ring] [Module.Projective k P'.Ring] [Module.Projective k S]
  [Module.Projective k R] (ν' : P.Cotangent →ₗ[S] S) (ν : P'.Cotangent →ₗ[R] R)
  (h : ∀ c : P.Cotangent, ν (Algebra.Extension.Cotangent.map g c) = algebraMap S R (ν' c))

omit [Module.Projective k P.Ring] [Module.Projective k P'.Ring] [Module.Projective k S]
  [Module.Projective k R] in
include h in
/-- The hypothesis `ν ∘ ι = q ∘ ν'` as an equation of morphisms between diagonal bimodules in
`D(S ⊗[k] S)`. -/
lemma diagonalRestrict_map_comp_diagonalSquareMap :
    (diagonalRestrict k S).map (ModuleCat.ofHom ν') ≫ diagonalSquareMap k S R =
      conormalBimoduleSquareMap g ≫ (tensorRestrict k S R).mapDerivedCategory.map
        ((diagonalRestrict k R).map (ModuleCat.ofHom ν)) := by
  let F := tensorRestrict k S R
  let σ := DerivedCategory.singleFunctor (ModuleCat.{u} (S ⊗[k] S)) 0
  let a := (ModuleCat.restrictScalars.{u, u, u}
    (Algebra.TensorProduct.lmul' k (S := S)).toRingHom).map (ModuleCat.ofHom ν')
  let b := (ModuleCat.restrictScalars.{u, u, u}
    (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).map (ModuleCat.ofHom ν)
  let q := diagonalModuleMap (IsScalarTower.toAlgHom k S R)
  have hm : a ≫ q = conormalSquareMap g ≫ F.map b :=
    ModuleCat.hom_ext (LinearMap.ext fun c ↦ (h c).symm)
  have nat := (F.mapDerivedCategorySingleFunctor 0).inv.naturality b
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((σ.map_comp a q).symm.trans
    ((congrArg σ.map hm).trans (σ.map_comp _ _)))).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) nat).trans (Category.assoc _ _ _).symm)))

/-- The diagram chase in the proof of `map_diagonalExtOperator_conormalExtClass`. -/
private lemma conormalExtClass_diagram {𝒟 : Type*} [Category* 𝒟] {A B C E F G Z W : 𝒟} (θ' : A ⟶ B)
    (n' : B ⟶ C) (q' : C ⟶ E) (ι : B ⟶ F) (rn : F ⟶ E) (q : A ⟶ G) (θ : G ⟶ Z) (c : Z ⟶ F)
    (rn' : Z ⟶ W) (c' : W ⟶ E) (w₁ : n' ≫ q' = ι ≫ rn) (w₂ : θ' ≫ ι = q ≫ θ ≫ c)
    (w₃ : rn' ≫ c' = c ≫ rn) : (θ' ≫ n') ≫ q' = q ≫ (θ ≫ rn') ≫ c' := by
  simp only [Category.assoc, w₁, w₃, reassoc_of% w₂]

include g h in
/-- **Lemma 4.6** (`lem:restriction`).  Let `A → A' → R` be surjections of `k`-algebras with kernels
`I'` of `A → A'` and `I` of `A → R`, let $q : A' \to R$ and
$\iota : I' / (I')^2 \to I / I^2$ be the natural maps, and let $\nu' : I' / (I')^2 \to A'$ and
$\nu : I / I^2 \to R$ be linear maps with $\nu \circ \iota = q \circ \nu'$.  For the classes
$\xi' = \nu'[2] \circ \theta_{A'/A}$ and $\xi = \nu[2] \circ \theta_{R/A}$ and every `M` in `D(R)`,
the restriction of scalars of $\xi \otimes^{\mathbf L}_R M$ is
$\xi' \otimes^{\mathbf L}_{A'} M$ in `D(A')`.

Source statement: "Let $A\to A^\prime\to R$ be surjections of finite type $k$-algebras.  Denote by
$I^\prime$ and $I$ respectively the kernels of $A\to A^\prime$ and $A\to R$.  Write
$q\colon A^\prime\to R$ and $\iota\colon I^\prime/(I^\prime)^2\to I/I^2$ for the natural
morphisms.  Set $\nu^\prime\colon I^\prime/(I^\prime)^2\to A^\prime$ to be $A^\prime$-linear and
$\nu\colon I/I^2\to R$ be $R$-linear where $\nu\circ\iota=q\circ\nu^\prime$,
$\xi^\prime:=\nu^\prime[2]\circ\theta_{A^\prime/A}$, and $\xi:=\nu[2]\circ\theta_{R/A}$.  For
every $M\in D(R)$, the restriction of scalars of $\xi\otimes_R^{\mathbf{L}}M$ agrees with
$\xi^\prime\otimes_{A^\prime}^{\mathbf{L}}M$ in $D(A^\prime)$."

Here `S` is the source's $A'$; as in Lemma 4.4 the surjections onto `S` and `R` may have different
sources `P.Ring` and `P'.Ring`, related by a morphism of extensions `g`, and the source's statement
is the case where `g` is the identity of `A`.  The isomorphism `commShiftIso` identifies the
restriction of a shift with the shift of the restriction.  `k` is a commutative ring and the
algebras are projective over `k`, which holds over a field; no finiteness is assumed. -/
@[paper Lan26l "lem:restriction"]
theorem map_diagonalExtOperator_conormalExtClass (M : DerivedCategory (ModuleCat.{u} R)) :
    (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.map
          (diagonalExtOperator (conormalExtClass P' ν) M) ≫
        ((ModuleCat.restrictScalars.{u, u, u}
          (algebraMap S R)).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app M =
      diagonalExtOperator (conormalExtClass P ν')
        ((ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.obj M) := by
  refine map_diagonalOperator_comp_commShiftIso _ _ ?_ M
  let H := (tensorRestrict k S R).mapDerivedCategory
  let T := shiftFunctor (DerivedCategory (ModuleCat.{u} (S ⊗[k] S))) (2 : ℤ)
  let q := diagonalSquareMap k S R
  let n' := (diagonalRestrict k S).map (ModuleCat.ofHom ν')
  let n := (diagonalRestrict k R).map (ModuleCat.ofHom ν)
  have h₁ : T.map n' ≫ T.map q = T.map (conormalBimoduleSquareMap g) ≫ T.map (H.map n) :=
    (T.map_comp _ _).symm.trans ((congrArg T.map
      (diagonalRestrict_map_comp_diagonalSquareMap g ν' ν h)).trans (T.map_comp _ _))
  have h₂ := conormalConnectingHom_comp_squareMap g
  have h₃ : H.map (n⟦(2 : ℤ)⟧') ≫ (H.commShiftIso (2 : ℤ)).hom.app _ =
      (H.commShiftIso (2 : ℤ)).hom.app _ ≫ T.map (H.map n) :=
    (H.commShiftIso (2 : ℤ)).hom.naturality n
  have h₄ : H.map (conormalExtClass P' ν).hom =
      H.map (conormalConnectingHom P') ≫ H.map (n⟦(2 : ℤ)⟧') :=
    (congrArg H.map (conormalExtClass_hom P' ν)).trans (H.map_comp _ _)
  exact (congrArg (· ≫ T.map q) (conormalExtClass_hom P ν')).trans
    ((conormalExtClass_diagram _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃).trans
      (congrArg (fun w ↦ q ≫ w ≫ _) h₄.symm))

end FourierMukai.CompleteIntersection
