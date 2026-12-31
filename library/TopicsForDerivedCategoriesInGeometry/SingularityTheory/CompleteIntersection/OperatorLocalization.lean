/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.TwoSidedLocalization

/-!
# Localization of the operators of a complete intersection

Let `R → S` be a flat epimorphism of commutative `k`-algebras, for example a localization, with `R`
flat over `k`.  This file gives the localization $S \otimes_R \xi \otimes_R S : S \to S[n]$ of a
morphism $\xi : R \to R[n]$ of `D(R ⊗[k] R)`.  It proves that the localization of
$\xi \otimes^{\mathbf L}_R M$ is the operator of the localization of $\xi$ on
$S \otimes^{\mathbf L}_R M$, by the naturality in $\xi$ of the localization morphism, which is an
isomorphism for `P = R` and `P = R[n]` ([Lan26l, proof of Lemma 5.2]).

## Main definitions

* `DCAG.CompleteIntersection.localizedMorphism`: the localization of a morphism
  `R ⟶ R[n]`.

## Main results

* `DCAG.CompleteIntersection.localizedMorphism_eq`: it is $S \otimes_R \xi \otimes_R S$.
* `DCAG.CompleteIntersection.extendScalars_map_diagonalOperator_localizedMorphism`: the
  localization of the operator of $\xi$.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 5.2.
-/

@[expose] public section

open CategoryTheory CochainComplex.ExtendScalars CochainComplex.DerivedExtensionScalars

open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)
open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k : Type u) {R : Type u} (S : Type u) [CommRing k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-! ### The localization of a class -/

variable [Module.Flat R S] [Epi (CommRingCat.ofHom (algebraMap R S))] {n : ℤ}

/-- The localization `S ⟶ S[n]` of a morphism `x : R ⟶ R[n]` of `D(R ⊗[k] R)`: its extension of
scalars, read through the isomorphism of the extension of scalars of `R` with `S`. -/
def localizedMorphism (x : diagonal k R ⟶ (diagonal k R)⟦n⟧) : diagonal k S ⟶ (diagonal k S)⟦n⟧ :=
  inv (diagonalExtendHom k R S) ≫ (bimoduleExtend k R S).map x ≫
    ((bimoduleExtend k R S).commShiftIso n).hom.app _ ≫ (diagonalExtendHom k R S)⟦n⟧'

/-- The diagram chase in the proof of `comp_diagonalSquareMap_shift`. -/
private lemma comp_shift_diagram {𝒟 𝒟' : Type*} [Category* 𝒟] [Category* 𝒟'] {L : 𝒟 ⥤ 𝒟'}
    {D : 𝒟' ⥤ 𝒟} (adj : L ⊣ D) {T : 𝒟 ⥤ 𝒟} {T' : 𝒟' ⥤ 𝒟'} {A : 𝒟} {B : 𝒟'} (x : A ⟶ T.obj A)
    (y : B ⟶ T'.obj B) (q : A ⟶ D.obj B) (c : D.obj (T'.obj B) ≅ T.obj (D.obj B))
    (l : ∀ X, L.obj (T.obj X) ⟶ T'.obj (L.obj X))
    (hl : L.map (T.map q) ≫ l (D.obj B) = l A ≫ T'.map (L.map q))
    (hε : L.map c.hom ≫ l (D.obj B) ≫ T'.map (adj.counit.app B) = adj.counit.app (T'.obj B))
    (w : L.map x ≫ l A ≫ T'.map (L.map q ≫ adj.counit.app B) =
      (L.map q ≫ adj.counit.app B) ≫ y) :
    x ≫ T.map q = q ≫ D.map y ≫ c.hom := by
  rw [← Category.assoc q, ← Iso.comp_inv_eq]
  apply (adj.homEquiv _ _).symm.injective
  have hε' : L.map c.inv ≫ adj.counit.app (T'.obj B) =
      l (D.obj B) ≫ T'.map (adj.counit.app B) := by
    rw [← hε, ← L.map_comp_assoc, c.inv_hom_id, L.map_id, Category.id_comp]
  rw [adj.homEquiv_counit, adj.homEquiv_counit]
  simp only [L.map_comp, Category.assoc, hε', adj.counit_naturality]
  rw [reassoc_of% hl, ← T'.map_comp, w, Category.assoc]

/-- The morphism `x` and its localization correspond to each other under `R → S`. -/
lemma comp_diagonalSquareMap_shift (x : diagonal k R ⟶ (diagonal k R)⟦n⟧) :
    x ≫ (diagonalSquareMap k R S)⟦n⟧' =
      diagonalSquareMap k R S ≫
        (tensorRestrict k R S).mapDerivedCategory.map (localizedMorphism k S x) ≫
          ((tensorRestrict k R S).mapDerivedCategory.commShiftIso n).hom.app _ := by
  have h₁ := NatTrans.shift_app_comm
    (totalDerivedExtensionScalarsAdjunction (tensorSquareMap k R S)).counit n
    (diagonal k S)
  rw [Functor.commShiftIso_comp_hom_app, Category.assoc] at h₁
  refine comp_shift_diagram (totalDerivedExtensionScalarsAdjunction (tensorSquareMap k R S)) x _ _
    (((tensorRestrict k R S).mapDerivedCategory.commShiftIso n).app _)
    (fun X ↦ ((bimoduleExtend k R S).commShiftIso n).hom.app X)
    (((bimoduleExtend k R S).commShiftIso n).hom.naturality (diagonalSquareMap k R S))
    (h₁.trans (Category.comp_id _)) ?_
  rw [← diagonalExtendHom_eq_map_comp_counit]
  exact (IsIso.hom_inv_id_assoc (diagonalExtendHom k R S) _).symm

/-- The localization of `x` and the isomorphism of the extension of scalars of `R` with `S`. -/
lemma bimoduleExtend_map_comp_localizedMorphism (x : diagonal k R ⟶ (diagonal k R)⟦n⟧) :
    (bimoduleExtend k R S).map x ≫ ((bimoduleExtend k R S).commShiftIso n).hom.app _ ≫
        (diagonalExtendHom k R S)⟦n⟧' =
      diagonalExtendHom k R S ≫ localizedMorphism k S x :=
  (IsIso.hom_inv_id_assoc (diagonalExtendHom k R S) _).symm

section Operator

variable [Module.Flat k R] {M : CochainComplex (ModuleCat.{u} R) ℤ} (hM : M.KFlat)

/-- The isomorphism of $S \otimes^{\mathbf L}_R M$ with $S \otimes_R M$ given by the localization
morphism at `P = R`, the associativity and the isomorphisms $R \otimes^{\mathbf L}_R M \cong M$ and
$S \otimes^{\mathbf L}_S (S \otimes_R M) \cong S \otimes_R M$. -/
def localizationDiagonalIso :
    (derivedExtend R S).obj (DerivedCategory.Q.obj M) ≅
      DerivedCategory.Q.obj ((mapCochainComplex (algebraMap R S)).obj M) :=
  (derivedExtend R S).mapIso ((bimoduleTensorDiagonalIso k R).app _).symm ≪≫
    (asIso ((twoSidedLocalization k S hM).app (diagonal k R)) :) ≪≫
    (restrictRightTensorIso k S hM).app _ ≪≫
    ((bimoduleTensor k S).flip.obj _).mapIso (asIso (diagonalExtendHom k R S)) ≪≫
    (bimoduleTensorDiagonalIso k S).app _

/-- The diagram chase in the proof of
`extendScalars_map_diagonalOperator_comp_localizationDiagonalIso`. -/
private lemma localization_operator_diagram {𝒟 𝒟' : Type*} [Category* 𝒟] [Category* 𝒟']
    (L : 𝒟 ⥤ 𝒟') (Θ : 𝒟' ⥤ 𝒟') {M A A₁ A₂ M' : 𝒟} (i : M ⟶ A) (p : A ⟶ M) (tx : A ⟶ A₁)
    (ct : A₁ ⟶ A₂) (pn : A₂ ⟶ M') (cM : L.obj M' ⟶ Θ.obj (L.obj M))
    (cA : L.obj A₂ ⟶ Θ.obj (L.obj A)) {B B₁ B₂ C C₁ N : 𝒟'} (l : L.obj A ⟶ B) (l₁ : L.obj A₁ ⟶ B₁)
    (tq : B ⟶ C) (v : C ⟶ N) (v' : N ⟶ C) (tx' : B ⟶ B₁) (cΦ : B₁ ⟶ B₂) (cB : B₂ ⟶ Θ.obj B)
    (tq' : B₂ ⟶ C₁) (ty : C ⟶ C₁) (cC : C₁ ⟶ Θ.obj C) (hp : p ≫ i = 𝟙 _) (hv : v ≫ v' = 𝟙 _)
    (w₁ : L.map pn ≫ cM = cA ≫ Θ.map (L.map p)) (w₃ : L.map ct ≫ cA ≫ Θ.map l = l₁ ≫ cΦ ≫ cB)
    (w₄ : L.map tx ≫ l₁ = l ≫ tx') (w₅ : cB ≫ Θ.map tq = tq' ≫ cC)
    (w₆ : tx' ≫ cΦ ≫ tq' = tq ≫ ty) :
    (L.map (i ≫ tx ≫ ct ≫ pn) ≫ cM) ≫ Θ.map (L.map i ≫ l ≫ tq ≫ v) =
      (L.map i ≫ l ≫ tq ≫ v) ≫ v' ≫ ty ≫ cC ≫ Θ.map v := by
  have hpi : Θ.map (L.map p) ≫ Θ.map (L.map i) = 𝟙 _ := by
    rw [← Θ.map_comp, ← L.map_comp, hp, L.map_id, Θ.map_id]
  simp only [L.map_comp, Θ.map_comp, Category.assoc, reassoc_of% w₁, reassoc_of% hpi,
    reassoc_of% w₃, reassoc_of% w₄, reassoc_of% w₅, reassoc_of% w₆, reassoc_of% hv]

/-- The localization of $x \otimes^{\mathbf L}_R M$ and the operator of the localization of `x` on
$S \otimes_R M$, by the naturality of the localization morphism in `x`. -/
lemma extendScalars_map_diagonalOperator_comp_localizationDiagonalIso
    (x : diagonal k R ⟶ (diagonal k R)⟦n⟧) :
    ((derivedExtend R S).map (diagonalOperator x (DerivedCategory.Q.obj M)) ≫
        ((derivedExtend R S).commShiftIso n).hom.app _) ≫ (localizationDiagonalIso k S hM).hom⟦n⟧' =
      (localizationDiagonalIso k S hM).hom ≫ diagonalOperator (localizedMorphism k S x)
        (DerivedCategory.Q.obj ((mapCochainComplex (algebraMap R S)).obj M)) := by
  let T := (bimoduleTensor k R).flip.obj (DerivedCategory.Q.obj M)
  let N := DerivedCategory.Q.obj ((mapCochainComplex (algebraMap R S)).obj M)
  let T' := (bimoduleTensor k S).flip.obj N
  let L := derivedExtend R S
  let Φ := bimoduleExtend k R S
  let l : T ⋙ L ⟶ Φ ⋙ T' := twoSidedLocalization k S hM ≫
    Functor.whiskerLeft Φ (restrictRightTensorIso k S hM).hom
  have w₃ := NatTrans.shift_app_comm l n (diagonal k R)
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app, Category.assoc] at w₃
  have w₆ := (T'.map_comp _ _).symm.trans ((congrArg T'.map
    (bimoduleExtend_map_comp_localizedMorphism k S x)).trans (T'.map_comp _ _))
  have hκ : (localizationDiagonalIso k S hM).hom =
      L.map ((bimoduleTensorDiagonalIso k R).inv.app _) ≫ l.app (diagonal k R) ≫
        T'.map (diagonalExtendHom k R S) ≫ (bimoduleTensorDiagonalIso k S).hom.app N :=
    congrArg (_ ≫ ·) (Category.assoc _ _ _).symm
  rw [diagonalOperator_eq, diagonalOperator_eq, hκ]
  exact localization_operator_diagram L (shiftFunctor _ n) _
    ((bimoduleTensorDiagonalIso k R).hom.app _) _ _ _ _ _ (l.app (diagonal k R)) _ _ _ _ _
    (T'.map ((Φ.commShiftIso n).hom.app (diagonal k R))) ((T'.commShiftIso n).hom.app _)
    (T'.map ((diagonalExtendHom k R S)⟦n⟧')) _ _
    ((bimoduleTensorDiagonalIso k R).hom_inv_id_app _)
    ((bimoduleTensorDiagonalIso k S).hom_inv_id_app _)
    ((L.commShiftIso n).hom.naturality _) w₃ (l.naturality x)
    ((T'.commShiftIso n).hom.naturality _).symm
    ((congrArg (_ ≫ ·) (T'.map_comp _ _).symm).trans w₆)

/-- **Lemma 5.2** (`lem:global_hoch`), the restriction to $D(s)$.  For a flat epimorphism `R → S`,
for example $S = R_s$, a morphism $\xi : R \to R[n]$ of `D(R ⊗[k] R)` and `M` in `D(R)`, the
localization of $\xi \otimes^{\mathbf L}_R M$ is the action of the localization of $\xi$ on
$S \otimes^{\mathbf L}_R M$.

Source statement: "By naturality with respect to $\xi\colon R\to R[2]$, the localization of
$\xi\otimes_R^{\mathbf{L}}M$ agrees with the action of the localized Hochschild class on
$R_s\otimes_R^{\mathbf{L}}M$." -/
theorem extendScalars_map_diagonalOperator_localizedMorphism
    (x : diagonal k R ⟶ (diagonal k R)⟦n⟧) (M : DerivedCategory (ModuleCat.{u} R)) :
    (derivedExtend R S).map (diagonalOperator x M) ≫
        ((derivedExtend R S).commShiftIso n).hom.app M =
      diagonalOperator (localizedMorphism k S x) ((derivedExtend R S).obj M) := by
  obtain ⟨K, hK, ⟨i⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative M
  let L := derivedExtend R S
  let y := localizedMorphism k S x
  have h₁ : L.map (diagonalOperator x (DerivedCategory.Q.obj K)) ≫
      (L.commShiftIso n).hom.app _ = diagonalOperator y (L.obj (DerivedCategory.Q.obj K)) := by
    rw [← cancel_mono ((localizationDiagonalIso k S hK).hom⟦n⟧')]
    exact (extendScalars_map_diagonalOperator_comp_localizationDiagonalIso k S hK x).trans
      (diagonalOperator_naturality y (localizationDiagonalIso k S hK).hom)
  have h₂ := (L.map_comp _ _).symm.trans ((congrArg L.map
    (diagonalOperator_naturality x i.hom)).trans (L.map_comp _ _))
  have h₃ := (L.commShiftIso n).hom.naturality i.hom
  rw [← cancel_epi (L.map i.hom), diagonalOperator_naturality y (L.map i.hom), ← h₁,
    ← Category.assoc, h₂, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) h₃

end Operator

section TwoSided

variable [Module.Flat k R] [Module.Flat k S]

/-- The isomorphism $S \cong S \otimes^{\mathbf L}_R R \otimes^{\mathbf L}_R S$. -/
def twoSidedDiagonalIso : diagonal k S ≅ (twoSidedTensor k R S).obj (diagonal k R) :=
  (asIso (diagonalExtendHom k R S)).symm ≪≫ (bimoduleExtendIsoTwoSidedTensor k R S).app _

variable (n) in
/-- The isomorphism $S \otimes^{\mathbf L}_R R[n] \otimes^{\mathbf L}_R S \cong S[n]$. -/
def twoSidedDiagonalShiftIso :
    (twoSidedTensor k R S).obj ((diagonal k R)⟦n⟧) ≅ (diagonal k S)⟦n⟧ :=
  ((bimoduleExtendIsoTwoSidedTensor k R S).app _).symm ≪≫
    ((bimoduleExtend k R S).commShiftIso n).app _ ≪≫
      (shiftFunctor _ n).mapIso (asIso (diagonalExtendHom k R S))

/-- The localization of `x : R ⟶ R[n]` is
$S \otimes^{\mathbf L}_R x \otimes^{\mathbf L}_R S$, read through
$S \otimes^{\mathbf L}_R R \otimes^{\mathbf L}_R S \cong S$. -/
theorem localizedMorphism_eq (x : diagonal k R ⟶ (diagonal k R)⟦n⟧) :
    localizedMorphism k S x = (twoSidedDiagonalIso k S).hom ≫ (twoSidedTensor k R S).map x ≫
      (twoSidedDiagonalShiftIso k S n).hom := by
  have h := (bimoduleExtendIsoTwoSidedTensor k R S).hom.naturality x
  simp only [localizedMorphism, twoSidedDiagonalIso, twoSidedDiagonalShiftIso, Iso.trans_hom,
    Iso.symm_hom, asIso_inv, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, asIso_hom,
    Category.assoc, ← reassoc_of% h, Iso.hom_inv_id_app_assoc]

end TwoSided

end DCAG.CompleteIntersection
