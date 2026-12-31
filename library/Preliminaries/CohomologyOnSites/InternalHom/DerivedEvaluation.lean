/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedComposition
public import Preliminaries.CohomologyOnSites.InternalHom.EvaluationMorphism
import Preliminaries.Tags.StacksAttribute

/-!
# The evaluation of derived internal Homs

Let `(C, O)` be a ringed site. For `K`, `L`, `M ∈ D(O)` this file constructs the evaluation
`RSheafHom(L, M) ⊗ᴸ K ⟶ RSheafHom(RSheafHom(K, L), M)`. It is natural in all three objects, and on
suitable complexes it is the evaluation of the complexes `SheafHom`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedSheafHomEvaluation`: the evaluation.

## Main results

* `AlgebraicGeometry.RingedSite.derivedSheafHomEvaluation_natural`: the naturality.
* `AlgebraicGeometry.RingedSite.derivedSheafHomEvaluation_model`: the evaluation in terms of
  complexes.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf.{u, u, u} X.O))]
  (T : DCAG.SheafOfModules.DerivedTensorProduct.{u, u, u, d} X)

/-! ### The evaluation for complexes -/

section Complexes

variable {K K' L L' M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The composite
`SheafHom(L, M) ⊗ᴸ K ⟶ Tot(SheafHom(L, M) ⊗ K) ⟶ SheafHom(SheafHom(K, L), M)`. -/
def homComplexDerivedEvaluation (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    (T.tensor.obj (DerivedCategory.Q.obj (sheafHomComplex X L M).obj)).obj
        (DerivedCategory.Q.obj K) ⟶
      DerivedCategory.Q.obj (sheafHomComplex X (sheafHomComplex X K L).obj M).obj :=
  T.toTensor (sheafHomComplex X L M).obj K ≫
    DerivedCategory.Q.map
      ((tensorTotalIsoTensorComplex X (sheafHomComplex X L M).obj K).inv ≫ evaluationMap X K L M)

/-- `homComplexDerivedEvaluation` is natural in all three complexes. -/
theorem homComplexDerivedEvaluation_natural (k : K ⟶ K') (l : L' ⟶ L) (m : M ⟶ M') :
    derivedTensorMap X T (DerivedCategory.Q.map (homMap X l m)) (DerivedCategory.Q.map k) ≫
        homComplexDerivedEvaluation X T K' L' M' =
      homComplexDerivedEvaluation X T K L M ≫
        DerivedCategory.Q.map (homMap X (homMap X k l) m) := by
  have h : homComplexDerivedEvaluation X T K L M ≫
        DerivedCategory.Q.map (homMap X (homMap X k l) m) =
      T.toTensor _ _ ≫ DerivedCategory.Q.map ((tensorTotalIsoTensorComplex X
        (sheafHomComplex X L M).obj K).inv ≫ evaluationMap X K L M ≫
          homMap X (homMap X k l) m) :=
    (Category.assoc _ _ _).trans (congrArg (T.toTensor _ _ ≫ ·)
      ((DerivedCategory.Q.map_comp _ _).symm.trans
        (congrArg DerivedCategory.Q.map (Category.assoc _ _ _))))
  rw [h, homComplexDerivedEvaluation, derivedTensorMap_comp_toTensor, evaluationMap_natural]

variable (Hd : DerivedInternalHom.{u, d} X)

/-- For `L` and `M` K-injective, the evaluation
`RSheafHom(L, M) ⊗ᴸ K ⟶ RSheafHom(RSheafHom(K, L), M)` that `homComplexDerivedEvaluation`
gives. -/
def derivedEvaluationOnKInjectiveModel
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [L.IsKInjective] [M.IsKInjective] :
    (T.tensor.obj ((Hd.hom.obj (op (DerivedCategory.Q.obj L))).obj
          (DerivedCategory.Q.obj M))).obj (DerivedCategory.Q.obj K) ⟶
      (Hd.hom.obj (op ((Hd.hom.obj (op (DerivedCategory.Q.obj K))).obj
        (DerivedCategory.Q.obj L)))).obj (DerivedCategory.Q.obj M) :=
  derivedTensorMap X T (Hd.homComparison L M).hom (𝟙 (DerivedCategory.Q.obj K)) ≫
    homComplexDerivedEvaluation X T K L M ≫
    (Hd.homComparison (sheafHomComplex X K L).obj M).inv ≫
    derivedSheafHomMap X Hd (Hd.homComparison K L).hom (𝟙 (DerivedCategory.Q.obj M))

/-- `derivedEvaluationOnKInjectiveModel` is natural in all three complexes. -/
theorem derivedEvaluationOnKInjectiveModel_natural (k : K ⟶ K') (l : L' ⟶ L) (m : M ⟶ M')
    [L.IsKInjective] [L'.IsKInjective] [M.IsKInjective] [M'.IsKInjective] :
    derivedTensorMap X T (derivedSheafHomMap X Hd (DerivedCategory.Q.map l)
            (DerivedCategory.Q.map m)) (DerivedCategory.Q.map k) ≫
        derivedEvaluationOnKInjectiveModel X T Hd K' L' M' =
      derivedEvaluationOnKInjectiveModel X T Hd K L M ≫
        derivedSheafHomMap X Hd (derivedSheafHomMap X Hd (DerivedCategory.Q.map k)
          (DerivedCategory.Q.map l)) (DerivedCategory.Q.map m) := by
  have h₁ : derivedTensorMap X T (derivedSheafHomMap X Hd (DerivedCategory.Q.map l)
            (DerivedCategory.Q.map m)) (DerivedCategory.Q.map k) ≫
        derivedTensorMap X T (Hd.homComparison L' M').hom (𝟙 (DerivedCategory.Q.obj K')) =
      derivedTensorMap X T (Hd.homComparison L M).hom (𝟙 (DerivedCategory.Q.obj K)) ≫
        derivedTensorMap X T (DerivedCategory.Q.map (homMap X l m))
          (DerivedCategory.Q.map k) := by
    rw [derivedTensorMap_comp, derivedTensorMap_comp, derivedSheafHomMap_homComparison,
      Category.comp_id, Category.id_comp]
  have h₂ : DerivedCategory.Q.map (homMap X (homMap X k l) m) ≫
        (Hd.homComparison (sheafHomComplex X K' L').obj M').inv =
      (Hd.homComparison (sheafHomComplex X K L).obj M).inv ≫
        derivedSheafHomMap X Hd (DerivedCategory.Q.map (homMap X k l))
          (DerivedCategory.Q.map m) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, derivedSheafHomMap_homComparison]
  have h₃ : derivedSheafHomMap X Hd (DerivedCategory.Q.map (homMap X k l))
            (DerivedCategory.Q.map m) ≫
        derivedSheafHomMap X Hd (Hd.homComparison K' L').hom (𝟙 (DerivedCategory.Q.obj M')) =
      derivedSheafHomMap X Hd (Hd.homComparison K L).hom (𝟙 (DerivedCategory.Q.obj M)) ≫
        derivedSheafHomMap X Hd (derivedSheafHomMap X Hd (DerivedCategory.Q.map k)
          (DerivedCategory.Q.map l)) (DerivedCategory.Q.map m) := by
    rw [derivedSheafHomMap_comp, derivedSheafHomMap_comp, derivedSheafHomMap_homComparison,
      Category.id_comp, Category.comp_id]
  simp only [derivedEvaluationOnKInjectiveModel, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% homComplexDerivedEvaluation_natural X T k l m,
    reassoc_of% h₂, h₃]

end Complexes

/-! ### The evaluation in the derived category -/

variable (Hd : DerivedInternalHom.{u, d} X)

/-- The evaluation `RSheafHom(L, M) ⊗ᴸ K ⟶ RSheafHom(RSheafHom(K, L), M)` for
`K`, `L`, `M ∈ D(O)`. -/
def derivedSheafHomEvaluation
    (K L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (T.tensor.obj ((Hd.hom.obj (op L)).obj M)).obj K ⟶
      (Hd.hom.obj (op ((Hd.hom.obj (op K)).obj L))).obj M :=
  derivedTensorMap X T
      (derivedSheafHomMap X Hd (kInjectiveModelIso X L).hom (kInjectiveModelIso X M).inv)
      (kInjectiveModelIso X K).inv ≫
    derivedEvaluationOnKInjectiveModel X T Hd (kInjectiveModel X K)
      (kInjectiveModel X L) (kInjectiveModel X M) ≫
    derivedSheafHomMap X Hd
      (derivedSheafHomMap X Hd (kInjectiveModelIso X K).hom (kInjectiveModelIso X L).inv)
      (kInjectiveModelIso X M).hom

/-- The evaluation computed with complexes `A`, `B`, `C` that represent `K`, `L`, `M`, is natural in
all three objects. -/
private theorem derivedEvaluationOnKInjectiveModel_conj_natural
    {A A' B B' C C' :
      CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [A'.IsKInjective] [B.IsKInjective] [B'.IsKInjective] [C.IsKInjective] [C'.IsKInjective]
    {K K' L L' M M' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (eK : DerivedCategory.Q.obj A ≅ K) (eK' : DerivedCategory.Q.obj A' ≅ K')
    (eL : DerivedCategory.Q.obj B ≅ L) (eL' : DerivedCategory.Q.obj B' ≅ L')
    (eM : DerivedCategory.Q.obj C ≅ M) (eM' : DerivedCategory.Q.obj C' ≅ M')
    (k : K ⟶ K') (l : L' ⟶ L) (m : M ⟶ M') :
    derivedTensorMap X T (derivedSheafHomMap X Hd l m) k ≫
        derivedTensorMap X T (derivedSheafHomMap X Hd eL'.hom eM'.inv) eK'.inv ≫
        derivedEvaluationOnKInjectiveModel X T Hd A' B' C' ≫
        derivedSheafHomMap X Hd (derivedSheafHomMap X Hd eK'.hom eL'.inv) eM'.hom =
      (derivedTensorMap X T (derivedSheafHomMap X Hd eL.hom eM.inv) eK.inv ≫
        derivedEvaluationOnKInjectiveModel X T Hd A B C ≫
        derivedSheafHomMap X Hd (derivedSheafHomMap X Hd eK.hom eL.inv) eM.hom) ≫
          derivedSheafHomMap X Hd (derivedSheafHomMap X Hd k l) m := by
  obtain ⟨κ, hκ⟩ := exists_Q_map_eq_of_isKInjective X (eK.hom ≫ k ≫ eK'.inv)
  obtain ⟨μ, hμ⟩ := exists_Q_map_eq_of_isKInjective X (eL'.hom ≫ l ≫ eL.inv)
  obtain ⟨ν, hν⟩ := exists_Q_map_eq_of_isKInjective X (eM.hom ≫ m ≫ eM'.inv)
  have h₁ : derivedTensorMap X T (derivedSheafHomMap X Hd l m) k ≫
        derivedTensorMap X T (derivedSheafHomMap X Hd eL'.hom eM'.inv) eK'.inv =
      derivedTensorMap X T (derivedSheafHomMap X Hd eL.hom eM.inv) eK.inv ≫
        derivedTensorMap X T (derivedSheafHomMap X Hd (DerivedCategory.Q.map μ)
          (DerivedCategory.Q.map ν)) (DerivedCategory.Q.map κ) := by
    simp [derivedTensorMap_comp, derivedSheafHomMap_comp, hκ, hμ, hν]
  have h₂ : derivedSheafHomMap X Hd (derivedSheafHomMap X Hd (DerivedCategory.Q.map κ)
          (DerivedCategory.Q.map μ)) (DerivedCategory.Q.map ν) ≫
        derivedSheafHomMap X Hd (derivedSheafHomMap X Hd eK'.hom eL'.inv) eM'.hom =
      derivedSheafHomMap X Hd (derivedSheafHomMap X Hd eK.hom eL.inv) eM.hom ≫
        derivedSheafHomMap X Hd (derivedSheafHomMap X Hd k l) m := by
    simp [derivedSheafHomMap_comp, hκ, hμ, hν]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% derivedEvaluationOnKInjectiveModel_natural X T Hd κ μ ν, h₂]

/-- For `B` and `C` K-injective, the evaluation of derived internal Homs is
`derivedEvaluationOnKInjectiveModel`. -/
theorem derivedSheafHomEvaluation_eq_onKInjectiveModel
    (A B C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [B.IsKInjective] [C.IsKInjective] :
    derivedSheafHomEvaluation X T Hd (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)
        (DerivedCategory.Q.obj C) =
      derivedEvaluationOnKInjectiveModel X T Hd A B C := by
  have h := derivedEvaluationOnKInjectiveModel_conj_natural X T Hd (Iso.refl _)
    (kInjectiveModelIso X (DerivedCategory.Q.obj A)) (Iso.refl _)
    (kInjectiveModelIso X (DerivedCategory.Q.obj B)) (Iso.refl _)
    (kInjectiveModelIso X (DerivedCategory.Q.obj C)) (𝟙 _) (𝟙 _) (𝟙 _)
  simp only [Iso.refl_hom, Iso.refl_inv, derivedSheafHomMap_id, derivedTensorMap_id,
    Category.id_comp, Category.comp_id] at h
  exact h

/-- The evaluation of derived internal Homs is natural in all three objects. -/
theorem derivedSheafHomEvaluation_natural
    {K K' L L' M M' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (k : K ⟶ K') (l : L' ⟶ L) (m : M ⟶ M') :
    derivedTensorMap X T (derivedSheafHomMap X Hd l m) k ≫
        derivedSheafHomEvaluation X T Hd K' L' M' =
      derivedSheafHomEvaluation X T Hd K L M ≫
        derivedSheafHomMap X Hd (derivedSheafHomMap X Hd k l) m :=
  derivedEvaluationOnKInjectiveModel_conj_natural X T Hd _ _ _ _ _ _ k l m

/-! ### K-flat complexes -/

/-- For `B` and `C` K-injective, the isomorphism
`RSheafHom(RSheafHom(A, B), C) ≅ SheafHom(SheafHom(A, B), C)`. -/
def derivedEvaluationTargetComparison
    (A B C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [B.IsKInjective] [C.IsKInjective] :
    (Hd.hom.obj (op ((Hd.hom.obj (op (DerivedCategory.Q.obj A))).obj
          (DerivedCategory.Q.obj B)))).obj (DerivedCategory.Q.obj C) ≅
      DerivedCategory.Q.obj (sheafHomComplex X (sheafHomComplex X A B).obj C).obj :=
  (Hd.hom.mapIso (Hd.homComparison A B).symm.op).app (DerivedCategory.Q.obj C) ≪≫
    Hd.homComparison (sheafHomComplex X A B).obj C

/-- The isomorphism `derivedEvaluationTargetComparison` is the composite
`RSheafHom(RSheafHom(A, B), C) ≅ RSheafHom(SheafHom(A, B), C) ≅ SheafHom(SheafHom(A, B), C)`. -/
lemma derivedEvaluationTargetComparison_hom
    (A B C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [B.IsKInjective] [C.IsKInjective] :
    (derivedEvaluationTargetComparison X Hd A B C).hom =
      derivedSheafHomMap X Hd (Hd.homComparison A B).inv (𝟙 (DerivedCategory.Q.obj C)) ≫
        (Hd.homComparison (sheafHomComplex X A B).obj C).hom := by
  simp [derivedEvaluationTargetComparison, derivedSheafHomMap]

/-- For `A` K-flat and `B` and `C` K-injective, the evaluation of derived internal Homs is the class
of the evaluation `Tot(SheafHom(B, C) ⊗ A) ⟶ SheafHom(SheafHom(A, B), C)`. -/
theorem derivedSheafHomEvaluation_model
    (A B C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) [B.IsKInjective] [C.IsKInjective] :
    derivedSheafHomEvaluation X T Hd (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)
          (DerivedCategory.Q.obj C) ≫
        (derivedEvaluationTargetComparison X Hd A B C).hom =
      (derivedEvaluationSourceComparison X T Hd A B C hA).hom ≫
        DerivedCategory.Q.map (evaluationMap X A B C) := by
  have h : derivedSheafHomMap X Hd (Hd.homComparison A B).hom (𝟙 (DerivedCategory.Q.obj C)) ≫
      derivedSheafHomMap X Hd (Hd.homComparison A B).inv (𝟙 (DerivedCategory.Q.obj C)) = 𝟙 _ := by
    simp [derivedSheafHomMap_comp]
  rw [derivedSheafHomEvaluation_eq_onKInjectiveModel,
    derivedEvaluationTargetComparison_hom, derivedEvaluationSourceComparison_hom]
  simp only [derivedEvaluationOnKInjectiveModel, homComplexDerivedEvaluation, Category.assoc]
  rw [reassoc_of% h]
  simp only [Iso.inv_hom_id, Category.comp_id, CategoryTheory.Functor.map_comp]

end AlgebraicGeometry.RingedSite

end
