/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedComposition.lean,
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCompositionConstruction.lean and
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedEvaluation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.Existence
public import Preliminaries.CohomologyOnSites.InternalHom.CompositionFunctoriality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomModels
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparison
import Preliminaries.Tags.StacksAttribute

/-!
# The composition of derived internal Homs

Let `(C, O)` be a ringed site. For `K`, `L`, `M ∈ D(O)` this file constructs the composition
`RSheafHom(L, M) ⊗ᴸ RSheafHom(K, L) ⟶ RSheafHom(K, M)`. It is natural in `K` and `M` and dinatural
in `L`, and on suitable complexes it is the composition of the complexes `SheafHom`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedSheafHomMap`,
  `AlgebraicGeometry.RingedSite.derivedTensorMap`: the morphisms `RSheafHom(a, b)` and `a ⊗ᴸ b`.
* `AlgebraicGeometry.RingedSite.derivedSheafHomComposition`: the composition.
* `AlgebraicGeometry.RingedSite.derivedEvaluationSourceComparison`: the isomorphism
  `RSheafHom(B, C) ⊗ᴸ A ≅ Tot(SheafHom(B, C) ⊗ A)` for `A` K-flat and `C` K-injective.

## Main results

* `AlgebraicGeometry.RingedSite.derivedSheafHomComposition_natural`: the naturality in all three
  objects.
* `AlgebraicGeometry.RingedSite.derivedSheafHomComposition_eq_onKInjectiveModel`,
  `AlgebraicGeometry.RingedSite.derivedSheafHomComposition_kFlatModel`: the composition in terms of
  complexes.

## References

* [Stacks Project, Tag 0A98](https://stacks.math.columbia.edu/tag/0A98)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

universe u d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf.{u, u, u} X.O))]

/-! ### The morphisms `RSheafHom(a, b)` -/

section SheafHom

variable (Hd : DerivedInternalHom.{u, d} X)
  {A A' A'' B B' B'' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}

/-- The morphism `RSheafHom(a, b) : RSheafHom(A, B) ⟶ RSheafHom(A', B')` for `a : A' ⟶ A` and
`b : B ⟶ B'`. -/
def derivedSheafHomMap (a : A' ⟶ A) (b : B ⟶ B') :
    (Hd.hom.obj (op A)).obj B ⟶ (Hd.hom.obj (op A')).obj B' :=
  (Hd.hom.map a.op).app B ≫ (Hd.hom.obj (op A')).map b

/-- The morphism `RSheafHom(1, 1)` is the identity. -/
@[simp]
lemma derivedSheafHomMap_id (A B : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    derivedSheafHomMap X Hd (𝟙 A) (𝟙 B) = 𝟙 ((Hd.hom.obj (op A)).obj B) := by
  simp [derivedSheafHomMap]

/-- The composite of `RSheafHom(a, b)` and `RSheafHom(a', b')` is
`RSheafHom(a ∘ a', b' ∘ b)`. -/
lemma derivedSheafHomMap_comp (a : A' ⟶ A) (b : B ⟶ B') (a' : A'' ⟶ A') (b' : B' ⟶ B'') :
    derivedSheafHomMap X Hd a b ≫ derivedSheafHomMap X Hd a' b' =
      derivedSheafHomMap X Hd (a' ≫ a) (b ≫ b') := by
  simp [derivedSheafHomMap, op_comp, Functor.map_comp, NatTrans.comp_app,
    NatTrans.naturality_assoc]

/-- The morphism `RSheafHom(1, b)` is the value at `b` of the functor `RSheafHom(A, -)`. -/
lemma derivedSheafHomMap_id_left (A : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (b : B ⟶ B') :
    derivedSheafHomMap X Hd (𝟙 A) b = (Hd.hom.obj (op A)).map b := by
  simp [derivedSheafHomMap]

/-- The morphism `RSheafHom(a, 1)` is the value at `a` of the functor `RSheafHom(-, B)`. -/
lemma derivedSheafHomMap_id_right (a : A' ⟶ A)
    (B : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    derivedSheafHomMap X Hd a (𝟙 B) = (Hd.hom.map a.op).app B := by
  simp [derivedSheafHomMap]

/-- For `M` and `M'` K-injective the morphism `RSheafHom(k, m)` is the class of
`SheafHom(k, m)`. -/
lemma derivedSheafHomMap_homComparison
    {K K' M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (k : K' ⟶ K) (m : M ⟶ M') [M.IsKInjective] [M'.IsKInjective] :
    derivedSheafHomMap X Hd (DerivedCategory.Q.map k) (DerivedCategory.Q.map m) ≫
        (Hd.homComparison K' M').hom =
      (Hd.homComparison K M).hom ≫ DerivedCategory.Q.map (homMap X k m) :=
  (Category.assoc _ _ _).trans (Hd.homComparison_natural k m)

end SheafHom

/-! ### The morphisms `a ⊗ᴸ b` -/

section Tensor

variable [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (T : DCAG.SheafOfModules.DerivedTensorProduct.{u, u, u, d} X)

section Maps

variable {A A' A'' B B' B'' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}

/-- The morphism `a ⊗ᴸ b : A ⊗ᴸ B ⟶ A' ⊗ᴸ B'`. -/
def derivedTensorMap (a : A ⟶ A') (b : B ⟶ B') :
    (T.tensor.obj A).obj B ⟶ (T.tensor.obj A').obj B' :=
  (T.tensor.map a).app B ≫ (T.tensor.obj A').map b

/-- The morphism `1 ⊗ᴸ 1` is the identity. -/
@[simp]
lemma derivedTensorMap_id (A B : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    derivedTensorMap X T (𝟙 A) (𝟙 B) = 𝟙 ((T.tensor.obj A).obj B) := by
  simp [derivedTensorMap]

/-- The composite of `a ⊗ᴸ b` and `a' ⊗ᴸ b'` is `(a' ∘ a) ⊗ᴸ (b' ∘ b)`. -/
@[reassoc]
lemma derivedTensorMap_comp (a : A ⟶ A') (b : B ⟶ B') (a' : A' ⟶ A'') (b' : B' ⟶ B'') :
    derivedTensorMap X T a b ≫ derivedTensorMap X T a' b' =
      derivedTensorMap X T (a ≫ a') (b ≫ b') := by
  simp [derivedTensorMap, Functor.map_comp, NatTrans.comp_app, NatTrans.naturality_assoc]

/-- The composite of `a ⊗ᴸ b` and `a' ⊗ᴸ 1` is `(a' ∘ a) ⊗ᴸ b`. -/
@[reassoc]
lemma derivedTensorMap_comp_left (a : A ⟶ A') (b : B ⟶ B') (a' : A' ⟶ A'') :
    derivedTensorMap X T a b ≫ derivedTensorMap X T a' (𝟙 B') =
      derivedTensorMap X T (a ≫ a') b := by
  rw [derivedTensorMap_comp, Category.comp_id]

/-- The composite of `a ⊗ᴸ b` and `1 ⊗ᴸ b'` is `a ⊗ᴸ (b' ∘ b)`. -/
lemma derivedTensorMap_comp_right (a : A ⟶ A') (b : B ⟶ B') (b' : B' ⟶ B'') :
    derivedTensorMap X T a b ≫ derivedTensorMap X T (𝟙 A') b' =
      derivedTensorMap X T a (b ≫ b') := by
  rw [derivedTensorMap_comp, Category.comp_id]

/-- The morphism `1 ⊗ᴸ b` is the value at `b` of the functor `A ⊗ᴸ -`. -/
lemma derivedTensorMap_id_left (A : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (b : B ⟶ B') :
    derivedTensorMap X T (𝟙 A) b = (T.tensor.obj A).map b := by
  simp [derivedTensorMap]

/-- The morphism `a ⊗ᴸ 1` is the value at `a` of the functor `- ⊗ᴸ B`. -/
lemma derivedTensorMap_id_right (a : A ⟶ A')
    (B : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    derivedTensorMap X T a (𝟙 B) = (T.tensor.map a).app B := by
  simp [derivedTensorMap]

end Maps

/-- The morphism `A ⊗ᴸ B ⟶ Tot(A ⊗ B)` is natural in the complexes `A` and `B`; here it is
followed by a morphism `w` from the total complex. -/
theorem derivedTensorMap_comp_toTensor
    {A A' B B' Z : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (f : A ⟶ A') (g : B ⟶ B') (w : tensorTotal X A' B' ⟶ Z) :
    derivedTensorMap X T (DerivedCategory.Q.map f) (DerivedCategory.Q.map g) ≫
        T.toTensor A' B' ≫ DerivedCategory.Q.map ((tensorTotalIsoTensorComplex X A' B').inv ≫ w) =
      T.toTensor A B ≫ DerivedCategory.Q.map
        ((tensorTotalIsoTensorComplex X A B).inv ≫ tensorTotalMap X f g ≫ w) := by
  have h : HomologicalComplex.mapBifunctorMap f g (sheafTensor X.O) (ComplexShape.up ℤ) ≫
        ((tensorTotalIsoTensorComplex X A' B').inv ≫ w) =
      (tensorTotalIsoTensorComplex X A B).inv ≫ tensorTotalMap X f g ≫ w :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ w) (tensorTotalIsoTensorComplex_naturality X f g)).symm.trans
        (Category.assoc _ _ _))
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((Category.assoc _ _ _).trans (T.toTensor_naturality f g)))).trans
      ((Category.assoc _ _ _).trans (congrArg (T.toTensor A B ≫ ·) ?_))
  exact (DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map h)

/-! ### The composition for complexes -/

section Complexes

variable {K K' L L' M M' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- The composite
`SheafHom(L, M) ⊗ᴸ SheafHom(K, L) ⟶ Tot(SheafHom(L, M) ⊗ SheafHom(K, L)) ⟶ SheafHom(K, M)`. -/
def homComplexDerivedComposition
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    (T.tensor.obj (DerivedCategory.Q.obj (sheafHomComplex X L M).obj)).obj
        (DerivedCategory.Q.obj (sheafHomComplex X K L).obj) ⟶
      DerivedCategory.Q.obj (sheafHomComplex X K M).obj :=
  T.toTensor (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj ≫
    DerivedCategory.Q.map
      ((tensorTotalIsoTensorComplex X (sheafHomComplex X L M).obj
          (sheafHomComplex X K L).obj).inv ≫ compositionMap X K L M)

/-- `homComplexDerivedComposition` is natural in `K` and `M` and dinatural in `L`. -/
theorem homComplexDerivedComposition_natural (k : K' ⟶ K) (l : L ⟶ L') (m : M ⟶ M') :
    derivedTensorMap X T (DerivedCategory.Q.map (homMap X (𝟙 L') m))
          (DerivedCategory.Q.map (homMap X k l)) ≫
        homComplexDerivedComposition X T K' L' M' =
      derivedTensorMap X T (DerivedCategory.Q.map (homMap X l (𝟙 M)))
          (DerivedCategory.Q.map (𝟙 (sheafHomComplex X K L).obj)) ≫
        homComplexDerivedComposition X T K L M ≫
          DerivedCategory.Q.map (homMap X k m) := by
  have h : homComplexDerivedComposition X T K L M ≫ DerivedCategory.Q.map (homMap X k m) =
      T.toTensor _ _ ≫ DerivedCategory.Q.map ((tensorTotalIsoTensorComplex X
        (sheafHomComplex X L M).obj (sheafHomComplex X K L).obj).inv ≫
          compositionMap X K L M ≫ homMap X k m) :=
    (Category.assoc _ _ _).trans (congrArg (T.toTensor _ _ ≫ ·)
      ((DerivedCategory.Q.map_comp _ _).symm.trans
        (congrArg DerivedCategory.Q.map (Category.assoc _ _ _))))
  rw [h, derivedTensorMap_comp_toTensor, homComplexDerivedComposition,
    derivedTensorMap_comp_toTensor, compositionMap_natural]

variable (Hd : DerivedInternalHom.{u, d} X)

/-- For `L` and `M` K-injective, the composition
`RSheafHom(L, M) ⊗ᴸ RSheafHom(K, L) ⟶ RSheafHom(K, M)` that `homComplexDerivedComposition`
gives. -/
def derivedCompositionOnKInjectiveModel
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [L.IsKInjective] [M.IsKInjective] :
    (T.tensor.obj ((Hd.hom.obj (op (DerivedCategory.Q.obj L))).obj
          (DerivedCategory.Q.obj M))).obj
        ((Hd.hom.obj (op (DerivedCategory.Q.obj K))).obj (DerivedCategory.Q.obj L)) ⟶
      (Hd.hom.obj (op (DerivedCategory.Q.obj K))).obj (DerivedCategory.Q.obj M) :=
  derivedTensorMap X T (Hd.homComparison L M).hom (Hd.homComparison K L).hom ≫
    homComplexDerivedComposition X T K L M ≫ (Hd.homComparison K M).inv

/-- `derivedCompositionOnKInjectiveModel` is natural in `K` and `M` and dinatural in `L`. -/
theorem derivedCompositionOnKInjectiveModel_natural (k : K' ⟶ K) (l : L ⟶ L') (m : M ⟶ M')
    [L.IsKInjective] [L'.IsKInjective] [M.IsKInjective] [M'.IsKInjective] :
    derivedTensorMap X T
          (derivedSheafHomMap X Hd (𝟙 (DerivedCategory.Q.obj L')) (DerivedCategory.Q.map m))
          (derivedSheafHomMap X Hd (DerivedCategory.Q.map k) (DerivedCategory.Q.map l)) ≫
        derivedCompositionOnKInjectiveModel X T Hd K' L' M' =
      derivedTensorMap X T
          (derivedSheafHomMap X Hd (DerivedCategory.Q.map l) (𝟙 (DerivedCategory.Q.obj M)))
          (𝟙 ((Hd.hom.obj (op (DerivedCategory.Q.obj K))).obj (DerivedCategory.Q.obj L))) ≫
        derivedCompositionOnKInjectiveModel X T Hd K L M ≫
          derivedSheafHomMap X Hd (DerivedCategory.Q.map k) (DerivedCategory.Q.map m) := by
  have h₁ := derivedSheafHomMap_homComparison X Hd (𝟙 L') m
  have h₂ := derivedSheafHomMap_homComparison X Hd k l
  have h₃ := derivedSheafHomMap_homComparison X Hd l (𝟙 M)
  have h₄ : (Hd.homComparison K M).inv ≫
        derivedSheafHomMap X Hd (DerivedCategory.Q.map k) (DerivedCategory.Q.map m) =
      DerivedCategory.Q.map (homMap X k m) ≫ (Hd.homComparison K' M').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, derivedSheafHomMap_homComparison]
  rw [CategoryTheory.Functor.map_id] at h₁ h₃
  have h₅ := homComplexDerivedComposition_natural X T k l m
  rw [CategoryTheory.Functor.map_id] at h₅
  simp only [derivedCompositionOnKInjectiveModel, Category.assoc]
  rw [derivedTensorMap_comp_assoc, h₁, h₂, ← derivedTensorMap_comp_assoc, reassoc_of% h₅,
    h₄, derivedTensorMap_comp_assoc, Category.comp_id, ← h₃, derivedTensorMap_comp_assoc,
    Category.id_comp]

end Complexes

/-! ### The composition in the derived category -/

section Objects

variable (Hd : DerivedInternalHom.{u, d} X)

/-- The composition `RSheafHom(L, M) ⊗ᴸ RSheafHom(K, L) ⟶ RSheafHom(K, M)` for
`K`, `L`, `M ∈ D(O)`. -/
@[stacks 0A98]
def derivedSheafHomComposition
    (K L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (T.tensor.obj ((Hd.hom.obj (op L)).obj M)).obj ((Hd.hom.obj (op K)).obj L) ⟶
      (Hd.hom.obj (op K)).obj M :=
  derivedTensorMap X T
      (derivedSheafHomMap X Hd (kInjectiveModelIso X L).hom (kInjectiveModelIso X M).inv)
      (derivedSheafHomMap X Hd (kInjectiveModelIso X K).hom
        (kInjectiveModelIso X L).inv) ≫
    derivedCompositionOnKInjectiveModel X T Hd (kInjectiveModel X K)
      (kInjectiveModel X L) (kInjectiveModel X M) ≫
    derivedSheafHomMap X Hd (kInjectiveModelIso X K).inv (kInjectiveModelIso X M).hom

/-- The composition computed with complexes `A`, `B`, `C` that represent `K`, `L`, `M`, is natural
in `K` and `M` and dinatural in `L`. -/
private theorem derivedCompositionOnKInjectiveModel_conj_natural
    {A A' B B' C C' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [A.IsKInjective] [B.IsKInjective] [B'.IsKInjective] [C.IsKInjective] [C'.IsKInjective]
    {K K' L L' M M' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (eK : DerivedCategory.Q.obj A ≅ K) (eK' : DerivedCategory.Q.obj A' ≅ K')
    (eL : DerivedCategory.Q.obj B ≅ L) (eL' : DerivedCategory.Q.obj B' ≅ L')
    (eM : DerivedCategory.Q.obj C ≅ M) (eM' : DerivedCategory.Q.obj C' ≅ M')
    (k : K' ⟶ K) (l : L ⟶ L') (m : M ⟶ M') :
    derivedTensorMap X T (derivedSheafHomMap X Hd (𝟙 L') m) (derivedSheafHomMap X Hd k l) ≫
        derivedTensorMap X T (derivedSheafHomMap X Hd eL'.hom eM'.inv)
          (derivedSheafHomMap X Hd eK'.hom eL'.inv) ≫
        derivedCompositionOnKInjectiveModel X T Hd A' B' C' ≫
        derivedSheafHomMap X Hd eK'.inv eM'.hom =
      derivedTensorMap X T (derivedSheafHomMap X Hd l (𝟙 M)) (𝟙 _) ≫
        (derivedTensorMap X T (derivedSheafHomMap X Hd eL.hom eM.inv)
          (derivedSheafHomMap X Hd eK.hom eL.inv) ≫
        derivedCompositionOnKInjectiveModel X T Hd A B C ≫
        derivedSheafHomMap X Hd eK.inv eM.hom) ≫ derivedSheafHomMap X Hd k m := by
  obtain ⟨κ, hκ⟩ := exists_Q_map_eq_of_isKInjective X (eK'.hom ≫ k ≫ eK.inv)
  obtain ⟨μ, hμ⟩ := exists_Q_map_eq_of_isKInjective X (eL.hom ≫ l ≫ eL'.inv)
  obtain ⟨ν, hν⟩ := exists_Q_map_eq_of_isKInjective X (eM.hom ≫ m ≫ eM'.inv)
  have h₁ : derivedTensorMap X T (derivedSheafHomMap X Hd (𝟙 L') m)
        (derivedSheafHomMap X Hd k l) ≫ derivedTensorMap X T
          (derivedSheafHomMap X Hd eL'.hom eM'.inv) (derivedSheafHomMap X Hd eK'.hom eL'.inv) =
      derivedTensorMap X T (derivedSheafHomMap X Hd eL'.hom eM.inv)
          (derivedSheafHomMap X Hd eK.hom eL.inv) ≫ derivedTensorMap X T
        (derivedSheafHomMap X Hd (𝟙 _) (DerivedCategory.Q.map ν))
        (derivedSheafHomMap X Hd (DerivedCategory.Q.map κ) (DerivedCategory.Q.map μ)) := by
    simp [derivedTensorMap_comp, derivedSheafHomMap_comp, hκ, hμ, hν]
  have h₂ : derivedTensorMap X T (derivedSheafHomMap X Hd eL'.hom eM.inv)
          (derivedSheafHomMap X Hd eK.hom eL.inv) ≫ derivedTensorMap X T
        (derivedSheafHomMap X Hd (DerivedCategory.Q.map μ) (𝟙 _)) (𝟙 _) =
      derivedTensorMap X T (derivedSheafHomMap X Hd l (𝟙 M)) (𝟙 _) ≫
        derivedTensorMap X T (derivedSheafHomMap X Hd eL.hom eM.inv)
          (derivedSheafHomMap X Hd eK.hom eL.inv) := by
    simp [derivedTensorMap_comp, derivedSheafHomMap_comp, hμ]
  have h₃ : derivedSheafHomMap X Hd (DerivedCategory.Q.map κ) (DerivedCategory.Q.map ν) ≫
        derivedSheafHomMap X Hd eK'.inv eM'.hom =
      derivedSheafHomMap X Hd eK.inv eM.hom ≫ derivedSheafHomMap X Hd k m := by
    simp [derivedSheafHomMap_comp, hκ, hν]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% derivedCompositionOnKInjectiveModel_natural X T Hd κ μ ν,
    reassoc_of% h₂, h₃]

variable {K K' L L' M M' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}

/-- The composition of derived internal Homs is natural in `K` and `M` and dinatural in `L`. -/
@[stacks 0A98 "functoriality"]
theorem derivedSheafHomComposition_natural (k : K' ⟶ K) (l : L ⟶ L') (m : M ⟶ M') :
    derivedTensorMap X T (derivedSheafHomMap X Hd (𝟙 L') m) (derivedSheafHomMap X Hd k l) ≫
        derivedSheafHomComposition X T Hd K' L' M' =
      derivedTensorMap X T (derivedSheafHomMap X Hd l (𝟙 M)) (𝟙 _) ≫
        derivedSheafHomComposition X T Hd K L M ≫ derivedSheafHomMap X Hd k m :=
  derivedCompositionOnKInjectiveModel_conj_natural X T Hd _ _ _ _ _ _ k l m

/-- The composition of derived internal Homs is natural in `K`. -/
theorem derivedSheafHomComposition_natural_source (k : K' ⟶ K)
    (L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    derivedSheafHomComposition X T Hd K L M ≫ derivedSheafHomMap X Hd k (𝟙 M) =
      derivedTensorMap X T (𝟙 ((Hd.hom.obj (op L)).obj M)) (derivedSheafHomMap X Hd k (𝟙 L)) ≫
        derivedSheafHomComposition X T Hd K' L M := by
  simpa using (derivedSheafHomComposition_natural X T Hd k (𝟙 L) (𝟙 M)).symm

/-- The composition of derived internal Homs is natural in `M`. -/
theorem derivedSheafHomComposition_natural_target
    (K L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) (m : M ⟶ M') :
    derivedSheafHomComposition X T Hd K L M ≫ derivedSheafHomMap X Hd (𝟙 K) m =
      derivedTensorMap X T (derivedSheafHomMap X Hd (𝟙 L) m) (𝟙 ((Hd.hom.obj (op K)).obj L)) ≫
        derivedSheafHomComposition X T Hd K L M' := by
  simpa using (derivedSheafHomComposition_natural X T Hd (𝟙 K) (𝟙 L) m).symm

/-- The composition of derived internal Homs is dinatural in `L`. -/
theorem derivedSheafHomComposition_dinatural_middle
    (K : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) (l : L ⟶ L')
    (M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    derivedTensorMap X T (𝟙 ((Hd.hom.obj (op L')).obj M)) (derivedSheafHomMap X Hd (𝟙 K) l) ≫
        derivedSheafHomComposition X T Hd K L' M =
      derivedTensorMap X T (derivedSheafHomMap X Hd l (𝟙 M)) (𝟙 ((Hd.hom.obj (op K)).obj L)) ≫
        derivedSheafHomComposition X T Hd K L M := by
  simpa using derivedSheafHomComposition_natural X T Hd (𝟙 K) l (𝟙 M)

/-- For `L` and `M` K-injective, the composition of derived internal Homs is
`derivedCompositionOnKInjectiveModel`. -/
theorem derivedSheafHomComposition_eq_onKInjectiveModel
    (K L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [L.IsKInjective] [M.IsKInjective] :
    derivedSheafHomComposition X T Hd (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
        (DerivedCategory.Q.obj M) =
      derivedCompositionOnKInjectiveModel X T Hd K L M := by
  have h := derivedCompositionOnKInjectiveModel_conj_natural X T Hd
    (kInjectiveModelIso X (DerivedCategory.Q.obj K)) (Iso.refl _)
    (kInjectiveModelIso X (DerivedCategory.Q.obj L)) (Iso.refl _)
    (kInjectiveModelIso X (DerivedCategory.Q.obj M)) (Iso.refl _) (𝟙 _) (𝟙 _) (𝟙 _)
  simp only [Iso.refl_hom, Iso.refl_inv, derivedSheafHomMap_id, derivedTensorMap_id,
    Category.id_comp, Category.comp_id] at h
  exact h.symm

/-! ### K-flat complexes -/

/-- For `A` K-flat and `C` K-injective, the isomorphism
`RSheafHom(B, C) ⊗ᴸ A ≅ Tot(SheafHom(B, C) ⊗ A)`. -/
def derivedEvaluationSourceComparison
    (A B C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) [C.IsKInjective] :
    (T.tensor.obj ((Hd.hom.obj (op (DerivedCategory.Q.obj B))).obj
          (DerivedCategory.Q.obj C))).obj (DerivedCategory.Q.obj A) ≅
      DerivedCategory.Q.obj (tensorTotal X (sheafHomComplex X B C).obj A) :=
  (T.tensor.mapIso (Hd.homComparison B C)).app (DerivedCategory.Q.obj A) ≪≫
    T.comparisonRight (sheafHomComplex X B C).obj A hA ≪≫
    DerivedCategory.Q.mapIso
      (tensorTotalIsoTensorComplex X (sheafHomComplex X B C).obj A).symm

/-- The isomorphism `derivedEvaluationSourceComparison` is the composite
`RSheafHom(B, C) ⊗ᴸ A ≅ SheafHom(B, C) ⊗ᴸ A ⟶ Tot(SheafHom(B, C) ⊗ A)`. -/
lemma derivedEvaluationSourceComparison_hom
    (A B C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) [C.IsKInjective] :
    (derivedEvaluationSourceComparison X T Hd A B C hA).hom =
      derivedTensorMap X T (Hd.homComparison B C).hom (𝟙 (DerivedCategory.Q.obj A)) ≫
        T.toTensor (sheafHomComplex X B C).obj A ≫
          DerivedCategory.Q.map
            (tensorTotalIsoTensorComplex X (sheafHomComplex X B C).obj A).inv := by
  dsimp only [derivedEvaluationSourceComparison, derivedTensorMap, Iso.trans_hom,
    Iso.app_hom, CategoryTheory.Functor.mapIso_hom, Iso.symm_hom]
  rw [← T.toTensor_eq_comparisonRight _ _ hA, CategoryTheory.Functor.map_id, Category.comp_id]

/-- For `J` and `I` K-injective, `H` K-flat and `f : H ⟶ SheafHom(K, J)`, the composite of
`1 ⊗ᴸ f` with the composition of derived internal Homs is the class of the composite of `1 ⊗ f`
with the composition `Tot(SheafHom(J, I) ⊗ SheafHom(K, J)) ⟶ SheafHom(K, I)`. -/
@[stacks 0A98 "the composition in terms of complexes"]
theorem derivedSheafHomComposition_kFlatModel
    (K J I H : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    [J.IsKInjective] [I.IsKInjective]
    (hH : DCAG.SheafOfModules.IsKFlat X.O H)
    (f : H ⟶ (sheafHomComplex X K J).obj) :
    (T.tensor.obj ((Hd.hom.obj (op (DerivedCategory.Q.obj J))).obj
            (DerivedCategory.Q.obj I))).map
          (DerivedCategory.Q.map f ≫ (Hd.homComparison K J).inv) ≫
        derivedSheafHomComposition X T Hd (DerivedCategory.Q.obj K)
          (DerivedCategory.Q.obj J) (DerivedCategory.Q.obj I) ≫
        (Hd.homComparison K I).hom =
      (derivedEvaluationSourceComparison X T Hd H J I hH).hom ≫
        DerivedCategory.Q.map (tensorTotalMap X (𝟙 (sheafHomComplex X J I).obj) f) ≫
        DerivedCategory.Q.map (compositionMap X K J I) := by
  have h₁ : derivedTensorMap X T (𝟙 ((Hd.hom.obj (op (DerivedCategory.Q.obj J))).obj
            (DerivedCategory.Q.obj I)))
          (DerivedCategory.Q.map f ≫ (Hd.homComparison K J).inv) ≫
        derivedTensorMap X T (Hd.homComparison J I).hom (Hd.homComparison K J).hom =
      derivedTensorMap X T (Hd.homComparison J I).hom (𝟙 (DerivedCategory.Q.obj H)) ≫
        derivedTensorMap X T (DerivedCategory.Q.map (𝟙 (sheafHomComplex X J I).obj))
          (DerivedCategory.Q.map f) := by
    simp [derivedTensorMap_comp]
  have h₂ : derivedTensorMap X T (DerivedCategory.Q.map (𝟙 (sheafHomComplex X J I).obj))
          (DerivedCategory.Q.map f) ≫ homComplexDerivedComposition X T K J I = _ :=
    derivedTensorMap_comp_toTensor X T (𝟙 (sheafHomComplex X J I).obj) f (compositionMap X K J I)
  rw [← derivedTensorMap_id_left, derivedSheafHomComposition_eq_onKInjectiveModel,
    derivedEvaluationSourceComparison_hom]
  simp only [derivedCompositionOnKInjectiveModel, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  rw [reassoc_of% h₁, h₂]
  simp only [CategoryTheory.Functor.map_comp]

end Objects

end Tensor

end AlgebraicGeometry.RingedSite

end
