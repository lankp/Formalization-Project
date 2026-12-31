/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedTensorHomDiagonalLeftTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Adjunction.PullbackInternalHomPushforward
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingOnModels
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorMonoidalClosed
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomAdjunction

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorHomDiagonalModels
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeAsTranspose

/-!
# The diagonal morphism of the derived tensor product and the adjunction

Let `X` be a ringed site and `P`, `K`, `M` objects of `D(O)`. The morphism
`P ⊗ᴸ RSheafHom(M, K) ⟶ RSheafHom(M, P ⊗ᴸ K)`, defined by complexes, corresponds under the
tensor-Hom adjunction to `(P ⊗ᴸ RSheafHom(M, K)) ⊗ᴸ M ≅ P ⊗ᴸ (RSheafHom(M, K) ⊗ᴸ M) ⟶ P ⊗ᴸ K`, the
associator followed by the evaluation.

## Main results

* `AlgebraicGeometry.RingedSite.derivedTensorHomDiagonal_eq_leftTensorHomDiagonal`: this statement.

## References

* [Stacks Project, Tag 0BYS](https://stacks.math.columbia.edu/tag/0BYS)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf tensorComplex)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The bijection of the adjunction between `- ⊗ᴸ B` and `RSheafHom(B, -)` is the inverse of
`derivedCurryHomEquiv`. -/
theorem derivedTensorSheafHomAdjunction_homEquiv_apply
    (A B Z : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O)))
    (f : ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj A).obj B ⟶ Z) :
    ((derivedTensorSheafHomAdjunction X B).homEquiv A Z) f =
      (derivedCurryHomEquiv X A B Z).symm f := by
  rw [derivedTensorSheafHomAdjunction]
  exact DFunLike.congr_fun (congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) A) Z) f

/-- Let `σ : Z ⟶ RSheafHom(M, K)` be an isomorphism. If the transpose of `(P ⊗ᴸ σ) ≫ δ` is the
associator followed by the transpose of `σ`, then the transpose of `δ` is the associator followed by
the evaluation. -/
theorem derivedCurryHomEquiv_eq_of_whiskerLeft
    {P M K Z : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (σ : Z ⟶ ((derivedSheafHomBifunctor X).obj (op M)).obj K) [IsIso σ]
    (δ : ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).obj
        (((derivedSheafHomBifunctor X).obj (op M)).obj K) ⟶
      ((derivedSheafHomBifunctor X).obj (op M)).obj
        (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).obj K))
    (h : derivedCurryHomEquiv X _ M _
        (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).map σ ≫ δ) =
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).associatorGeneral P Z M).hom ≫
        ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).map
          (derivedCurryHomEquiv X Z M K σ)) :
    derivedCurryHomEquiv X _ M _ δ =
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).associatorGeneral P
          (((derivedSheafHomBifunctor X).obj (op M)).obj K) M).hom ≫
        ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).map
          (derivedSheafHomCounit X M K) := by
  have h1 := derivedCurryHomEquiv_naturality_source X
    (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).map σ) δ
  have h2 := derivedCurryHomEquiv_apply X Z M K σ
  have h3 :=
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).associatorGeneral_naturality_middle
      P σ M
  rw [h1, h2, CategoryTheory.Functor.map_comp, ← reassoc_of% h3] at h
  exact (cancel_epi _).1 h

/-- Let `F` and `B` be K-flat, `I` K-injective and `s : F ⟶ SheafHom(B, I)`. The transpose of the
class of `s` is `F ⊗ᴸ B ≅ Tot(F ⊗ B) ⟶ I`, where the second map is the transpose of `s`. -/
theorem derivedCurryHomEquiv_Q_map_comp_inv
    {M K : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {F B I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective]
    (hF : DCAG.SheafOfModules.IsKFlat X.O F) (hB : DCAG.SheafOfModules.IsKFlat X.O B)
    (eB : DerivedCategory.Q.obj B ≅ M) (eI : DerivedCategory.Q.obj I ≅ K)
    (s : F ⟶ (sheafHomComplex X B I).obj) :
    derivedCurryHomEquiv X (DerivedCategory.Q.obj F) M K
        (DerivedCategory.Q.map s ≫
          (derivedSheafHomObjectsModelIso X eB eI ≪≫ derivedSheafHomComparison X B I).inv) =
      ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj
          (DerivedCategory.Q.obj F)).map eB.inv ≫
        ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight F B hB).hom ≫
          DerivedCategory.Q.map (curryHomEquiv X F B I s) ≫ eI.hom := by
  have hm := derivedCurryHomEquiv_model X F B I hF hB s
  have hn := derivedCurryHomEquiv_naturality X (𝟙 (DerivedCategory.Q.obj F)) eB.inv eI.hom
    (DerivedCategory.Q.map s ≫ (derivedSheafHomComparison X B I).inv)
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at hn
  have hiso : (derivedSheafHomObjectsModelIso X eB eI ≪≫ derivedSheafHomComparison X B I).inv =
      (derivedSheafHomComparison X B I).inv ≫
        (((derivedSheafHomBifunctor X).map eB.inv.op).app (DerivedCategory.Q.obj I) ≫
          ((derivedSheafHomBifunctor X).obj (op M)).map eI.hom) := by
    simp only [derivedSheafHomObjectsModelIso, Iso.trans_inv, CategoryTheory.Functor.mapIso_inv,
      Iso.app_inv, Iso.symm_inv, Iso.op_inv]
    congr 1
    exact ((derivedSheafHomBifunctor X).map eB.inv.op).naturality eI.hom
  rw [hiso, ← Category.assoc, hn, hm, Category.assoc]

/-- For `s : F ⟶ SheafHom(B, I)` and `A` K-flat, the morphism `P ⊗ᴸ s` is on complexes
`Tot(A ⊗ s)`. -/
theorem whiskerLeft_comp_derivedTensorHomSourceIsoOfModels_hom
    {P K M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I B F : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (eA : DerivedCategory.Q.obj A ≅ P)
    (eI : DerivedCategory.Q.obj I ≅ K) (eB : DerivedCategory.Q.obj B ≅ M)
    (s : F ⟶ (sheafHomComplex X B I).obj) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).map
        (DerivedCategory.Q.map s ≫
          (derivedSheafHomObjectsModelIso X eB eI ≪≫ derivedSheafHomComparison X B I).inv) ≫
        (derivedTensorHomSourceIsoOfModels X hA eA eI eB).hom =
      ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map eA.inv).app
          (DerivedCategory.Q.obj F) ≫
        ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft A F hA).hom ≫
          DerivedCategory.Q.map (tensorTotalIsoTensorComplex X A F).inv ≫
            DerivedCategory.Q.map (tensorTotalMap X (𝟙 A) s) := by
  dsimp only [derivedTensorHomSourceIsoOfModels, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_inv]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
  simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% (((DCAG.SheafOfModules.derivedTensorProductFunctor X).map eA.inv).naturality
      (DerivedCategory.Q.map s))]
  rw [comparisonLeft_tensorTotal_naturality_right X A s hA]

/-- The isomorphism `SheafHom(B, J) ≅ RSheafHom(M, P ⊗ᴸ K)` is `SheafHom(B, J) ≅ RSheafHom(B, J)`
followed by the morphisms induced in the two variables. -/
theorem derivedTensorHomTargetIsoOfModels_inv_eq
    {P K M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I B J : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [J.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (eA : DerivedCategory.Q.obj A ≅ P)
    (eI : DerivedCategory.Q.obj I ≅ K) (eB : DerivedCategory.Q.obj B ≅ M)
    (q : tensorTotal X A I ⟶ J) (hq : IsIso (DerivedCategory.Q.map q)) :
    (derivedTensorHomTargetIsoOfModels X hA eA eI eB q hq).inv =
      (derivedSheafHomComparison X B J).inv ≫
        (((derivedSheafHomBifunctor X).map eB.inv.op).app (DerivedCategory.Q.obj J) ≫
          ((derivedSheafHomBifunctor X).obj (op M)).map
            (inv (DerivedCategory.Q.map q) ≫
              (derivedTensorObjectsIsoOfModels X hA eA eI).inv)) := by
  dsimp only [derivedTensorHomTargetIsoOfModels, Iso.trans_inv, CategoryTheory.Functor.mapIso_inv,
    Iso.app_inv, asIso_inv, Iso.op_inv]
  rw [CategoryTheory.Functor.map_comp, Iso.op_inv]
  simp only [Category.assoc]
  rw [reassoc_of% (((derivedSheafHomBifunctor X).map eB.inv.op).naturality
    (inv (DerivedCategory.Q.map q)))]

/-- The composition of the commutative squares, for a bifunctor `T` on a category. -/
private theorem diagonal_models_chase {D : Type*} [Category D] (T : D ⥤ D ⥤ D)
    {P QA QF QB M K QI QT QTB QFB QAFB QAI QJ QTI : D}
    (eA : QA ≅ P) (b : M ⟶ QB) (e : QI ⟶ K)
    (c : (T.obj QA).obj QF ⟶ QT) (r : (T.obj QT).obj QB ⟶ QTB)
    (r' : (T.obj QF).obj QB ⟶ QFB) (c'' : (T.obj QA).obj QFB ⟶ QAFB) (xa : QTB ⟶ QAFB)
    (xm : QAFB ⟶ QAI) (l : (T.obj QA).obj QI ≅ QAI) (ev : QFB ⟶ QI) (big : QTB ⟶ QJ)
    (iq : QJ ⟶ QTI) (qth : QTI ⟶ QAI)
    (α₁ : (T.obj ((T.obj P).obj QF)).obj M ⟶ (T.obj P).obj ((T.obj QF).obj M))
    (α₂ : (T.obj ((T.obj P).obj QF)).obj QB ⟶ (T.obj P).obj ((T.obj QF).obj QB))
    (α₃ : (T.obj ((T.obj QA).obj QF)).obj QB ⟶ (T.obj QA).obj ((T.obj QF).obj QB))
    (hbig : big ≫ iq ≫ qth = xa ≫ xm)
    (h4 : (T.map c).app QB ≫ r ≫ xa = α₃ ≫ (T.obj QA).map r' ≫ c'')
    (h5 : (T.obj QA).map ev ≫ l.hom = c'' ≫ xm)
    (hR : (T.obj ((T.obj P).obj QF)).map b ≫ α₂ = α₁ ≫ (T.obj P).map ((T.obj QF).map b))
    (hL : (T.map ((T.map eA.inv).app QF)).app QB ≫ α₃ =
      α₂ ≫ (T.map eA.inv).app ((T.obj QF).obj QB)) :
    (((T.map ((T.map eA.inv).app QF ≫ c)).app M ≫ (T.obj QT).map b) ≫ (r ≫ big) ≫ iq ≫ qth ≫
        l.inv ≫ (T.obj QA).map e ≫ (T.map eA.hom).app K) =
      α₁ ≫ (T.obj P).map ((T.obj QF).map b ≫ r' ≫ ev ≫ e) := by
  have h5' : c'' ≫ xm ≫ l.inv = (T.obj QA).map ev := by
    rw [← reassoc_of% h5, Iso.hom_inv_id, Category.comp_id]
  have hsw : ∀ {Y Y' : D} (g : Y ⟶ Y'),
      (T.map eA.inv).app Y ≫ (T.obj QA).map g = (T.obj P).map g ≫ (T.map eA.inv).app Y' :=
    fun g ↦ ((T.map eA.inv).naturality g).symm
  have hinv : (T.map eA.inv).app K ≫ (T.map eA.hom).app K = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app]
  simp only [CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [← reassoc_of% ((T.map c).naturality b),
    ← reassoc_of% ((T.map ((T.map eA.inv).app QF)).naturality b), ← reassoc_of% hR]
  congr 1
  rw [reassoc_of% hbig, reassoc_of% h4, reassoc_of% h5', reassoc_of% hL, reassoc_of% (hsw r'),
    reassoc_of% (hsw ev), reassoc_of% (hsw e), hinv, Category.comp_id]

/-- For `s : F ⟶ SheafHom(B, I)` with transpose `s'` the isomorphisms between `⊗ᴸ` and the tensor
product of complexes carry `A ⊗ᴸ s'` to `Tot(A ⊗ s')`. -/
theorem tensorObj_map_Q_map_curryHomEquiv_comp_comparisonLeft
    {A I B F : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (hB : DCAG.SheafOfModules.IsKFlat X.O B)
    (hF : DCAG.SheafOfModules.IsKFlat X.O F) (s : F ⟶ (sheafHomComplex X B I).obj) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj
        (DerivedCategory.Q.obj A)).map (DerivedCategory.Q.map (curryHomEquiv X F B I s)) ≫
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft A I hA).hom =
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparison A
          (((tensorComplex X.O).obj F).obj B) hA
          (DCAG.SheafOfModules.kFlat_tensorComplex X.O hF hB)).hom ≫
        DerivedCategory.Q.map
          (((tensorComplex X.O).obj A).map (curryHomEquiv X F B I s)) := by
  have h := (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft_naturality
    (𝟙 A) (curryHomEquiv X F B I s) hA hA
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  rw [h, (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft_eq_comparison
    A _ hA (DCAG.SheafOfModules.kFlat_tensorComplex X.O hF hB)]
  rfl

/-- For K-flat complexes the isomorphisms between `⊗ᴸ` and the tensor product of complexes carry the
associator of `⊗ᴸ` to that of complexes. -/
theorem comparisonLeft_comparisonRight_tensorComplexAssociator
    {A F B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (hF : DCAG.SheafOfModules.IsKFlat X.O F)
    (hB : DCAG.SheafOfModules.IsKFlat X.O B) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map
        ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft A F hA).hom).app
          (DerivedCategory.Q.obj B) ≫
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight
          (((tensorComplex X.O).obj A).obj F) B hB).hom ≫
        DerivedCategory.Q.map
          (DCAG.SheafOfModules.DerivedTensorProduct.tensorComplexAssociator A F B).hom =
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).associatorGeneral
          (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj F) (DerivedCategory.Q.obj B)).hom ≫
        ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj (DerivedCategory.Q.obj A)).map
          ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight F B hB).hom ≫
          ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparison A
            (((tensorComplex X.O).obj F).obj B) hA
            (DCAG.SheafOfModules.kFlat_tensorComplex X.O hF hB)).hom := by
  have hT := DCAG.SheafOfModules.kFlat_tensorComplex X.O hA hF
  have hFB := DCAG.SheafOfModules.kFlat_tensorComplex X.O hF hB
  have f3a := (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft_eq_comparison
    A F hA hF
  have f3b := (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight_eq_comparison
    _ B hT hB
  have f3c := (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight_eq_comparison
    F B hF hB
  have f4 :=
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparison_tensorComplexAssociator
    hA hF hB
  rw [f3a, f3b, f4, f3c]

/-- The associator followed by `Tot(A ⊗ s')` and by a quasi-isomorphism `q`, after composition with
the inverse of `q` in `D(O)`. -/
theorem Q_map_tensorComplexAssociator_comp_curryHomEquiv
    {A I B F J : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (s : F ⟶ (sheafHomComplex X B I).obj) (q : tensorTotal X A I ⟶ J)
    [IsIso (DerivedCategory.Q.map q)] :
    DerivedCategory.Q.map
      ((DCAG.SheafOfModules.DerivedTensorProduct.tensorComplexAssociator A F B).hom ≫
        ((tensorComplex X.O).obj A).map (curryHomEquiv X F B I s) ≫
        (tensorTotalIsoTensorComplex X A I).inv ≫ q) ≫ inv (DerivedCategory.Q.map q) ≫
      DerivedCategory.Q.map (tensorTotalIsoTensorComplex X A I).hom =
    DerivedCategory.Q.map
        (DCAG.SheafOfModules.DerivedTensorProduct.tensorComplexAssociator A F B).hom ≫
      DerivedCategory.Q.map
        (((tensorComplex X.O).obj A).map (curryHomEquiv X F B I s)) := by
  have e1 := (DerivedCategory.Q.map_comp
      (((tensorComplex X.O).obj A).map (curryHomEquiv X F B I s))
      ((tensorTotalIsoTensorComplex X A I).inv ≫ q)).trans
    (congrArg (fun z ↦ DerivedCategory.Q.map
        (((tensorComplex X.O).obj A).map (curryHomEquiv X F B I s)) ≫ z)
      (DerivedCategory.Q.map_comp (tensorTotalIsoTensorComplex X A I).inv q))
  rw [CategoryTheory.Functor.map_comp, e1]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, Iso.inv_hom_id_map, Category.comp_id]

/-- The inverse of the isomorphism `Q (A ⊗ I) ≅ P ⊗ᴸ K` in terms of the comparison isomorphism. -/
private theorem derivedTensorObjectsIsoOfModels_inv_eq
    {P K : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (eA : DerivedCategory.Q.obj A ≅ P) (eI : DerivedCategory.Q.obj I ≅ K) :
    (derivedTensorObjectsIsoOfModels X hA eA eI).inv =
    DerivedCategory.Q.map (tensorTotalIsoTensorComplex X A I).hom ≫
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft A I hA).inv ≫
        ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj
          (DerivedCategory.Q.obj A)).map eI.hom ≫
          ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map eA.hom).app K := by
  dsimp only [derivedTensorObjectsIsoOfModels, Iso.trans_inv, CategoryTheory.Functor.mapIso_inv,
    Iso.app_inv, Iso.symm_inv, CategoryTheory.Functor.mapIso_hom]
  simp only [Category.assoc]

/-- The composite of `P ⊗ᴸ σ` with the diagonal morphism on representatives, as a morphism of
complexes between comparison isomorphisms. -/
private theorem comp_derivedTensorHomTargetIsoOfModels_inv_eq
    {P K M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I B F J : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [J.IsKInjective] (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (eA : DerivedCategory.Q.obj A ≅ P) (eI : DerivedCategory.Q.obj I ≅ K)
    (eB : DerivedCategory.Q.obj B ≅ M) (s : F ⟶ (sheafHomComplex X B I).obj)
    (q : tensorTotal X A I ⟶ J) [IsIso (DerivedCategory.Q.map q)] :
    (((DCAG.SheafOfModules.derivedTensorProductFunctor X).map eA.inv).app
        (DerivedCategory.Q.obj F) ≫
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft A F hA).hom ≫
        DerivedCategory.Q.map (tensorTotalIsoTensorComplex X A F).inv ≫
          DerivedCategory.Q.map (tensorTotalMap X (𝟙 A) s)) ≫
      DerivedCategory.Q.map (derivedTensorHomMapOfModels X (N := B) q) ≫
        (derivedSheafHomComparison X B J).inv ≫
          (((derivedSheafHomBifunctor X).map eB.inv.op).app (DerivedCategory.Q.obj J) ≫
            ((derivedSheafHomBifunctor X).obj (op M)).map
              (inv (DerivedCategory.Q.map q) ≫
                (derivedTensorObjectsIsoOfModels X hA eA eI).inv)) =
    (((DCAG.SheafOfModules.derivedTensorProductFunctor X).map eA.inv).app
        (DerivedCategory.Q.obj F) ≫
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft A F hA).hom) ≫
      (DerivedCategory.Q.map ((tensorTotalIsoTensorComplex X A F).inv ≫
          tensorTotalMap X (𝟙 A) s ≫ tensorHomInterchange X A I B ≫ homMap X (𝟙 B) q) ≫
        (derivedSheafHomComparison X B J).inv) ≫
          (((derivedSheafHomBifunctor X).map eB.inv.op).app (DerivedCategory.Q.obj J) ≫
            ((derivedSheafHomBifunctor X).obj (op M)).map
              (inv (DerivedCategory.Q.map q) ≫
                (derivedTensorObjectsIsoOfModels X hA eA eI).inv)) := by
  simp only [derivedTensorHomMapOfModels, CategoryTheory.Functor.map_comp, Category.assoc]

/-- Let `A`, `B`, `F` be K-flat complexes for `P`, `M` and `Z`, let `I` be K-injective for `K` and
let `s : F ⟶ SheafHom(B, I)`, with class `σ`. The transpose of `P ⊗ᴸ σ` followed by the diagonal
morphism is the associator followed by `P ⊗ᴸ -` of the transpose of `σ`. -/
theorem derivedCurryHomEquiv_whiskerLeft_derivedTensorHomDiagonal_of_models
    {P K M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I B F J : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective] [J.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (hB : DCAG.SheafOfModules.IsKFlat X.O B)
    (hF : DCAG.SheafOfModules.IsKFlat X.O F)
    (eA : DerivedCategory.Q.obj A ≅ P) (eI : DerivedCategory.Q.obj I ≅ K)
    (eB : DerivedCategory.Q.obj B ≅ M) (s : F ⟶ (sheafHomComplex X B I).obj)
    (q : tensorTotal X A I ⟶ J) (hq : IsIso (DerivedCategory.Q.map q))
    (σ : DerivedCategory.Q.obj F ⟶ ((derivedSheafHomBifunctor X).obj (op M)).obj K)
    (hσ : σ = DerivedCategory.Q.map s ≫
      (derivedSheafHomObjectsModelIso X eB eI ≪≫ derivedSheafHomComparison X B I).inv) :
    derivedCurryHomEquiv X _ M _
        (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).map σ ≫
          derivedTensorHomDiagonal X P K M) =
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).associatorGeneral P
          (DerivedCategory.Q.obj F) M).hom ≫
        ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).map
          (derivedCurryHomEquiv X (DerivedCategory.Q.obj F) M K σ) := by
  subst hσ
  have hδ := derivedTensorHomDiagonal_eq_ofModels X P K M hA eA eI eB q hq
  have hδ' : derivedTensorHomDiagonal X P K M =
      (derivedTensorHomSourceIsoOfModels X hA eA eI eB).hom ≫
        DerivedCategory.Q.map (derivedTensorHomMapOfModels X (N := B) q) ≫
          (derivedTensorHomTargetIsoOfModels X hA eA eI eB q hq).inv := by
    rw [← hδ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hδ', ← Category.assoc, whiskerLeft_comp_derivedTensorHomSourceIsoOfModels_hom,
    derivedTensorHomTargetIsoOfModels_inv_eq, derivedCurryHomEquiv_Q_map_comp_inv X hF hB eB eI s]
  rw [comp_derivedTensorHomTargetIsoOfModels_inv_eq X hA eA eI eB s q,
    derivedCurryHomEquiv_naturality]
  have hT := DCAG.SheafOfModules.kFlat_tensorComplex X.O hA hF
  rw [derivedCurryHomEquiv_model X _ B J hT hB, curryHomEquiv_tensorHomInterchange]
  have f5 := tensorObj_map_Q_map_curryHomEquiv_comp_comparisonLeft X hA hB hF s
  have h4 := comparisonLeft_comparisonRight_tensorComplexAssociator X hA hF hB
  have hbig := Q_map_tensorComplexAssociator_comp_curryHomEquiv X (B := B) s q
  rw [derivedTensorObjectsIsoOfModels_inv_eq X hA eA eI]
  exact diagonal_models_chase _ eA eB.inv eI.hom _ _ _ _ _ _ _
    (DerivedCategory.Q.map (curryHomEquiv X F B I s))
    _ _ _ _ _ _ hbig h4 f5
    ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).associatorGeneral_naturality_right
      _ _ _)
    ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).associatorGeneral_naturality_left
      _ _ _)

/-- The transpose of the diagonal morphism is the associator followed by the evaluation, for
representatives `A`, `B`, `I` of `P`, `M`, `K` as above and a K-flat resolution of
`SheafHom(B, I)`. -/
theorem derivedCurryHomEquiv_derivedTensorHomDiagonal_of_models
    {P K M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I B F J : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    [I.IsKInjective] [J.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (hB : DCAG.SheafOfModules.IsKFlat X.O B)
    (hF : DCAG.SheafOfModules.IsKFlat X.O F)
    (eA : DerivedCategory.Q.obj A ≅ P) (eI : DerivedCategory.Q.obj I ≅ K)
    (eB : DerivedCategory.Q.obj B ≅ M) (s : F ⟶ (sheafHomComplex X B I).obj)
    [IsIso (DerivedCategory.Q.map s)]
    (q : tensorTotal X A I ⟶ J) (hq : IsIso (DerivedCategory.Q.map q)) :
    derivedCurryHomEquiv X _ M _ (derivedTensorHomDiagonal X P K M) =
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).associatorGeneral P
          (((derivedSheafHomBifunctor X).obj (op M)).obj K) M).hom ≫
        ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).map
          (derivedSheafHomCounit X M K) := by
  have key : ∀ (σ : DerivedCategory.Q.obj F ⟶ ((derivedSheafHomBifunctor X).obj (op M)).obj K),
      [IsIso σ] → σ = DerivedCategory.Q.map s ≫
        (derivedSheafHomObjectsModelIso X eB eI ≪≫ derivedSheafHomComparison X B I).inv →
      derivedCurryHomEquiv X _ M _ (derivedTensorHomDiagonal X P K M) =
        ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).associatorGeneral P
            (((derivedSheafHomBifunctor X).obj (op M)).obj K) M).hom ≫
          ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).map
            (derivedSheafHomCounit X M K) := by
    intro σ _ hσ
    have h := derivedCurryHomEquiv_whiskerLeft_derivedTensorHomDiagonal_of_models X hA hB hF eA eI
      eB s q hq σ hσ
    exact derivedCurryHomEquiv_eq_of_whiskerLeft X σ (derivedTensorHomDiagonal X P K M) h
  exact key (DerivedCategory.Q.map s ≫
    (derivedSheafHomObjectsModelIso X eB eI ≪≫ derivedSheafHomComparison X B I).inv) rfl

/-- A morphism whose transpose is the associator followed by the evaluation is the diagonal morphism
of the adjunction. -/
theorem eq_leftTensorHomDiagonal_of_derivedCurryHomEquiv
    {P K M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (δ : ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).obj
        (((derivedSheafHomBifunctor X).obj (op M)).obj K) ⟶
      ((derivedSheafHomBifunctor X).obj (op M)).obj
        (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).obj K))
    (h : derivedCurryHomEquiv X _ M _ δ =
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).associatorGeneral P
          (((derivedSheafHomBifunctor X).obj (op M)).obj K) M).hom ≫
        ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj P).map
          (derivedSheafHomCounit X M K)) :
    δ = CategoryTheory.PullbackInternalHom.leftTensorHomDiagonal
        (DCAG.SheafOfModules.derivedTensorProductFunctor X) (derivedSheafHomBifunctor X)
        (derivedTensorSheafHomAdjunction X)
        (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).associatorGeneral P M K := by
  rw [← (derivedCurryHomEquiv X _ M _).symm_apply_apply δ, h,
    CategoryTheory.PullbackInternalHom.leftTensorHomDiagonal,
    derivedTensorSheafHomAdjunction_homEquiv_apply, derivedTensorSheafHomAdjunction_counit_app]

/-- The morphism `P ⊗ᴸ RSheafHom(M, K) ⟶ RSheafHom(M, P ⊗ᴸ K)` defined by complexes is the one which
corresponds to the associator followed by the evaluation. -/
theorem derivedTensorHomDiagonal_eq_leftTensorHomDiagonal
    (P K M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    derivedTensorHomDiagonal X P K M =
      CategoryTheory.PullbackInternalHom.leftTensorHomDiagonal
        (DCAG.SheafOfModules.derivedTensorProductFunctor X) (derivedSheafHomBifunctor X)
        (derivedTensorSheafHomAdjunction X)
        (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).associatorGeneral P M K := by
  obtain ⟨F, s, hF, hs⟩ := DCAG.SheafOfModules.exists_kFlat_quasiIso X
    (sheafHomComplex X (kFlatModel X M) (kInjectiveModel X K)).obj
  have hQs : IsIso (DerivedCategory.Q.map s) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hs
  have hq : IsIso (DerivedCategory.Q.map ((kInjectiveAugmentation X).app
      (tensorTotal X (kFlatModel X P) (kInjectiveModel X K)))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance
  have h' := derivedCurryHomEquiv_derivedTensorHomDiagonal_of_models X
    (isKFlat_kFlatModel X P) (isKFlat_kFlatModel X M) hF (kFlatModelIso X P)
    (kInjectiveModelIso X K) (kFlatModelIso X M) s
    ((kInjectiveAugmentation X).app (tensorTotal X (kFlatModel X P) (kInjectiveModel X K))) hq
  exact eq_leftTensorHomDiagonal_of_derivedCurryHomEquiv X _ h'

end AlgebraicGeometry.RingedSite

end
