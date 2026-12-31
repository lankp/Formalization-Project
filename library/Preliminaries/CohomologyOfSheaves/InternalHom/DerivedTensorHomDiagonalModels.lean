/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorHomDiagonalModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorHomDiagonal
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomAdditive
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomComparisonTransport
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy

/-!
# The morphism `K ⊗^L RSheafHom(M, L) ⟶ RSheafHom(M, K ⊗^L L)` on complexes

Let `K`, `L`, `M` be objects of the derived category of a ringed site. For any K-flat complex `A`
that represents `K`, K-injective complex `I` that represents `L`, complex `N` that represents `M`
and quasi-isomorphism `q : Tot(A ⊗ I) ⟶ J` to a K-injective complex, the canonical morphism is given
by `Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I)) ⟶ SheafHom(N, J)`. So it is an isomorphism if
and only if this morphism of complexes is a quasi-isomorphism, which is a local condition.

## Main results

* `AlgebraicGeometry.RingedSite.derivedTensorHomDiagonal_eq_ofModels`: the canonical morphism on
  complexes.
* `AlgebraicGeometry.RingedSite.isIso_derivedTensorHomDiagonal_iff_quasiIso_ofModels`: the criterion
  for an isomorphism.
* `AlgebraicGeometry.RingedSite.isIso_derivedTensorHomDiagonal_of_coversTop`: the local criterion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

variable {K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))}
  {A I N J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}

/-- Let `A` be a K-flat complex that represents `K` and let `I` represent `L`. Then `K ⊗^L L` is
represented by `Tot(A ⊗ I)`. -/
def derivedTensorObjectsIsoOfModels (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L ≅
      DerivedCategory.Q.obj (tensorTotal X A I) :=
  ((DCAG.SheafOfModules.derivedTensorProductFunctor X).mapIso eA.symm).app L ≪≫
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj
        (DerivedCategory.Q.obj A)).mapIso eI.symm ≪≫
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft A I hA ≪≫
        (DerivedCategory.Q.mapIso (tensorTotalIsoTensorComplex X A I)).symm

/-- Let `A` be K-flat, `I` K-injective and let `A`, `I`, `N` represent `K`, `L`, `M`. Then
`K ⊗^L RSheafHom(M, L)` is represented by `Tot(A ⊗ SheafHom(N, I))`. -/
def derivedTensorHomSourceIsoOfModels [I.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L)
    (eN : DerivedCategory.Q.obj N ≅ M) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj
        (((derivedSheafHomBifunctor X).obj (op M)).obj L) ≅
      DerivedCategory.Q.obj (tensorTotal X A (sheafHomComplex X N I).obj) :=
  ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).mapIso
      (derivedSheafHomObjectsModelIso X eN eI ≪≫ derivedSheafHomComparison X N I) ≪≫
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).mapIso eA.symm).app
        (DerivedCategory.Q.obj (sheafHomComplex X N I).obj) ≪≫
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonLeft A
          (sheafHomComplex X N I).obj hA ≪≫
        (DerivedCategory.Q.mapIso
          (tensorTotalIsoTensorComplex X A (sheafHomComplex X N I).obj)).symm

/-- Let `A`, `I`, `N` represent `K`, `L`, `M` and let `q : Tot(A ⊗ I) ⟶ J` be a quasi-isomorphism to
a K-injective complex. Then `RSheafHom(M, K ⊗^L L)` is represented by `SheafHom(N, J)`. -/
def derivedTensorHomTargetIsoOfModels [J.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L)
    (eN : DerivedCategory.Q.obj N ≅ M) (q : tensorTotal X A I ⟶ J)
    (hq : IsIso (DerivedCategory.Q.map q)) :
    ((derivedSheafHomBifunctor X).obj (op M)).obj
        (((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj K).obj L) ≅
      DerivedCategory.Q.obj (sheafHomComplex X N J).obj :=
  haveI := hq
  ((derivedSheafHomBifunctor X).obj (op M)).mapIso
      (derivedTensorObjectsIsoOfModels X hA eA eI) ≪≫
    ((derivedSheafHomBifunctor X).mapIso eN.op).app
        (DerivedCategory.Q.obj (tensorTotal X A I)) ≪≫
      ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj N))).mapIso
          (asIso (DerivedCategory.Q.map q)) ≪≫
        derivedSheafHomComparison X N J

/-- The morphism of complexes `Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I)) ⟶ SheafHom(N, J)`
of a morphism `q : Tot(A ⊗ I) ⟶ J`. -/
def derivedTensorHomMapOfModels (q : tensorTotal X A I ⟶ J) :
    tensorTotal X A (sheafHomComplex X N I).obj ⟶ (sheafHomComplex X N J).obj :=
  tensorHomInterchange X A I N ≫ homMap X (𝟙 N) q

/-- At the chosen K-flat and K-injective representatives, the comparison of `K ⊗^L_O L` with a
class of complexes is the chosen one. -/
theorem derivedTensorObjectsIsoOfModels_chosen
    (K L : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    derivedTensorObjectsIsoOfModels X (isKFlat_kFlatModel X K) (kFlatModelIso X K)
        (kInjectiveModelIso X L) =
      derivedTensorObjectsKFlatLeftModelIso X K L :=
  rfl

/-- At the chosen representatives, the comparison of the source of the diagonal with a class of
complexes is the chosen one. -/
theorem derivedTensorHomSourceIsoOfModels_chosen
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    derivedTensorHomSourceIsoOfModels X (I := kInjectiveModel X L) (N := kInjectiveModel X M)
        (isKFlat_kFlatModel X K) (kFlatModelIso X K) (kInjectiveModelIso X L)
        (kInjectiveModelIso X M) =
      derivedTensorHomSourceIso X K L M :=
  rfl

/-- The isomorphism of the target for the chosen resolution of `Tot(A ⊗ I)` and the one for
`q : Tot(A ⊗ I) ⟶ J` differ by the morphism from the chosen resolution to `J`. -/
theorem derivedTensorHomTargetIso_inv_comp_targetIsoOfModels
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [J.IsKInjective]
    (q : tensorTotal X (kFlatModel X K) (kInjectiveModel X L) ⟶ J)
    (hq : IsIso (DerivedCategory.Q.map q)) :
    (derivedTensorHomTargetIso X K L M).inv ≫
        (derivedTensorHomTargetIsoOfModels X (I := kInjectiveModel X L)
          (N := kInjectiveModel X M) (isKFlat_kFlatModel X K) (kFlatModelIso X K)
          (kInjectiveModelIso X L) (kInjectiveModelIso X M) q hq).hom =
      (derivedSheafHomResolutionComparison X (kInjectiveModel X M)
          (derivedTensorHomTensorModel X K L)).inv ≫
        ((derivedSheafHomBifunctor X).obj
            (op (DerivedCategory.Q.obj (kInjectiveModel X M)))).map
          (DerivedCategory.Q.map q) ≫
        (derivedSheafHomComparison X (kInjectiveModel X M) J).hom := by
  dsimp only [derivedTensorHomTargetIso, derivedTensorHomTargetIsoOfModels,
    derivedTensorHomTensorModel, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom]
  rw [derivedTensorObjectsIsoOfModels_chosen]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [CategoryTheory.Functor.mapIso_hom, asIso_hom]

/-- The canonical morphism on complexes for the chosen representatives of `K`, `L`, `M` and any
quasi-isomorphism `q : Tot(A ⊗ I) ⟶ J` to a K-injective complex. -/
theorem derivedTensorHomDiagonal_eq_ofModels_kInjectiveTarget
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [J.IsKInjective]
    (q : tensorTotal X (kFlatModel X K) (kInjectiveModel X L) ⟶ J)
    (hq : IsIso (DerivedCategory.Q.map q)) :
    (derivedTensorHomSourceIsoOfModels X (I := kInjectiveModel X L)
          (N := kInjectiveModel X M) (isKFlat_kFlatModel X K) (kFlatModelIso X K)
          (kInjectiveModelIso X L) (kInjectiveModelIso X M)).inv ≫
        derivedTensorHomDiagonal X K L M ≫
        (derivedTensorHomTargetIsoOfModels X (I := kInjectiveModel X L)
          (N := kInjectiveModel X M) (isKFlat_kFlatModel X K) (kFlatModelIso X K)
          (kInjectiveModelIso X L) (kInjectiveModelIso X M) q hq).hom =
      DerivedCategory.Q.map
        (derivedTensorHomMapOfModels X (N := kInjectiveModel X M) q) := by
  rw [derivedTensorHomSourceIsoOfModels_chosen]
  have h := derivedTensorHomDiagonal_eq X K L M
  have h2 : (derivedTensorHomSourceIso X K L M).inv ≫ derivedTensorHomDiagonal X K L M =
      DerivedCategory.Q.map (derivedTensorHomModelMap X K L M) ≫
        (derivedTensorHomTargetIso X K L M).inv := by
    rw [← h]; simp
  rw [← Category.assoc, h2, Category.assoc,
    derivedTensorHomTargetIso_inv_comp_targetIsoOfModels X K L M q hq]
  dsimp only [derivedTensorHomModelMap, derivedTensorHomMapOfModels]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    Q_map_homMap_augmentation_comp_comparison]

/-! ### Changing the K-injective representative of `L` -/

/-- The tensor comparison at arbitrary models is natural in the representative of `L`. -/
theorem derivedTensorObjectsIsoOfModels_naturality_right
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L)
    {I' : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (eI' : DerivedCategory.Q.obj I' ≅ L) (i : I ⟶ I')
    (hi : DerivedCategory.Q.map i = eI.hom ≫ eI'.inv) :
    (derivedTensorObjectsIsoOfModels X hA eA eI).hom ≫
        DerivedCategory.Q.map (tensorTotalMap X (𝟙 A) i) =
      (derivedTensorObjectsIsoOfModels X hA eA eI').hom := by
  dsimp only [derivedTensorObjectsIsoOfModels, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv, Iso.app_hom]
  simp only [Category.assoc]
  rw [← comparisonLeft_tensorTotal_naturality_right X A i hA,
    ← CategoryTheory.Functor.map_comp_assoc, hi, Iso.inv_hom_id_assoc]

/-- The source comparison at arbitrary models is natural in the representative of `L`. -/
theorem derivedTensorHomSourceIsoOfModels_naturality_right [I.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L)
    {I' : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [I'.IsKInjective]
    (eI' : DerivedCategory.Q.obj I' ≅ L) (eN : DerivedCategory.Q.obj N ≅ M)
    (i : I ⟶ I') (hi : DerivedCategory.Q.map i = eI.hom ≫ eI'.inv) :
    (derivedTensorHomSourceIsoOfModels X hA eA eI eN).hom ≫
        DerivedCategory.Q.map (tensorTotalMap X (𝟙 A) (homMap X (𝟙 N) i)) =
      (derivedTensorHomSourceIsoOfModels X hA eA eI' eN).hom := by
  dsimp only [derivedTensorHomSourceIsoOfModels, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv, Iso.app_hom]
  simp only [Category.assoc]
  rw [← comparisonLeft_tensorTotal_naturality_right X A (homMap X (𝟙 N) i) hA,
    ← NatTrans.naturality_assoc, ← CategoryTheory.Functor.map_comp_assoc]
  simp only [Category.assoc]
  rw [derivedSheafHomObjectsModelIso_comparison_naturality_right X eI eI' eN i hi]

/-- The target comparison is unchanged by moving the representative of `L` along `i` and
precomposing `q` with the induced map of total tensor products. -/
theorem derivedTensorHomTargetIsoOfModels_comp_tensorTotalMap [J.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L)
    {I' : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (eI' : DerivedCategory.Q.obj I' ≅ L) (eN : DerivedCategory.Q.obj N ≅ M)
    (i : I ⟶ I') (hi : DerivedCategory.Q.map i = eI.hom ≫ eI'.inv)
    (q : tensorTotal X A I' ⟶ J) (hq : IsIso (DerivedCategory.Q.map q))
    (hq0 : IsIso (DerivedCategory.Q.map (tensorTotalMap X (𝟙 A) i ≫ q))) :
    derivedTensorHomTargetIsoOfModels X hA eA eI eN
          (tensorTotalMap X (𝟙 A) i ≫ q) hq0 =
      derivedTensorHomTargetIsoOfModels X hA eA eI' eN q hq := by
  apply Iso.ext
  dsimp only [derivedTensorHomTargetIsoOfModels, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom, Iso.app_hom, asIso_hom]
  rw [CategoryTheory.Functor.map_comp DerivedCategory.Q,
    CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [← NatTrans.naturality_assoc, ← CategoryTheory.Functor.map_comp_assoc,
    derivedTensorObjectsIsoOfModels_naturality_right X hA eA eI eI' i hi]

omit [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ B, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj B).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)] in
/-- Precomposing `q : Tot(A ⊗ I') ⟶ J` with the map induced by `i : I ⟶ I'` precomposes the morphism
`Tot(A ⊗ SheafHom(N, I')) ⟶ SheafHom(N, J)` with the map induced by `SheafHom(N, i)`. -/
theorem derivedTensorHomMapOfModels_comp
    {I' : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (i : I ⟶ I') (q : tensorTotal X A I' ⟶ J) :
    derivedTensorHomMapOfModels X (N := N) (tensorTotalMap X (𝟙 A) i ≫ q) =
      tensorTotalMap X (𝟙 A) (homMap X (𝟙 N) i) ≫
        derivedTensorHomMapOfModels X (N := N) q := by
  dsimp only [derivedTensorHomMapOfModels]
  rw [← Category.assoc, ← tensorHomInterchange_natural X (𝟙 A) i (𝟙 N), Category.assoc,
    homMap_comp, Category.id_comp]

/-- The canonical morphism on complexes for the chosen representatives of `K` and `M`, any
K-injective complex `I` that represents `L` and any quasi-isomorphism `q : Tot(A ⊗ I) ⟶ J` to a
K-injective complex. -/
theorem derivedTensorHomDiagonal_eq_ofModels_kInjective
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [I.IsKInjective]
    (eI : DerivedCategory.Q.obj I ≅ L)
    {J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [J.IsKInjective]
    (q : tensorTotal X (kFlatModel X K) I ⟶ J)
    (hq : IsIso (DerivedCategory.Q.map q)) :
    (derivedTensorHomSourceIsoOfModels X (N := kInjectiveModel X M)
          (isKFlat_kFlatModel X K) (kFlatModelIso X K) eI (kInjectiveModelIso X M)).inv ≫
        derivedTensorHomDiagonal X K L M ≫
        (derivedTensorHomTargetIsoOfModels X (N := kInjectiveModel X M)
          (isKFlat_kFlatModel X K) (kFlatModelIso X K) eI
          (kInjectiveModelIso X M) q hq).hom =
      DerivedCategory.Q.map
        (derivedTensorHomMapOfModels X (N := kInjectiveModel X M) q) := by
  obtain ⟨i, hi⟩ := exists_Q_map_eq_of_isKInjective X
    ((kInjectiveModelIso X L).hom ≫ eI.inv)
  have hiIso : IsIso (DerivedCategory.Q.map i) := by rw [hi]; infer_instance
  have hq0 : IsIso (DerivedCategory.Q.map
      (tensorTotalMap X (𝟙 (kFlatModel X K)) i ≫ q)) := by
    rw [CategoryTheory.Functor.map_comp]
    exact IsIso.comp_isIso'
      (isIso_Q_map_tensorTotalMap_right X _ i (isKFlat_kFlatModel X K) hiIso) hq
  have hknown := derivedTensorHomDiagonal_eq_ofModels_kInjectiveTarget X K L M
    (tensorTotalMap X (𝟙 (kFlatModel X K)) i ≫ q) hq0
  rw [derivedTensorHomTargetIsoOfModels_comp_tensorTotalMap X (isKFlat_kFlatModel X K)
      (kFlatModelIso X K) (kInjectiveModelIso X L) eI (kInjectiveModelIso X M) i hi q hq hq0,
    derivedTensorHomMapOfModels_comp, CategoryTheory.Functor.map_comp] at hknown
  have hC := derivedTensorHomSourceIsoOfModels_naturality_right X
    (isKFlat_kFlatModel X K) (kFlatModelIso X K) (kInjectiveModelIso X L) eI
    (kInjectiveModelIso X M) i hi
  rw [(Iso.eq_inv_comp _).2 hC, Category.assoc] at hknown
  rw [(cancel_epi _).mp hknown, Iso.inv_hom_id_assoc]

/-! ### Changing the representative of `M` -/

/-- The source comparison at arbitrary models is natural in the representative of `M`. -/
theorem derivedTensorHomSourceIsoOfModels_naturality_source [I.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L)
    (eN : DerivedCategory.Q.obj N ≅ M)
    {N₁ : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (eN₁ : DerivedCategory.Q.obj N₁ ≅ M) (n : N₁ ⟶ N)
    (hn : DerivedCategory.Q.map n = eN₁.hom ≫ eN.inv) :
    (derivedTensorHomSourceIsoOfModels X hA eA eI eN).hom ≫
        DerivedCategory.Q.map (tensorTotalMap X (𝟙 A) (homMap X n (𝟙 I))) =
      (derivedTensorHomSourceIsoOfModels X hA eA eI eN₁).hom := by
  dsimp only [derivedTensorHomSourceIsoOfModels, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv, Iso.app_hom]
  simp only [Category.assoc]
  rw [← comparisonLeft_tensorTotal_naturality_right X A (homMap X n (𝟙 I)) hA,
    ← NatTrans.naturality_assoc, ← CategoryTheory.Functor.map_comp_assoc]
  simp only [Category.assoc]
  rw [derivedSheafHomObjectsModelIso_comparison_naturality_source X eI eN eN₁ n hn]

/-- The target comparison at arbitrary models is natural in the representative of `M`. -/
theorem derivedTensorHomTargetIsoOfModels_naturality_source [J.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L)
    (eN : DerivedCategory.Q.obj N ≅ M)
    {N₁ : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (eN₁ : DerivedCategory.Q.obj N₁ ≅ M) (n : N₁ ⟶ N)
    (hn : DerivedCategory.Q.map n = eN₁.hom ≫ eN.inv)
    (q : tensorTotal X A I ⟶ J) (hq : IsIso (DerivedCategory.Q.map q)) :
    (derivedTensorHomTargetIsoOfModels X hA eA eI eN q hq).hom ≫
        DerivedCategory.Q.map (homMap X n (𝟙 J)) =
      (derivedTensorHomTargetIsoOfModels X hA eA eI eN₁ q hq).hom := by
  dsimp only [derivedTensorHomTargetIsoOfModels, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom, Iso.app_hom, asIso_hom]
  simp only [Category.assoc]
  rw [← derivedSheafHomComparison_naturality_id_target X J n, ← NatTrans.naturality_assoc,
    reassoc_of% (derivedSheafHomBifunctor_map_op_comp X eN eN₁ n hn
      (DerivedCategory.Q.obj J)), NatTrans.naturality_assoc]

omit [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ B, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj B).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)] in
/-- The morphism `Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, J)` is natural in the complex `N`. -/
theorem derivedTensorHomMapOfModels_naturality_source
    {N₁ : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (n : N₁ ⟶ N) (q : tensorTotal X A I ⟶ J) :
    derivedTensorHomMapOfModels X (N := N) q ≫ homMap X n (𝟙 J) =
      tensorTotalMap X (𝟙 A) (homMap X n (𝟙 I)) ≫
        derivedTensorHomMapOfModels X (N := N₁) q := by
  dsimp only [derivedTensorHomMapOfModels]
  rw [Category.assoc, homMap_comp, Category.comp_id, Category.comp_id,
    ← Category.assoc, ← tensorHomInterchange_natural_source X A I n, Category.assoc,
    homMap_comp, Category.id_comp, Category.id_comp]

/-- The canonical morphism on complexes for the chosen K-flat representative of `K`, any K-injective
complex `I` that represents `L`, any `N` that represents `M` and any quasi-isomorphism
`q : Tot(A ⊗ I) ⟶ J` to a K-injective complex. -/
theorem derivedTensorHomDiagonal_eq_ofModels_kFlatModel
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [I.IsKInjective]
    (eI : DerivedCategory.Q.obj I ≅ L)
    {N : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (eN : DerivedCategory.Q.obj N ≅ M)
    {J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [J.IsKInjective]
    (q : tensorTotal X (kFlatModel X K) I ⟶ J)
    (hq : IsIso (DerivedCategory.Q.map q)) :
    (derivedTensorHomSourceIsoOfModels X (isKFlat_kFlatModel X K)
          (kFlatModelIso X K) eI eN).inv ≫
        derivedTensorHomDiagonal X K L M ≫
        (derivedTensorHomTargetIsoOfModels X (isKFlat_kFlatModel X K)
          (kFlatModelIso X K) eI eN q hq).hom =
      DerivedCategory.Q.map (derivedTensorHomMapOfModels X (N := N) q) := by
  obtain ⟨n, hn⟩ := exists_Q_map_eq_of_isKInjective X
    (eN.hom ≫ (kInjectiveModelIso X M).inv)
  have hknown := derivedTensorHomDiagonal_eq_ofModels_kInjective X K L M eI q hq
  have h2 : derivedTensorHomDiagonal X K L M ≫
      (derivedTensorHomTargetIsoOfModels X (isKFlat_kFlatModel X K)
        (kFlatModelIso X K) eI (kInjectiveModelIso X M) q hq).hom =
      (derivedTensorHomSourceIsoOfModels X (isKFlat_kFlatModel X K)
          (kFlatModelIso X K) eI (kInjectiveModelIso X M)).hom ≫
        DerivedCategory.Q.map (derivedTensorHomMapOfModels X
          (N := kInjectiveModel X M) q) := by
    rw [← hknown, Iso.hom_inv_id_assoc]
  have key : derivedTensorHomDiagonal X K L M ≫
      (derivedTensorHomTargetIsoOfModels X (isKFlat_kFlatModel X K)
        (kFlatModelIso X K) eI eN q hq).hom =
      (derivedTensorHomSourceIsoOfModels X (isKFlat_kFlatModel X K)
          (kFlatModelIso X K) eI eN).hom ≫
        DerivedCategory.Q.map (derivedTensorHomMapOfModels X (N := N) q) := by
    rw [← derivedTensorHomTargetIsoOfModels_naturality_source X (isKFlat_kFlatModel X K)
        (kFlatModelIso X K) eI (kInjectiveModelIso X M) eN n hn q hq,
      ← Category.assoc, h2, Category.assoc, ← CategoryTheory.Functor.map_comp,
      derivedTensorHomMapOfModels_naturality_source X n q,
      CategoryTheory.Functor.map_comp, ← Category.assoc,
      derivedTensorHomSourceIsoOfModels_naturality_source X (isKFlat_kFlatModel X K)
        (kFlatModelIso X K) eI (kInjectiveModelIso X M) eN n hn]
  rw [key, Iso.inv_hom_id_assoc]

/-! ### Changing the K-flat representative of `K`: the roof -/

/-- Two representing isomorphisms of `K` compared by a morphism of complexes induce the same
map of derived tensor product functors. -/
theorem derivedTensorProductFunctor_map_inv_comp
    {A₀ : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (eA : DerivedCategory.Q.obj A ≅ K) (eA₀ : DerivedCategory.Q.obj A₀ ≅ K) (c : A ⟶ A₀)
    (hc : DerivedCategory.Q.map c = eA.hom ≫ eA₀.inv)
    (Z : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map eA.inv).app Z ≫
        ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map
          (DerivedCategory.Q.map c)).app Z =
      ((DCAG.SheafOfModules.derivedTensorProductFunctor X).map eA₀.inv).app Z := by
  rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp]
  congr 2
  rw [hc, Iso.inv_hom_id_assoc]

/-- The tensor comparison at arbitrary models is natural in the K-flat representative of `K`. -/
theorem derivedTensorObjectsIsoOfModels_naturality_left
    {A₀ : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (hA₀ : DCAG.SheafOfModules.IsKFlat X.O A₀)
    (eA : DerivedCategory.Q.obj A ≅ K) (eA₀ : DerivedCategory.Q.obj A₀ ≅ K)
    (eI : DerivedCategory.Q.obj I ≅ L) (c : A ⟶ A₀)
    (hc : DerivedCategory.Q.map c = eA.hom ≫ eA₀.inv) :
    (derivedTensorObjectsIsoOfModels X hA eA eI).hom ≫
        DerivedCategory.Q.map (tensorTotalMap X c (𝟙 I)) =
      (derivedTensorObjectsIsoOfModels X hA₀ eA₀ eI).hom := by
  dsimp only [derivedTensorObjectsIsoOfModels, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv, Iso.app_hom]
  simp only [Category.assoc]
  rw [← comparisonLeft_tensorTotal_naturality_left X hA hA₀ c I, ← NatTrans.naturality_assoc,
    reassoc_of% (derivedTensorProductFunctor_map_inv_comp X eA eA₀ c hc
      (DerivedCategory.Q.obj I)), NatTrans.naturality_assoc]

/-- The source comparison at arbitrary models is natural in the K-flat representative of `K`. -/
theorem derivedTensorHomSourceIsoOfModels_naturality_left [I.IsKInjective]
    {A₀ : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (hA₀ : DCAG.SheafOfModules.IsKFlat X.O A₀)
    (eA : DerivedCategory.Q.obj A ≅ K) (eA₀ : DerivedCategory.Q.obj A₀ ≅ K)
    (eI : DerivedCategory.Q.obj I ≅ L) (eN : DerivedCategory.Q.obj N ≅ M)
    (c : A ⟶ A₀) (hc : DerivedCategory.Q.map c = eA.hom ≫ eA₀.inv) :
    (derivedTensorHomSourceIsoOfModels X hA eA eI eN).hom ≫
        DerivedCategory.Q.map
          (tensorTotalMap X c (𝟙 (sheafHomComplex X N I).obj)) =
      (derivedTensorHomSourceIsoOfModels X hA₀ eA₀ eI eN).hom := by
  dsimp only [derivedTensorHomSourceIsoOfModels, Iso.trans_hom, Iso.symm_hom,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv, Iso.app_hom]
  simp only [Category.assoc]
  rw [← comparisonLeft_tensorTotal_naturality_left X hA hA₀ c (sheafHomComplex X N I).obj,
    reassoc_of% (derivedTensorProductFunctor_map_inv_comp X eA eA₀ c hc
      (DerivedCategory.Q.obj (sheafHomComplex X N I).obj))]

/-- The target comparison is unchanged by moving the K-flat representative of `K` along `c` and
precomposing `q` with the induced map of total tensor products. -/
theorem derivedTensorHomTargetIsoOfModels_comp_tensorTotalMap_left [J.IsKInjective]
    {A₀ : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (hA₀ : DCAG.SheafOfModules.IsKFlat X.O A₀)
    (eA : DerivedCategory.Q.obj A ≅ K) (eA₀ : DerivedCategory.Q.obj A₀ ≅ K)
    (eI : DerivedCategory.Q.obj I ≅ L) (eN : DerivedCategory.Q.obj N ≅ M)
    (c : A ⟶ A₀) (hc : DerivedCategory.Q.map c = eA.hom ≫ eA₀.inv)
    (q : tensorTotal X A₀ I ⟶ J) (hq : IsIso (DerivedCategory.Q.map q))
    (hq0 : IsIso (DerivedCategory.Q.map (tensorTotalMap X c (𝟙 I) ≫ q))) :
    derivedTensorHomTargetIsoOfModels X hA eA eI eN
          (tensorTotalMap X c (𝟙 I) ≫ q) hq0 =
      derivedTensorHomTargetIsoOfModels X hA₀ eA₀ eI eN q hq := by
  apply Iso.ext
  dsimp only [derivedTensorHomTargetIsoOfModels, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom, Iso.app_hom, asIso_hom]
  rw [CategoryTheory.Functor.map_comp DerivedCategory.Q,
    CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [← NatTrans.naturality_assoc, ← CategoryTheory.Functor.map_comp_assoc,
    derivedTensorObjectsIsoOfModels_naturality_left X hA hA₀ eA eA₀ eI c hc]

omit [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ B, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj B).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)] in
/-- Precomposing `q : Tot(A₀ ⊗ I) ⟶ J` with the map induced by `c : A ⟶ A₀` precomposes the morphism
`Tot(A₀ ⊗ SheafHom(N, I)) ⟶ SheafHom(N, J)` with the map induced by `c ⊗ 𝟙`. -/
theorem derivedTensorHomMapOfModels_comp_left
    {A₀ : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (c : A ⟶ A₀) (q : tensorTotal X A₀ I ⟶ J) :
    derivedTensorHomMapOfModels X (N := N) (tensorTotalMap X c (𝟙 I) ≫ q) =
      tensorTotalMap X c (𝟙 (sheafHomComplex X N I).obj) ≫
        derivedTensorHomMapOfModels X (N := N) q := by
  dsimp only [derivedTensorHomMapOfModels]
  rw [← Category.assoc, ← tensorHomInterchange_natural_tensor X c I N, Category.assoc,
    homMap_comp, Category.id_comp]

/-- The description of the canonical morphism on complexes depends only on the morphism of `q` in
`D(O)`. -/
theorem derivedTensorHomDiagonal_eq_ofModels_congr_q [I.IsKInjective] [J.IsKInjective]
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L)
    (eN : DerivedCategory.Q.obj N ≅ M)
    (q q' : tensorTotal X A I ⟶ J) (hq : IsIso (DerivedCategory.Q.map q))
    (hq' : IsIso (DerivedCategory.Q.map q'))
    (h : DerivedCategory.Q.map q = DerivedCategory.Q.map q')
    (hyp : (derivedTensorHomSourceIsoOfModels X hA eA eI eN).inv ≫
        derivedTensorHomDiagonal X K L M ≫
        (derivedTensorHomTargetIsoOfModels X hA eA eI eN q' hq').hom =
      DerivedCategory.Q.map (derivedTensorHomMapOfModels X (N := N) q')) :
    (derivedTensorHomSourceIsoOfModels X hA eA eI eN).inv ≫
        derivedTensorHomDiagonal X K L M ≫
        (derivedTensorHomTargetIsoOfModels X hA eA eI eN q hq).hom =
      DerivedCategory.Q.map (derivedTensorHomMapOfModels X (N := N) q) := by
  have htgt : (derivedTensorHomTargetIsoOfModels X hA eA eI eN q hq).hom =
      (derivedTensorHomTargetIsoOfModels X hA eA eI eN q' hq').hom := by
    dsimp only [derivedTensorHomTargetIsoOfModels, Iso.trans_hom,
      CategoryTheory.Functor.mapIso_hom, Iso.app_hom, asIso_hom]
    rw [h]
  have hmap : DerivedCategory.Q.map (derivedTensorHomMapOfModels X (N := N) q) =
      DerivedCategory.Q.map (derivedTensorHomMapOfModels X (N := N) q') := by
    dsimp only [derivedTensorHomMapOfModels]
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      Q_map_homMap_congr_of_isKInjective X N (tensorTotal X A I) h]
  rw [htgt, hmap]
  exact hyp

/-- The descriptions of the canonical morphism on complexes for two K-flat representatives of `K`
with a morphism between them are equivalent. -/
theorem derivedTensorHomDiagonal_eq_ofModels_iff_of_kFlatMap [I.IsKInjective] [J.IsKInjective]
    {A₀ : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A)
    (hA₀ : DCAG.SheafOfModules.IsKFlat X.O A₀)
    (eA : DerivedCategory.Q.obj A ≅ K) (eA₀ : DerivedCategory.Q.obj A₀ ≅ K)
    (eI : DerivedCategory.Q.obj I ≅ L) (eN : DerivedCategory.Q.obj N ≅ M)
    (c : A ⟶ A₀) (hc : DerivedCategory.Q.map c = eA.hom ≫ eA₀.inv)
    (q : tensorTotal X A₀ I ⟶ J) (hq : IsIso (DerivedCategory.Q.map q))
    (hq0 : IsIso (DerivedCategory.Q.map (tensorTotalMap X c (𝟙 I) ≫ q))) :
    ((derivedTensorHomSourceIsoOfModels X hA eA eI eN).inv ≫
          derivedTensorHomDiagonal X K L M ≫
          (derivedTensorHomTargetIsoOfModels X hA eA eI eN
            (tensorTotalMap X c (𝟙 I) ≫ q) hq0).hom =
        DerivedCategory.Q.map (derivedTensorHomMapOfModels X (N := N)
          (tensorTotalMap X c (𝟙 I) ≫ q))) ↔
      ((derivedTensorHomSourceIsoOfModels X hA₀ eA₀ eI eN).inv ≫
          derivedTensorHomDiagonal X K L M ≫
          (derivedTensorHomTargetIsoOfModels X hA₀ eA₀ eI eN q hq).hom =
        DerivedCategory.Q.map (derivedTensorHomMapOfModels X (N := N) q)) := by
  rw [derivedTensorHomTargetIsoOfModels_comp_tensorTotalMap_left X hA hA₀ eA eA₀ eI eN c hc
      q hq hq0,
    derivedTensorHomMapOfModels_comp_left X c q, CategoryTheory.Functor.map_comp,
    (Iso.eq_inv_comp _).2 (derivedTensorHomSourceIsoOfModels_naturality_left X hA hA₀ eA eA₀ eI eN
      c hc), Category.assoc, cancel_epi, Iso.inv_comp_eq]

/-- A morphism `α : Q(A) ⟶ Q(B)` in `D(O)` is given by a quasi-isomorphism `P ⟶ A` and a morphism
`P ⟶ B` with a K-flat complex `P`. -/
private theorem exists_isKFlat_roof {A B :
      CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (α : DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj B) :
    ∃ (P : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
      (s : P ⟶ A) (g : P ⟶ B), DCAG.SheafOfModules.IsKFlat X.O P ∧
        IsIso (DerivedCategory.Q.map s) ∧
          DerivedCategory.Q.map s ≫ α = DerivedCategory.Q.map g := by
  obtain ⟨P₀, s₀, hs₀, g₀, hfac₀⟩ := DerivedCategory.right_fac α
  obtain ⟨P, p, hP, hp⟩ := DCAG.SheafOfModules.exists_kFlat_quasiIso X P₀
  have := hs₀
  have : QuasiIso p := hp
  have hpiso : IsIso (DerivedCategory.Q.map p) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hp
  have hsr : IsIso (DerivedCategory.Q.map (p ≫ s₀)) := by
    rw [CategoryTheory.Functor.map_comp]; infer_instance
  have hfac : DerivedCategory.Q.map (p ≫ s₀) ≫ α =
      DerivedCategory.Q.map (p ≫ g₀) := by
    rw [hfac₀, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      Category.assoc, IsIso.hom_inv_id_assoc]
  exact ⟨P, p ≫ s₀, p ≫ g₀, hP, hsr, hfac⟩

omit [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.O)) (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)] in
/-- Let `t : T ⟶ T₁` and `r : T ⟶ T₂` be quasi-isomorphisms and `q : T₁ ⟶ J` a quasi-isomorphism to
a K-injective complex. Then there is a quasi-isomorphism `q' : T₂ ⟶ J` with `r ≫ q' = t ≫ q` in
`D(O)`. -/
private theorem exists_quasiIso_comp_eq {T T₁ T₂ J :
      CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [J.IsKInjective] (t : T ⟶ T₁) (r : T ⟶ T₂) (q : T₁ ⟶ J)
    (ht : IsIso (DerivedCategory.Q.map t)) (hr : IsIso (DerivedCategory.Q.map r))
    (hq : IsIso (DerivedCategory.Q.map q)) :
    ∃ q' : T₂ ⟶ J, IsIso (DerivedCategory.Q.map q') ∧
      DerivedCategory.Q.map (r ≫ q') = DerivedCategory.Q.map (t ≫ q) := by
  have htq : IsIso (DerivedCategory.Q.map (t ≫ q)) := by
    rw [CategoryTheory.Functor.map_comp]; exact IsIso.comp_isIso' ht hq
  obtain ⟨q', hq'⟩ := exists_Q_map_eq_of_isKInjective X
    (inv (DerivedCategory.Q.map r) ≫ DerivedCategory.Q.map (t ≫ q))
  refine ⟨q', by rw [hq']; infer_instance, ?_⟩
  rw [CategoryTheory.Functor.map_comp, hq', IsIso.hom_inv_id_assoc]

/-- Let `A` be a K-flat complex that represents `K`, `I` a K-injective complex that represents `L`,
`N` a complex that represents `M` and `q : Tot(A ⊗ I) ⟶ J` a quasi-isomorphism to a K-injective
complex. The canonical morphism `K ⊗^L RSheafHom(M, L) ⟶ RSheafHom(M, K ⊗^L L)` is given by the
morphism of complexes `derivedTensorHomMapOfModels`. -/
theorem derivedTensorHomDiagonal_eq_ofModels
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {A : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (eA : DerivedCategory.Q.obj A ≅ K)
    {I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [I.IsKInjective]
    (eI : DerivedCategory.Q.obj I ≅ L)
    {N : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (eN : DerivedCategory.Q.obj N ≅ M)
    {J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [J.IsKInjective]
    (q : tensorTotal X A I ⟶ J) (hq : IsIso (DerivedCategory.Q.map q)) :
    (derivedTensorHomSourceIsoOfModels X hA eA eI eN).inv ≫
        derivedTensorHomDiagonal X K L M ≫
        (derivedTensorHomTargetIsoOfModels X hA eA eI eN q hq).hom =
      DerivedCategory.Q.map (derivedTensorHomMapOfModels X (N := N) q) := by
  obtain ⟨P, s, g, hP, hs, hfac⟩ := exists_isKFlat_roof X (eA.hom ≫ (kFlatModelIso X K).inv)
  have hc_s : DerivedCategory.Q.map s =
      (asIso (DerivedCategory.Q.map s) ≪≫ eA).hom ≫ eA.inv := by
    simp
  have hc_g : DerivedCategory.Q.map g =
      (asIso (DerivedCategory.Q.map s) ≪≫ eA).hom ≫ (kFlatModelIso X K).inv := by
    simp only [Iso.trans_hom, asIso_hom, Category.assoc]
    exact hfac.symm
  have hg : IsIso (DerivedCategory.Q.map g) := by
    rw [hc_g]; infer_instance
  have hτs := isIso_Q_map_tensorTotalMap_left X hP hA s hs I
  have hτg := isIso_Q_map_tensorTotalMap_left X hP (isKFlat_kFlatModel X K) g hg I
  obtain ⟨q', hq', heq⟩ := exists_quasiIso_comp_eq X _ (tensorTotalMap X g (𝟙 I)) q hτs hτg hq
  have hqs : IsIso (DerivedCategory.Q.map (tensorTotalMap X s (𝟙 I) ≫ q)) := by
    rw [CategoryTheory.Functor.map_comp]; exact IsIso.comp_isIso' hτs hq
  have hqg : IsIso (DerivedCategory.Q.map (tensorTotalMap X g (𝟙 I) ≫ q')) := by
    rw [CategoryTheory.Functor.map_comp]; exact IsIso.comp_isIso' hτg hq'
  have hknown := derivedTensorHomDiagonal_eq_ofModels_kFlatModel X K L M eI eN q' hq'
  have hP_gr := (derivedTensorHomDiagonal_eq_ofModels_iff_of_kFlatMap X hP
    (isKFlat_kFlatModel X K) (asIso (DerivedCategory.Q.map s) ≪≫ eA)
    (kFlatModelIso X K) eI eN g hc_g q' hq' hqg).mpr hknown
  have hP_sr := derivedTensorHomDiagonal_eq_ofModels_congr_q X hP
    (asIso (DerivedCategory.Q.map s) ≪≫ eA) eI eN
    (tensorTotalMap X s (𝟙 I) ≫ q)
    (tensorTotalMap X g (𝟙 I) ≫ q') hqs hqg heq.symm hP_gr
  exact (derivedTensorHomDiagonal_eq_ofModels_iff_of_kFlatMap X hP hA
    (asIso (DerivedCategory.Q.map s) ≪≫ eA) eA eI eN s hc_s q hq hqs).mp hP_sr

/-- With complexes as in `derivedTensorHomDiagonal_eq_ofModels`, the canonical morphism is an
isomorphism if and only if `derivedTensorHomMapOfModels` is a quasi-isomorphism. -/
theorem isIso_derivedTensorHomDiagonal_iff_quasiIso_ofModels
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {A : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (eA : DerivedCategory.Q.obj A ≅ K)
    {I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [I.IsKInjective]
    (eI : DerivedCategory.Q.obj I ≅ L)
    {N : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (eN : DerivedCategory.Q.obj N ≅ M)
    {J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [J.IsKInjective]
    (q : tensorTotal X A I ⟶ J) (hq : IsIso (DerivedCategory.Q.map q)) :
    IsIso (derivedTensorHomDiagonal X K L M) ↔
      QuasiIso (derivedTensorHomMapOfModels X (N := N) q) := by
  have h := derivedTensorHomDiagonal_eq_ofModels X K L M hA eA eI eN q hq
  have hD : derivedTensorHomDiagonal X K L M =
      (derivedTensorHomSourceIsoOfModels X hA eA eI eN).hom ≫
        DerivedCategory.Q.map (derivedTensorHomMapOfModels X (N := N) q) ≫
        (derivedTensorHomTargetIsoOfModels X hA eA eI eN q hq).inv := by
    rw [← h]; simp
  rw [hD, isIso_comp_left_iff, isIso_comp_right_iff,
    DerivedCategory.isIso_Q_map_iff_quasiIso]

/-- With complexes as in `derivedTensorHomDiagonal_eq_ofModels`, the canonical morphism is an
isomorphism if `derivedTensorHomMapOfModels` is a quasi-isomorphism on the members of a covering of
the site. -/
theorem isIso_derivedTensorHomDiagonal_of_coversTop
    [HasWeakSheafify X.J AddCommGrpCat.{u}]
    [∀ V : X.C, HasWeakSheafify (X.J.over V) AddCommGrpCat.{u}]
    [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {A : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (eA : DerivedCategory.Q.obj A ≅ K)
    {I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [I.IsKInjective]
    (eI : DerivedCategory.Q.obj I ≅ L)
    {N : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (eN : DerivedCategory.Q.obj N ≅ M)
    {J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [J.IsKInjective]
    (q : tensorTotal X A I ⟶ J) (hq : IsIso (DerivedCategory.Q.map q))
    {ι : Type*} {V : ι → X.C} (hV : X.J.CoversTop V)
    (h : ∀ i, QuasiIso (((SheafOfModules.overFunctor.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O) (V i)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (derivedTensorHomMapOfModels X (N := N) q))) :
    IsIso (derivedTensorHomDiagonal X K L M) := by
  rw [isIso_derivedTensorHomDiagonal_iff_quasiIso_ofModels X K L M hA eA eI eN q hq]
  exact DCAG.SheafOfModules.quasiIso_of_coversTop hV _ h

/-- If `SheafHom(N, q)` is a quasi-isomorphism, then `K ⊗^L RSheafHom(M, L) ⟶ RSheafHom(M, K ⊗^L L)`
is an isomorphism exactly when `Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I))` is a
quasi-isomorphism. -/
private theorem isIso_derivedTensorHomDiagonal_iff_quasiIso_interchange_of_quasiIso_homMap
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {A : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (eA : DerivedCategory.Q.obj A ≅ K)
    {I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [I.IsKInjective]
    (eI : DerivedCategory.Q.obj I ≅ L)
    {N : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (eN : DerivedCategory.Q.obj N ≅ M)
    {J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [J.IsKInjective]
    (q : tensorTotal X A I ⟶ J) (hq : IsIso (DerivedCategory.Q.map q))
    (hhm : QuasiIso (homMap X (𝟙 N) q)) :
    IsIso (derivedTensorHomDiagonal X K L M) ↔
      QuasiIso (tensorHomInterchange X A I N) := by
  have hhmi : IsIso (DerivedCategory.Q.map (homMap X (𝟙 N) q)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hhm
  rw [isIso_derivedTensorHomDiagonal_iff_quasiIso_ofModels X K L M hA eA eI eN q hq]
  dsimp only [derivedTensorHomMapOfModels]
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ← DerivedCategory.isIso_Q_map_iff_quasiIso,
    CategoryTheory.Functor.map_comp]
  exact isIso_comp_right_iff _ _

/-- Let `N` have finitely many nonzero terms, all direct summands of finite free modules, and
represent `M`. The canonical morphism is an isomorphism if and only if
`Tot(A ⊗ SheafHom(N, I)) ⟶ SheafHom(N, Tot(A ⊗ I))` is a quasi-isomorphism. -/
theorem isIso_derivedTensorHomDiagonal_iff_quasiIso_tensorHomInterchange_of_isFiniteFreeSummand
    (K L M : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    {A : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (eA : DerivedCategory.Q.obj A ≅ K)
    {I : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [I.IsKInjective]
    (eI : DerivedCategory.Q.obj I ≅ L)
    {N : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (eN : DerivedCategory.Q.obj N ≅ M)
    {J : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    [J.IsKInjective]
    (q : tensorTotal X A I ⟶ J) (hq : IsIso (DerivedCategory.Q.map q))
    (hNbdd : {i : ℤ | ¬ IsZero (N.X i)}.Finite)
    (hNterm : ∀ i, IsFiniteFreeSummand X (N.X i)) :
    IsIso (derivedTensorHomDiagonal X K L M) ↔
      QuasiIso (tensorHomInterchange X A I N) := by
  have : QuasiIso q := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 hq
  exact isIso_derivedTensorHomDiagonal_iff_quasiIso_interchange_of_quasiIso_homMap X K L M hA eA
    eI eN q hq (homMap_quasiIso_of_isFiniteFreeSummand X q N hNbdd hNterm)

end AlgebraicGeometry.RingedSite

end
