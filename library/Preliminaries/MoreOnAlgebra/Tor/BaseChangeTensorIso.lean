/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/BaseChangeTensorIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Localization.Prod
public import Preliminaries.MoreOnAlgebra.Tor.InDegree
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExtendScalars
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorFunctorLargeUniverse

/-!
# Derived extension of scalars of a derived tensor product

For a homomorphism `f : R →+* A` of commutative rings and `K`, `L` in `D(R)`, the isomorphism
`(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ≅ (K ⊗ᴸ_R L) ⊗ᴸ_R A` in `D(A)`, natural in both.  On K-flat complexes
it is the isomorphism of complexes of `Preliminaries.MoreOnAlgebra.TensorComplex.ExtendScalars`.

## Main definitions

* `CochainComplex.DerivedTensor.DerivedExtensionScalarsTensorIso`: such an isomorphism with its
  value on K-flat complexes.
* `CochainComplex.DerivedTensor.derivedExtensionScalarsTensorIso`: the isomorphism.

## References

* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.Tor (moduleTensorBifunctor)

namespace CochainComplex.DerivedTensor

attribute [local instance] HasDerivedCategory.standard

universe uR uA v

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  (T_R : DerivedTensorProductGeneral.{uR, max uA v} R)
  (T_A : DerivedTensorProductGeneral.{uA, max uR v} A)
  (D : CochainComplex.DerivedExtensionScalars.TotalDerivedExtensionScalars.{uR, v, uA} f)

/-- An isomorphism `(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ≅ (K ⊗ᴸ_R L) ⊗ᴸ_R A`, natural in `K` and `L`, which
on K-flat complexes is the tensor base-change isomorphism of complexes. -/
structure DerivedExtensionScalarsTensorIso where
  /-- The isomorphism, natural in both objects. -/
  iso : (D.functor.prod D.functor ⋙ Functor.uncurry.obj T_A.tensor) ≅
    (Functor.uncurry.obj T_R.tensor ⋙ D.functor)
  /-- On K-flat complexes the isomorphism is the tensor base-change isomorphism. -/
  comparison (K L : CochainComplex (ModuleCat.{max uR uA v} R) ℤ)
      (hK : K.KFlat) (hL : L.KFlat) :
    ∃ (hFK : ((extensionOfScalarsCochain f).obj K).KFlat)
      (hFL : ((extensionOfScalarsCochain f).obj L).KFlat)
      (e : tensorComplex.{uA, max uR v} ((extensionOfScalarsCochain f).obj K)
          ((extensionOfScalarsCochain f).obj L) ≅
        (extensionOfScalarsCochain f).obj (tensorComplex.{uR, max uA v} K L)),
      IsTensorBaseChangeIso f K L e ∧
        (T_A.tensor.map (D.comparison.app K)).app (D.functor.obj (DerivedCategory.Q.obj L)) ≫
              (T_A.tensor.obj (DerivedCategory.Q.obj ((extensionOfScalarsCochain f).obj K))).map
                (D.comparison.app L) ≫
              (T_A.comparison _ _ hFK hFL).hom ≫ DerivedCategory.Q.map e.hom =
            iso.hom.app (X := (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)) ≫
              D.functor.map (T_R.comparison K L hK hL).hom ≫
              D.comparison.app (tensorComplex.{uR, max uA v} K L)

section

variable {f} {K K' L L' : CochainComplex (ModuleCat.{max uR uA v} R) ℤ}

private lemma kFlat_extensionOfScalarsCochain (hK : KFlat.{uR, max uA v} K) :
    KFlat.{uA, max uR v} ((extensionOfScalarsCochain.{uR, uA, v} f).obj K) :=
  KFlat.ScalarBaseChange.kFlat_extendScalars.{uR, uA, v} f K hK

/-- The comparison of `- ⊗ᴸ_R A` with extension of scalars of complexes. -/
private def comparisonApp (K : CochainComplex (ModuleCat.{max uR uA v} R) ℤ) :
    D.functor.obj (DerivedCategory.Q.obj K) ⟶
      DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA, v} f).obj K) :=
  D.comparison.app K

private lemma isIso_comparisonApp (hK : KFlat.{uR, max uA v} K) : IsIso (comparisonApp D K) :=
  D.comparison_isIso_of_kFlat K hK

@[reassoc]
private lemma comparisonApp_naturality (a : K ⟶ K') :
    D.functor.map (DerivedCategory.Q.map a) ≫ comparisonApp D K' =
      comparisonApp D K ≫ DerivedCategory.Q.map ((extensionOfScalarsCochain f).map a) :=
  D.comparison.naturality a

/-- The morphism from `(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A)` to `(K ⊗ L) ⊗_R A` for K-flat `K` and `L`. -/
private def leftComparison (hK : KFlat.{uR, max uA v} K) (hL : KFlat.{uR, max uA v} L) :
    (Functor.uncurry.obj T_A.tensor).obj
        (D.functor.obj (DerivedCategory.Q.obj K), D.functor.obj (DerivedCategory.Q.obj L)) ⟶
      DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA, v} f).obj
        (tensorComplex.{uR, max uA v} K L)) :=
  (Functor.uncurry.obj T_A.tensor).map (Prod.mkHom (comparisonApp D K) (comparisonApp D L)) ≫
    (T_A.comparison _ _ (kFlat_extensionOfScalarsCochain hK)
      (kFlat_extensionOfScalarsCochain hL)).hom ≫
    DerivedCategory.Q.map (tensorComplexExtendScalarsIso f K L).hom

/-- The morphism from `(K ⊗ᴸ_R L) ⊗ᴸ_R A` to `(K ⊗ L) ⊗_R A` for K-flat `K` and `L`. -/
private def rightComparison (hK : KFlat.{uR, max uA v} K) (hL : KFlat.{uR, max uA v} L) :
    D.functor.obj ((Functor.uncurry.obj T_R.tensor).obj
        (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L)) ⟶
      DerivedCategory.Q.obj ((extensionOfScalarsCochain.{uR, uA, v} f).obj
        (tensorComplex.{uR, max uA v} K L)) :=
  D.functor.map (T_R.comparison K L hK hL).hom ≫ comparisonApp D (tensorComplex.{uR, max uA v} K L)

private lemma isIso_leftComparison (hK : KFlat.{uR, max uA v} K) (hL : KFlat.{uR, max uA v} L) :
    IsIso (leftComparison T_A D hK hL) := by
  have : IsIso (Prod.mkHom (comparisonApp D K) (comparisonApp D L)) :=
    (isIso_prod_iff (f := Prod.mkHom _ _)).2 ⟨isIso_comparisonApp D hK, isIso_comparisonApp D hL⟩
  dsimp only [leftComparison]
  infer_instance

private lemma isIso_rightComparison (hK : KFlat.{uR, max uA v} K) (hL : KFlat.{uR, max uA v} L) :
    IsIso (rightComparison T_R D hK hL) := by
  have := isIso_comparisonApp D (isKFlat_tensor.{uR, max uA v} K L hK hL)
  dsimp only [rightComparison]
  infer_instance

private lemma leftComparison_naturality (a : K ⟶ K') (b : L ⟶ L') (hK : KFlat.{uR, max uA v} K)
    (hK' : KFlat.{uR, max uA v} K') (hL : KFlat.{uR, max uA v} L)
    (hL' : KFlat.{uR, max uA v} L') :
    (Functor.uncurry.obj T_A.tensor).map (Prod.mkHom (D.functor.map (DerivedCategory.Q.map a))
        (D.functor.map (DerivedCategory.Q.map b))) ≫ leftComparison T_A D hK' hL' =
      leftComparison T_A D hK hL ≫ DerivedCategory.Q.map ((extensionOfScalarsCochain f).map
        (HomologicalComplex.mapBifunctorMap a b (moduleTensorBifunctor.{uR, max uA v} R)
          (ComplexShape.up ℤ))) := by
  let U := Functor.uncurry.obj T_A.tensor
  have h₁ : U.map (Prod.mkHom (D.functor.map (DerivedCategory.Q.map a))
        (D.functor.map (DerivedCategory.Q.map b))) ≫
        U.map (Prod.mkHom (comparisonApp D K') (comparisonApp D L')) =
      U.map (Prod.mkHom (comparisonApp D K) (comparisonApp D L)) ≫
        U.map (Prod.mkHom (DerivedCategory.Q.map ((extensionOfScalarsCochain f).map a))
          (DerivedCategory.Q.map ((extensionOfScalarsCochain f).map b))) := by
    rw [← U.map_comp, ← U.map_comp]
    exact congrArg U.map (Prod.ext (comparisonApp_naturality D a) (comparisonApp_naturality D b))
  have h₂ := (Category.assoc _ _ _).trans (T_A.comparison_naturality
    ((extensionOfScalarsCochain.{uR, uA, v} f).map a)
    ((extensionOfScalarsCochain.{uR, uA, v} f).map b)
    (kFlat_extensionOfScalarsCochain hK) (kFlat_extensionOfScalarsCochain hK')
    (kFlat_extensionOfScalarsCochain hL) (kFlat_extensionOfScalarsCochain hL'))
  have h₃ := congrArg DerivedCategory.Q.map (tensorComplexExtendScalarsIso_hom_naturality f a b)
  rw [DerivedCategory.Q.map_comp, DerivedCategory.Q.map_comp] at h₃
  dsimp only [leftComparison]
  rw [reassoc_of% h₁, Category.assoc, Category.assoc, ← h₃]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _)))

private lemma rightComparison_naturality (a : K ⟶ K') (b : L ⟶ L') (hK : KFlat.{uR, max uA v} K)
    (hK' : KFlat.{uR, max uA v} K') (hL : KFlat.{uR, max uA v} L)
    (hL' : KFlat.{uR, max uA v} L') :
    D.functor.map ((Functor.uncurry.obj T_R.tensor).map
        (Prod.mkHom (DerivedCategory.Q.map a) (DerivedCategory.Q.map b))) ≫
        rightComparison T_R D hK' hL' =
      rightComparison T_R D hK hL ≫ DerivedCategory.Q.map ((extensionOfScalarsCochain f).map
        (HomologicalComplex.mapBifunctorMap a b (moduleTensorBifunctor.{uR, max uA v} R)
          (ComplexShape.up ℤ))) := by
  have h : (Functor.uncurry.obj T_R.tensor).map
        (Prod.mkHom (DerivedCategory.Q.map a) (DerivedCategory.Q.map b)) ≫
        (T_R.comparison K' L' hK' hL').hom = (T_R.comparison K L hK hL).hom ≫ _ :=
    (Category.assoc _ _ _).trans (T_R.comparison_naturality a b hK hK' hL hL')
  dsimp only [rightComparison]
  rw [← D.functor.map_comp_assoc, h, D.functor.map_comp_assoc, Category.assoc,
    comparisonApp_naturality]

end

attribute [local instance] ModuleCat.liftedModuleMonoidalStruct ModuleCat.liftedModuleMonoidal
  ModuleCat.liftedModuleMonoidalPreadditive in
private instance (R : Type uR) [CommRing R] :
    (KFlatBifunctor.kFlatObjects (moduleTensorBifunctor.{uR, v} R)).IsClosedUnderIsomorphisms :=
  KFlatMonoidal.kFlatObjects_isClosedUnderIsomorphisms (ModuleCat.{max uR v} R)

/-- The localization of the K-flat complexes, `D(R)`. -/
private abbrev kFlatQ (R : Type uR) [CommRing R] :=
  KFlatBifunctor.kFlatComplexQ (moduleTensorBifunctor.{uR, v} R)

/-- The quasi-isomorphisms of K-flat complexes. -/
private abbrev kFlatW (R : Type uR) [CommRing R] :=
  KFlatBifunctor.kFlatComplexQuasiIso (moduleTensorBifunctor.{uR, v} R)

/-- The two functors agree on pairs of K-flat complexes. -/
private def kFlatTensorIso :
    (kFlatQ.{uR, max uA v} R).prod (kFlatQ.{uR, max uA v} R) ⋙
        (D.functor.prod D.functor ⋙ Functor.uncurry.obj T_A.tensor) ≅
      (kFlatQ.{uR, max uA v} R).prod (kFlatQ.{uR, max uA v} R) ⋙
        (Functor.uncurry.obj T_R.tensor ⋙ D.functor) :=
  NatIso.ofComponents (fun X ↦ @asIso _ _ _ _ _ (isIso_leftComparison T_A D X.1.2 X.2.2) ≪≫
      (@asIso _ _ _ _ _ (isIso_rightComparison T_R D X.1.2 X.2.2)).symm) fun {X Y} g ↦ by
    have := isIso_rightComparison T_R D X.1.2 X.2.2
    have := isIso_rightComparison T_R D Y.1.2 Y.2.2
    have h := leftComparison_naturality T_A D g.1.hom g.2.hom X.1.2 Y.1.2 X.2.2 Y.2.2
    have h' := rightComparison_naturality T_R D g.1.hom g.2.hom X.1.2 Y.1.2 X.2.2 Y.2.2
    refine (cancel_mono (rightComparison T_R D Y.1.2 Y.2.2)).1 ?_
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
    exact h.trans (by
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h'.symm))
      rw [IsIso.inv_hom_id_assoc])

/-- **Stacks 068I**.  The isomorphism `(K ⊗ᴸ_R A) ⊗ᴸ_A (L ⊗ᴸ_R A) ≅ (K ⊗ᴸ_R L) ⊗ᴸ_R A` in `D(A)`,
natural in `K, L ∈ D(R)`. -/
@[stacks 068I, no_expose]
def derivedExtensionScalarsTensorIso : DerivedExtensionScalarsTensorIso f T_R T_A D where
  iso := Localization.liftNatIso ((kFlatQ.{uR, max uA v} R).prod (kFlatQ.{uR, max uA v} R))
    ((kFlatW.{uR, max uA v} R).prod (kFlatW.{uR, max uA v} R)) _ _ _ _ (kFlatTensorIso f T_R T_A D)
  comparison K L hK hL := by
    refine ⟨kFlat_extensionOfScalarsCochain hK, kFlat_extensionOfScalarsCochain hL,
      tensorComplexExtendScalarsIso f K L,
      isTensorBaseChangeIso_tensorComplexExtendScalarsIso f K L, ?_⟩
    have := isIso_rightComparison T_R D hK hL
    have h := Localization.liftNatTrans_app
      ((kFlatQ.{uR, max uA v} R).prod (kFlatQ.{uR, max uA v} R))
      ((kFlatW.{uR, max uA v} R).prod (kFlatW.{uR, max uA v} R)) _ _
      (D.functor.prod D.functor ⋙ Functor.uncurry.obj T_A.tensor)
      (Functor.uncurry.obj T_R.tensor ⋙ D.functor) (kFlatTensorIso f T_R T_A D).hom
      (⟨K, hK⟩, ⟨L, hL⟩)
    have h' : leftComparison T_A D hK hL = (leftComparison T_A D hK hL ≫
        inv (rightComparison T_R D hK hL)) ≫ rightComparison T_R D hK hL := by simp
    refine (Category.assoc _ _ _).symm.trans (h'.trans (congrArg (· ≫ _) ?_))
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm.trans h.symm

end CochainComplex.DerivedTensor

end
