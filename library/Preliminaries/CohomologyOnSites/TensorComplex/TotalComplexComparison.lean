/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/TotalComplexComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexShift

/-!
# The two constructions of the total tensor product agree

Let `(C, O)` be a ringed site and let `A`, `B` be complexes of `O`-modules. The double complex of
the presheaf tensor products `A^p ⊗ B^q` gives a total tensor product in two ways:
`AlgebraicGeometry.RingedSite.tensorTotal` is the sheafification of its total complex, and
`DCAG.SheafOfModules.Tensor.tensorComplex` is the total complex of its sheafification. The two
complexes are isomorphic, because sheafification commutes with direct sums.

## Main definitions

* `AlgebraicGeometry.RingedSite.presheafTensorBicomplex`: the double complex of the presheaf tensor
  products.
* `AlgebraicGeometry.RingedSite.tensorTotalIsoTensorComplex`: the isomorphism between the two
  complexes.

## Main results

* `AlgebraicGeometry.RingedSite.tensorTotalIsoTensorComplex_naturality`: the isomorphism is natural
  in `A` and `B`.

## References

* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.RingedSite

/-- Let `α : G ≅ G'` be an isomorphism of additive functors that preserve the direct sums in
question. The isomorphisms `Tot(G(K)) ≅ G(Tot(K)) ≅ G'(Tot(K))` are natural in the double complex
`K`. -/
private lemma totalIso_trans_mapHomologicalComplex_naturality
    {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    {I₁ I₂ I₁₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c₁₂ : ComplexShape I₁₂}
    [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] {G G' : C ⥤ D} [G.Additive] [G'.Additive]
    [∀ n : I₁₂, PreservesColimitsOfShape (Discrete ↥(ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n})) G]
    (α : G ≅ G') {K L : HomologicalComplex₂ C c₁ c₂} [K.HasTotal c₁₂] [L.HasTotal c₁₂]
    [(HomologicalComplex₂.TotalMap.mapBicomplex G K).HasTotal c₁₂]
    [(HomologicalComplex₂.TotalMap.mapBicomplex G L).HasTotal c₁₂] (φ : K ⟶ L) :
    (HomologicalComplex₂.TotalMap.totalIso G K ≪≫
        (NatIso.mapHomologicalComplex α c₁₂).app (K.total c₁₂)).hom ≫
      (G'.mapHomologicalComplex c₁₂).map (HomologicalComplex₂.total.map φ c₁₂) =
    HomologicalComplex₂.total.map
        (((G.mapHomologicalComplex c₂).mapHomologicalComplex c₁).map φ) c₁₂ ≫
      (HomologicalComplex₂.TotalMap.totalIso G L ≪≫
        (NatIso.mapHomologicalComplex α c₁₂).app (L.total c₁₂)).hom := by
  simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [← NatTrans.naturality, reassoc_of% (HomologicalComplex₂.TotalMap.totalIso_naturality G K φ)]

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})

/-- The double complex of the presheaf tensor products `A^p ⊗ B^q`. -/
abbrev presheafTensorBicomplex
    (A B : CochainComplex (SheafOfModules.{u, u, u, u} (ringSheaf X.O)) ℤ) :
    HomologicalComplex₂ (PresheafOfModules.{u, u, u, u} (ringSheaf X.O).obj)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (((PresheafOfModules.tensorBifunctor.{u, u, u, u, u} X.O.obj).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj (underlyingPresheafComplex X A)).obj
      (underlyingPresheafComplex X B)

variable {A A' B B' : CochainComplex (SheafOfModules.{u, u, u, u} (ringSheaf X.O)) ℤ}

/-- The morphism of double complexes of presheaf tensor products induced by morphisms `A ⟶ A'` and
`B ⟶ B'`. -/
abbrev presheafTensorBicomplexMap (f : A ⟶ A') (g : B ⟶ B') :
    presheafTensorBicomplex X A B ⟶ presheafTensorBicomplex X A' B' :=
  (((PresheafOfModules.tensorBifunctor.{u, u, u, u, u} X.O.obj).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map
      (((SheafOfModules.forget.{u, u, u, u} (ringSheaf X.O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map f)).app (underlyingPresheafComplex X B) ≫
    (((PresheafOfModules.tensorBifunctor.{u, u, u, u, u} X.O.obj).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj (underlyingPresheafComplex X A')).map
        (((SheafOfModules.forget.{u, u, u, u} (ringSheaf X.O)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map g)

/-- The morphism `tensorTotalMap f g` is the sheafification of the morphism of total complexes that
`presheafTensorBicomplexMap f g` induces. -/
theorem tensorTotalMap_eq_sheafifyTotalMap (f : A ⟶ A') (g : B ⟶ B') :
    tensorTotalMap X f g =
      ((PresheafOfModules.sheafification.{u, u, u, u} (R₀ := (ringSheaf X.O).obj)
        (R := ringSheaf X.O) (𝟙 (ringSheaf X.O).obj)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
          (HomologicalComplex₂.total.map (presheafTensorBicomplexMap X f g)
            (ComplexShape.up ℤ)) := by
  unfold tensorTotalMap HomologicalComplex.mapBifunctorMap
  apply congrArg (fun φ ↦ ((PresheafOfModules.sheafification.{u, u, u, u}
    (R₀ := (ringSheaf X.O).obj) (R := ringSheaf X.O)
    (𝟙 (ringSheaf X.O).obj)).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex₂.total.map φ (ComplexShape.up ℤ)))
  exact HomologicalComplex.hom_ext _ _ fun _ ↦ HomologicalComplex.hom_ext _ _ fun _ ↦
    PresheafOfModules.hom_ext fun _ ↦ ModuleCat.hom_ext (TensorProduct.ext rfl)

variable [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The sheafification, applied to each term of a double complex of presheaves of modules. -/
abbrev sheafifyBicomplex :
    HomologicalComplex₂ (PresheafOfModules.{u, u, u, u} (ringSheaf X.O).obj)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⥤
      HomologicalComplex₂ (SheafOfModules.{u, u, u, u} (ringSheaf X.O))
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  ((sheafification.{u, u, u, u} X.O).mapHomologicalComplex
    (ComplexShape.up ℤ)).mapHomologicalComplex (ComplexShape.up ℤ)

variable [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M : SheafOfModules.{u, u, u, u} (ringSheaf X.O),
    ((sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (SheafOfModules.{u, u, u, u} (ringSheaf X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor.{u, u, u, u, u} X.O) (ComplexShape.up ℤ)]

variable (A B) in
/-- The isomorphism from the sheafification of the total complex of the presheaf tensor products
`A^p ⊗ B^q` to the total complex of the sheaf tensor products `A^p ⊗_O B^q`. -/
def tensorTotalIsoTensorComplex :
    tensorTotal X A B ≅ ((tensorComplex.{u, u, u} X.O).obj A).obj B :=
  (HomologicalComplex₂.TotalMap.totalIso (c₁₂ := ComplexShape.up ℤ)
      (sheafification.{u, u, u, u} X.O) (presheafTensorBicomplex X A B) ≪≫
    (NatIso.mapHomologicalComplex (eqToIso (sheafification_def X.O)) (ComplexShape.up ℤ)).app
      ((presheafTensorBicomplex X A B).total (ComplexShape.up ℤ))).symm

/-- The morphism of total complexes of sheaf tensor products induced by `f` and `g` is the one that
the sheafification of `presheafTensorBicomplexMap f g` induces. -/
theorem mapBifunctorMap_eq_totalMapSheafify (f : A ⟶ A') (g : B ⟶ B') :
    HomologicalComplex.mapBifunctorMap f g (sheafTensor.{u, u, u, u, u} X.O)
        (ComplexShape.up ℤ) =
      HomologicalComplex₂.total.map ((sheafifyBicomplex X).map (presheafTensorBicomplexMap X f g))
        (ComplexShape.up ℤ) :=
  congrArg (fun φ ↦ HomologicalComplex₂.total.map φ (ComplexShape.up ℤ))
    (HomologicalComplex.hom_ext _ _ fun _ ↦ HomologicalComplex.hom_ext _ _ fun _ ↦
      ((sheafification.{u, u, u, u} X.O).map_comp _ _).symm)

/-- The isomorphism `tensorTotalIsoTensorComplex` is natural in `A` and `B`. -/
theorem tensorTotalIsoTensorComplex_naturality (f : A ⟶ A') (g : B ⟶ B') :
    (tensorTotalIsoTensorComplex X A B).inv ≫ tensorTotalMap X f g =
      HomologicalComplex.mapBifunctorMap f g (sheafTensor.{u, u, u, u, u} X.O)
          (ComplexShape.up ℤ) ≫ (tensorTotalIsoTensorComplex X A' B').inv := by
  have h := totalIso_trans_mapHomologicalComplex_naturality (c₁₂ := ComplexShape.up ℤ)
    (eqToIso (sheafification_def X.O)) (presheafTensorBicomplexMap X f g)
  rwa [tensorTotalMap_eq_sheafifyTotalMap X f g, mapBifunctorMap_eq_totalMapSheafify X f g]

end AlgebraicGeometry.RingedSite

end
