/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/TotalComplexComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplex
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexShift

/-! # The two total tensor-product complexes on a ringed site agree

Let `(C, O)` be a ringed site and let `A` and `B` be complexes of sheaves of `O`-modules.
There are two constructions of their total tensor-product complex, and the sections of
Chapter 21 that use them disagree about which:

* `AlgebraicGeometry.RingedSite.tensorTotal` (Section 34, the source of the evaluation map of
  Stacks 0A92 and of the composition map of Stacks 0A91) takes the total complex of the
  double complex of *presheaf* tensor products and sheafifies it degreewise;
* `DCAG.SheafOfModules.Tensor.tensorComplex` (Section 17, the tensor product entering the
  derived tensor product of Stacks 06YU) tensors degreewise *as sheaves* -- that is, sheafifies
  each term -- and takes the total complex afterwards.

Degreewise the first is `sheafify (⨁_{p + q = n} A_p ⊗ B_q)` and the second is
`⨁_{p + q = n} sheafify (A_p ⊗ B_q)`. Sheafification of presheaves of modules is a left
adjoint, so it preserves those coproducts, and the two complexes are canonically isomorphic.
This file records that isomorphism and its naturality in both arguments.

## Main definitions

* `AlgebraicGeometry.RingedSite.tensorTotalIsoTensorComplex`: the comparison isomorphism
  `tensorTotal X A B ≅ ((DCAG.SheafOfModules.Tensor.tensorComplex.{u, u, u} X.O).obj A).obj B`.

## Main results

* `AlgebraicGeometry.RingedSite.tensorTotalIsoTensorComplex_naturality`: the comparison is
  natural in both arguments.
* `AlgebraicGeometry.RingedSite.mapBicomplex_presheafTensorBicomplex`,
  `AlgebraicGeometry.RingedSite.tensorTotalMap_eq_sheafifyTotalMap` and
  `AlgebraicGeometry.RingedSite.mapBifunctorMap_eq_totalMapSheafify`: the two constructions
  are "sheafify then totalise" and "totalise then sheafify" of one presheaf-level bicomplex,
  on objects and on morphisms.

## Implementation notes

All the work is done by `HomologicalComplex₂.TotalMap.totalIso`, which says that an additive
functor preserving the relevant coproducts commutes with the total complex of a bicomplex,
with no finiteness hypothesis on the bicomplex. What this file has to supply is that the two
constructions really are "total then sheafify" and "sheafify then total" *of one and the same
presheaf-level bicomplex*. The sheaf-level double complex
`((SheafOfModules.Tensor.sheafTensor X.O).mapBifunctorHomologicalComplex _ _).obj A |>.obj B`
is literally `HomologicalComplex₂.TotalMap.mapBicomplex` of the presheaf-level one along
`DCAG.SheafOfModules.Tensor.sheafification`, because
`DCAG.SheafOfModules.Tensor.sheafTensor` is by definition the presheaf tensor product of the
underlying presheaves followed by that sheafification. That sheafification is Mathlib's
`PresheafOfModules.sheafification` sealed with `irreducible_def`, whereas
`AlgebraicGeometry.RingedSite.tensorTotal` sheafifies with Mathlib's functor itself. So the
comparison is `HomologicalComplex₂.TotalMap.totalIso` for the sealed sheafification, followed
by the comparison of the two sheafifications that the defining equation
`DCAG.SheafOfModules.Tensor.sheafification_def` provides, and the naturality statement is
`HomologicalComplex₂.TotalMap.totalIso_naturality` together with the naturality of that
comparison.

The map comparison with Section 34's monoidal encoding is checked on the linear maps of
presheaf sections, rather than by normalizing entire bicomplex records. The constructions in
this file use the native `PresheafOfModules.tensorBifunctor`. Naturality is obtained from the
generic totalization theorem by transporting the two map equalities in an abstract category.

The monoidal structure on presheaves of modules and the two `PreservesZeroMorphisms`
instances for the presheaf tensor bifunctor are
`AlgebraicGeometry.RingedSite.presheafOfModulesMonoidalCategory` and the two
`AlgebraicGeometry.RingedSite.curriedTensor*PreservesZeroMorphisms`, switched on here with
`attribute [local instance]`: they stay file-local because
`CommRing ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U)` is a second route to the
`Ring` structure `RingCat` already carries, and re-declaring them here would give the monoidal
structure a second spelling that no later lemma could rewrite across. Sheafification is
additive, and it preserves coproducts because it is a left adjoint.

The universes are the diagonal `RingedSite.{u, u, u}`, which is where
`AlgebraicGeometry.RingedSite.tensorTotal` is stated.

## References

* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0A92](https://stacks.math.columbia.edu/tag/0A92)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry.RingedSite

/-- The totalization comparison `Tot(G(K)) ≅ G(Tot(K))` followed by the comparison
`G(Tot(K)) ≅ G'(Tot(K))` induced by a natural isomorphism `G ≅ G'` is natural in the
bicomplex `K`. -/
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

variable (X : RingedSite.{u, u, u})
  [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

/-- The forgetful functor from sheaves of modules to presheaves of modules preserves zero
morphisms. -/
local instance :
    (SheafOfModules.forget.{u, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

/-- `DCAG.SheafOfModules.Tensor.sheafification`, the sheafification inside the tensor product
of sheaves of modules, preserves coproducts, being a left adjoint. -/
local instance tensorComparisonSheafifyPreservesCoproducts {T : Type} :
    PreservesColimitsOfShape (Discrete T)
      (DCAG.SheafOfModules.Tensor.sheafification.{u, u, u, u} X.O) :=
  (DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.O).leftAdjoint_preservesColimits
    |>.preservesColimitsOfShape

omit [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The presheaf-level double complex of tensor products of the underlying presheaves of two
complexes of sheaves of modules. Both total tensor-product complexes are built from it:
`AlgebraicGeometry.RingedSite.tensorTotal` totalises it and then sheafifies degreewise, while
`DCAG.SheafOfModules.Tensor.tensorComplex` sheafifies it degreewise and then totalises. -/
abbrev presheafTensorBicomplex
    (A B : CochainComplex
      (SheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    HomologicalComplex₂
      (PresheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (((PresheafOfModules.tensorBifunctor.{u, u, u, u, u} X.O.obj).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj
      (((SheafOfModules.forget.{u, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj A)).obj
      (((SheafOfModules.forget.{u, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj B)

variable [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M : SheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O),
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex
      (SheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O)
      (ComplexShape.up ℤ)]

/-- **The two total tensor-product complexes agree.** Sheafifying the total complex of the
double complex of presheaf tensor products gives the same complex as taking the total complex
of the sheafified double complex: `tensorTotal X A B ≅ Tot(A ⊗_O B)`. Degreewise this is the
statement that sheafification, being a left adjoint, commutes with the coproduct
`⨁_{p + q = n} A_p ⊗ B_q`.

It is `HomologicalComplex₂.TotalMap.totalIso` for `DCAG.SheafOfModules.Tensor.sheafification`,
the sheafification inside `DCAG.SheafOfModules.Tensor.sheafTensor`, followed by the comparison
of that sheafification with Mathlib's `PresheafOfModules.sheafification`, the one `tensorTotal`
uses, which the defining equation `DCAG.SheafOfModules.Tensor.sheafification_def` provides. -/
def tensorTotalIsoTensorComplex
    (A B : CochainComplex
      (SheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    tensorTotal X A B ≅ ((DCAG.SheafOfModules.Tensor.tensorComplex.{u, u, u} X.O).obj A).obj B :=
  (HomologicalComplex₂.TotalMap.totalIso (c₁₂ := ComplexShape.up ℤ)
      (DCAG.SheafOfModules.Tensor.sheafification.{u, u, u, u} X.O)
      (presheafTensorBicomplex X A B) ≪≫
    (NatIso.mapHomologicalComplex (eqToIso (DCAG.SheafOfModules.Tensor.sheafification_def X.O))
      (ComplexShape.up ℤ)).app
        ((presheafTensorBicomplex X A B).total (ComplexShape.up ℤ))).symm

/-- Sheafification applied degreewise to a bicomplex of presheaves of modules, along
`DCAG.SheafOfModules.Tensor.sheafification`, the sheafification inside
`DCAG.SheafOfModules.Tensor.sheafTensor`. -/
abbrev sheafifyBicomplex :
    HomologicalComplex₂
        (PresheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⥤
      HomologicalComplex₂ (SheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  ((DCAG.SheafOfModules.Tensor.sheafification.{u, u, u, u} X.O).mapHomologicalComplex
    (ComplexShape.up ℤ)).mapHomologicalComplex (ComplexShape.up ℤ)

variable {A A' B B' : CochainComplex
  (SheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}

/-- The morphism of presheaf-level double complexes induced by morphisms in both factors. -/
abbrev presheafTensorBicomplexMap (f : A ⟶ A') (g : B ⟶ B') :
    presheafTensorBicomplex X A B ⟶ presheafTensorBicomplex X A' B' :=
  (((PresheafOfModules.tensorBifunctor.{u, u, u, u, u} X.O.obj).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map
      (((SheafOfModules.forget.{u, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map f)).app
      (((SheafOfModules.forget.{u, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj B) ≫
    (((PresheafOfModules.tensorBifunctor.{u, u, u, u, u} X.O.obj).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj
        (((SheafOfModules.forget.{u, u, u, u}
            (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj A')).map
          (((SheafOfModules.forget.{u, u, u, u}
              (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).mapHomologicalComplex
            (ComplexShape.up ℤ)).map g)

omit [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ M : SheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O),
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex
      (SheafOfModules.{u, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O)
      (ComplexShape.up ℤ)] in
/-- Section 34's functoriality of the total tensor product is sheafification applied to the
totalisation of the presheaf-level double-complex morphism. -/
theorem tensorTotalMap_eq_sheafifyTotalMap (f : A ⟶ A') (g : B ⟶ B') :
    tensorTotalMap X f g =
      ((PresheafOfModules.sheafification.{u, u, u, u}
        (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)
        (R := DCAG.SheafOfModules.Tensor.ringSheaf X.O)
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
          (HomologicalComplex₂.total.map (presheafTensorBicomplexMap X f g)
            (ComplexShape.up ℤ)) := by
  unfold tensorTotalMap HomologicalComplex.mapBifunctorMap
  apply congrArg (fun morphism =>
    ((PresheafOfModules.sheafification.{u, u, u, u}
      (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)
      (R := DCAG.SheafOfModules.Tensor.ringSheaf X.O)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map
      (HomologicalComplex₂.total.map morphism (ComplexShape.up ℤ)))
  exact HomologicalComplex.hom_ext _ _ fun _ => HomologicalComplex.hom_ext _ _ fun _ =>
    PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext (TensorProduct.ext rfl)

/-- Section 17's functoriality of the total tensor product is the totalisation of the
sheafified presheaf-level double-complex morphism. Unlike
`tensorTotalMap_eq_sheafifyTotalMap` this is not a definitional identity: the sheaf-level
morphism is a composite of two sheafified morphisms where the presheaf-level one is the
sheafification of a composite. The two are identified by `Functor.map_comp` for
sheafification, applied degreewise. -/
theorem mapBifunctorMap_eq_totalMapSheafify (f : A ⟶ A') (g : B ⟶ B') :
    HomologicalComplex.mapBifunctorMap f g
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O)
        (ComplexShape.up ℤ) =
      HomologicalComplex₂.total.map
        ((sheafifyBicomplex X).map (presheafTensorBicomplexMap X f g))
        (ComplexShape.up ℤ) := by
  unfold HomologicalComplex.mapBifunctorMap
  apply congrArg (fun morphism => HomologicalComplex₂.total.map morphism (ComplexShape.up ℤ))
  refine HomologicalComplex.hom_ext _ _ fun _ => HomologicalComplex.hom_ext _ _ fun _ => ?_
  exact ((DCAG.SheafOfModules.Tensor.sheafification.{u, u, u, u} X.O).map_comp _ _).symm

/-- The comparison of the two total tensor-product complexes is natural in both arguments. -/
theorem tensorTotalIsoTensorComplex_naturality (f : A ⟶ A') (g : B ⟶ B') :
    (tensorTotalIsoTensorComplex X A B).inv ≫ tensorTotalMap X f g =
      HomologicalComplex.mapBifunctorMap f g
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O)
          (ComplexShape.up ℤ) ≫ (tensorTotalIsoTensorComplex X A' B').inv := by
  have h := totalIso_trans_mapHomologicalComplex_naturality (c₁₂ := ComplexShape.up ℤ)
    (eqToIso (DCAG.SheafOfModules.Tensor.sheafification_def X.O))
    (presheafTensorBicomplexMap X f g)
  rwa [tensorTotalMap_eq_sheafifyTotalMap X f g, mapBifunctorMap_eq_totalMapSheafify X f g]

end AlgebraicGeometry.RingedSite

end
