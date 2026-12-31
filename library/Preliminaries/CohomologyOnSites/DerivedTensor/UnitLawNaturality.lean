/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/UnitLawNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.DerivedCategories.TotalSingleRowNaturality

/-!
# The unit law of the derived tensor product of a ringed site, and its value on a complex

Let `(C, 𝒪)` be a ringed site and `T` a derived tensor product on it in the sense of
`DCAG.SheafOfModules.DerivedTensorProduct`. The structure sheaf in degree zero is a unit,
`E ⊗^𝐋_𝒪 𝒪[0] ≅ E` (`DCAG.SheafOfModules.DerivedTensorProduct.unitIso`), and its value at the
image of a complex `K` is

`(T.unitIso (Q K)).hom = comparisonRight K 𝒪[0] ≫ Q(Tot(K ⊗_𝒪 𝒪[0]) ≅ K)`,

the comparison `Q K ⊗^𝐋_𝒪 𝒪[0] ≅ Q(Tot(K ⊗_𝒪 𝒪[0]))`, which exists because `𝒪[0]` is K-flat,
followed by `Q` of the unit law on complexes.

## Main definitions

* `DCAG.SheafOfModules.DerivedTensorProduct.unitComparisonNatIso`: the unit law on the images
  of complexes, `Q K ⊗^𝐋_𝒪 𝒪[0] ≅ Q K`, naturally in the complex `K`.
* `DCAG.SheafOfModules.DerivedTensorProduct.unitNatIso`: the unit law as a natural
  isomorphism `- ⊗^𝐋_𝒪 𝒪[0] ≅ 𝟭 D(𝒪)`.

## Main results

* `DCAG.SheafOfModules.tensorComplexUnitIsoFreeSections_hom_naturality`: the unit law on
  complexes, `Tot(K ⊗_𝒪 𝒪[0]) ≅ K`, is natural in `K`.

## Implementation notes

The natural unit law on `D(𝒪)` is `CategoryTheory.Localization.liftNatIso` at the localization
`DerivedCategory.Q`; since `𝒪[0]` is K-flat (`DCAG.SheafOfModules.isKFlat_single_unit`), no
K-flat resolution is chosen.

`DCAG.SheafOfModules.unitModule` and `DCAG.SheafOfModules.unitCochainComplex` are the
structure sheaf read as a module and placed in degree zero, with all three site universes free.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w d

namespace DCAG.SheafOfModules

open AlgebraicGeometry.RingedSite

variable (X : AlgebraicGeometry.RingedSite.{u, v, w})
variable [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-- The structure sheaf of a ringed site, read as the free rank-one sheaf of modules. -/
abbrev unitModule : Modules.{u, v, w} X :=
  _root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf.{u, v, w} X.O)

/-- The structure sheaf of a ringed site placed in degree zero, as a complex. -/
abbrev unitCochainComplex : CochainComplex (Modules.{u, v, w} X) ℤ :=
  (HomologicalComplex.single (Modules.{u, v, w} X) (ComplexShape.up ℤ) 0).obj (unitModule X)

omit [∀ M : Modules.{u, v, w} X,
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)] in
/-- The termwise unit law `p ↦ K^p ⊗_𝒪 𝒪 ≅ K^p` is natural in the complex `K`. -/
theorem rowComplexUnitIsoFreeSections_hom_naturality
    {K K' : CochainComplex (Modules.{u, v, w} X) ℤ} (f : K ⟶ K') :
    CochainComplex.KFlatBifunctor.rowComplexMap
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O) f (unitModule X) ≫
        (rowComplexUnitIsoFreeSections X.O K').hom =
      (rowComplexUnitIsoFreeSections X.O K).hom ≫ f := by
  refine HomologicalComplex.hom_ext _ _ fun p => ?_
  have h := sheafTensorUnitIsoFreeSections_naturality X.O (f.f p)
  rw [Functor.flip_obj_map] at h
  have hp : ∀ (L : CochainComplex (Modules.{u, v, w} X) ℤ) (q : ℤ),
      ((rowComplexUnitIsoFreeSections X.O L).hom).f q =
        (sheafTensorUnitIsoFreeSections X.O (L.X q)).hom ≫ 𝟙 _ := fun _ _ => rfl
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hp, hp, Category.comp_id,
    Category.comp_id]
  exact h

/-- The unit law of the total tensor complex, `Tot(K ⊗_𝒪 𝒪[0]) ≅ K`, is natural in `K`. -/
theorem tensorComplexUnitIsoFreeSections_hom_naturality
    {K K' : CochainComplex (Modules.{u, v, w} X) ℤ} (f : K ⟶ K') :
    HomologicalComplex.mapBifunctorMap f (𝟙 (unitCochainComplex X))
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ) ≫
        (tensorComplexUnitIsoFreeSections X.O K').hom =
      (tensorComplexUnitIsoFreeSections X.O K).hom ≫ f := by
  have key : HomologicalComplex.mapBifunctorMap f (𝟙 (unitCochainComplex X))
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ) ≫
        ((CochainComplex.KFlatBifunctor.totalSingleIso
              (DCAG.SheafOfModules.Tensor.sheafTensor X.O) K' (unitModule X)).hom ≫
          (rowComplexUnitIsoFreeSections X.O K').hom) =
      ((CochainComplex.KFlatBifunctor.totalSingleIso
            (DCAG.SheafOfModules.Tensor.sheafTensor X.O) K (unitModule X)).hom ≫
          (rowComplexUnitIsoFreeSections X.O K).hom) ≫ f := by
    rw [← Category.assoc, CochainComplex.KFlatBifunctor.totalSingleIso_hom_naturality,
      Category.assoc, rowComplexUnitIsoFreeSections_hom_naturality]
    exact (Category.assoc _ _ _).symm
  exact key

namespace DerivedTensorProduct

variable [HasDerivedCategory.{d} (Modules.{u, v, w} X)]

variable (T : DerivedTensorProduct.{u, v, w, d} X)

/-- The comparison of `K ⊗^𝐋 O[0]` with `K` is natural in the complex `K`. -/
theorem unitComparison_naturality {K K' : CochainComplex (Modules.{u, v, w} X) ℤ} (f : K ⟶ K') :
    (T.tensor.map (DerivedCategory.Q.map f)).app
            (DerivedCategory.Q.obj (unitCochainComplex X)) ≫
          ((T.comparisonRight K' (unitCochainComplex X)
              (DCAG.SheafOfModules.isKFlat_single_unit X.O)).hom ≫
            DerivedCategory.Q.map (tensorComplexUnitIsoFreeSections X.O K').hom) =
        ((T.comparisonRight K (unitCochainComplex X)
              (DCAG.SheafOfModules.isKFlat_single_unit X.O)).hom ≫
            DerivedCategory.Q.map (tensorComplexUnitIsoFreeSections X.O K).hom) ≫
          DerivedCategory.Q.map f := by
  have hc := T.comparisonRight_naturality f (𝟙 (unitCochainComplex X))
    (DCAG.SheafOfModules.isKFlat_single_unit X.O)
    (DCAG.SheafOfModules.isKFlat_single_unit X.O)
  rw [DerivedCategory.Q.map_id, (T.tensor.obj (DerivedCategory.Q.obj K')).map_id,
    Category.id_comp] at hc
  have hq : DerivedCategory.Q.map
        (HomologicalComplex.mapBifunctorMap f (𝟙 (unitCochainComplex X))
          (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ)) ≫
      DerivedCategory.Q.map (tensorComplexUnitIsoFreeSections X.O K').hom =
        DerivedCategory.Q.map (tensorComplexUnitIsoFreeSections X.O K).hom ≫
          DerivedCategory.Q.map f :=
    (DerivedCategory.Q.map_comp _ _).symm.trans
      ((congrArg DerivedCategory.Q.map
        (tensorComplexUnitIsoFreeSections_hom_naturality X f)).trans
          (DerivedCategory.Q.map_comp _ _))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun z => z ≫ DerivedCategory.Q.map
    (tensorComplexUnitIsoFreeSections X.O K').hom) hc).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun z => (T.comparisonRight K (unitCochainComplex X)
    (DCAG.SheafOfModules.isKFlat_single_unit X.O)).hom ≫ z) hq).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The unit law on the images of complexes, `Q K ⊗^𝐋_𝒪 𝒪[0] ≅ Q K`, naturally in the
complex `K`: the right K-flat comparison against `𝒪[0]` followed by `Q` of the unit law on
complexes. -/
def unitComparisonNatIso :
    DerivedCategory.Q ⋙
        T.tensor.flip.obj
          ((DerivedCategory.singleFunctor (Modules.{u, v, w} X) 0).obj (unitModule X)) ≅
      DerivedCategory.Q (C := Modules.{u, v, w} X) :=
  NatIso.ofComponents
    (fun K => T.comparisonRight K (unitCochainComplex X)
        (DCAG.SheafOfModules.isKFlat_single_unit X.O) ≪≫
      DerivedCategory.Q.mapIso (tensorComplexUnitIsoFreeSections X.O K))
    (unitComparison_naturality X T)

/-- The unit law of the derived tensor product as a natural isomorphism
`- ⊗^𝐋_𝒪 𝒪[0] ≅ 𝟭 D(𝒪)`, the extension of `unitComparisonNatIso` along the localization
`DerivedCategory.Q`. -/
def unitNatIso :
    T.tensor.flip.obj
        ((DerivedCategory.singleFunctor (Modules.{u, v, w} X) 0).obj (unitModule X)) ≅
      𝟭 (DerivedModules.{u, v, w, d} X) :=
  Localization.liftNatIso (DerivedCategory.Q (C := Modules.{u, v, w} X))
    (HomologicalComplex.quasiIso (Modules.{u, v, w} X) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙
      T.tensor.flip.obj
        ((DerivedCategory.singleFunctor (Modules.{u, v, w} X) 0).obj (unitModule X)))
    (DerivedCategory.Q (C := Modules.{u, v, w} X))
    (T.tensor.flip.obj
      ((DerivedCategory.singleFunctor (Modules.{u, v, w} X) 0).obj (unitModule X)))
    (𝟭 _) (T.unitComparisonNatIso X)

end DerivedTensorProduct

end DCAG.SheafOfModules

end
