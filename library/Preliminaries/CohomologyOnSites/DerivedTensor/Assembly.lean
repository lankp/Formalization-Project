/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Assembly.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.CohomologyOnSites.DerivedTensor.ToOrdinaryTensor
import Preliminaries.Tags.StacksAttribute

/-!
# The derived tensor product from its comparison map

A derived tensor product on a ringed site (`DCAG.SheafOfModules.DerivedTensorProduct`) consists of a
bifunctor on the derived category, exact in each variable and compatible with the shifts, and of a
natural map `K ⊗^L L ⟶ Tot(K ⊗ L)` that is an isomorphism if one of the two complexes is K-flat.
This file builds it from `DCAG.SheafOfModules.derivedTensorBifunctor` and
`DCAG.SheafOfModules.toTensor`. The exactness and the compatibility with the shifts are hypotheses
here; `DCAG.SheafOfModules.canonicalDerivedTensorProduct` supplies them.

The comparison isomorphisms of the structure, for a K-flat complex on the left, on the right or on
both sides, are all the map `DCAG.SheafOfModules.toTensor`.

## Main definitions

* `DCAG.SheafOfModules.toTensorCurried`: the canonical map `DCAG.SheafOfModules.toTensor` as
  a natural transformation of curried bifunctors on complexes.
* `DCAG.SheafOfModules.derivedTensorProductOfExact`: the assembled datum.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe c u d

namespace DCAG.SheafOfModules

variable (X : AlgebraicGeometry.RingedSite.{c, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} X.O).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{c, u, u, u, u} X.O).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, u, u} X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]
  [HasDerivedCategory.{d}
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{c, u, u} X.O))]

attribute [local instance] derivedTensorBifunctorLifting

/-- The canonical map `Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)`, `DCAG.SheafOfModules.toTensor`, as a natural
transformation of curried bifunctors on complexes ([Stacks, Tag 0FPH]). -/
def toTensorCurried :
    DerivedCategory.Q ⋙ derivedTensorBifunctor X ⋙
        (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      DCAG.SheafOfModules.Tensor.tensorComplex X.O ⋙
        (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q :=
  DCAG.DerivedTensor.curriedToTotal DerivedCategory.Q (derivedTensorBifunctor X)
    (DCAG.SheafOfModules.Tensor.tensorComplex X.O) (toTensor X)
    (fun f L ↦ by
      have h := toTensor_naturality X f (𝟙 L)
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h
      exact h)
    (fun K _ _ g ↦ by
      have h := toTensor_naturality X (𝟙 K) g
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
      exact h)

/-- The components of `toTensorCurried X` are the maps `toTensor X K L`. -/
@[simp]
theorem toTensorCurried_app_app
    (K L : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) :
    ((toTensorCurried X).app K).app L = toTensor X K L :=
  rfl

/-- The comparison `toTensor` is natural in both complexes, for the map of total complexes that the
interface uses. -/
theorem toTensor_naturality_mapBifunctorMapReg {K K' L L' : CochainComplex
      (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    ((derivedTensorBifunctor X).map (DerivedCategory.Q.map f)).app (DerivedCategory.Q.obj L) ≫
        ((derivedTensorBifunctor X).obj (DerivedCategory.Q.obj K')).map (DerivedCategory.Q.map g) ≫
        toTensor X K' L' =
      toTensor X K L ≫ DerivedCategory.Q.map (HomologicalComplex.mapBifunctorMapReg f g
        (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ)) := by
  refine (toTensor_naturality X f g).trans ?_
  congr 2
  exact HomologicalComplex.mapBifunctorMap_eq_map₂_comp
    (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ) f g

/-- The derived tensor product assembled from the given shift coherence, exactness and
commutation of the canonical map with the shifts, with its canonical natural map to the total
tensor product and one-sided K-flat comparisons. -/
def derivedTensorProductOfExact
    (hcs : (derivedTensorBifunctor X).CommShift₂Int)
    (hel : ∀ M, letI := hcs.commShiftFlipObj M;
      ((derivedTensorBifunctor X).flip.obj M).IsTriangulated)
    (her : ∀ N, letI := hcs.commShiftObj N; ((derivedTensorBifunctor X).obj N).IsTriangulated)
    (hts : letI := hcs
      letI : (DCAG.SheafOfModules.Tensor.tensorComplex X.O).CommShift₂Int :=
        Functor.map₂HomologicalComplexReg_commShift₂Int _
      NatTrans.CommShift₂Int (toTensorCurried X)) :
    DerivedTensorProduct.{c, u, u, d} X :=
  { tensor := derivedTensorBifunctor X
    comparison := fun K L _ hL ↦
      @asIso _ _ _ _ _ (isIso_toTensor_of_kFlat_right X K L hL)
    comparison_naturality := fun f g _ _ _ _ ↦ toTensor_naturality_mapBifunctorMapReg X f g
    comparisonRight := fun K L hL ↦
      @asIso _ _ _ _ _ (isIso_toTensor_of_kFlat_right X K L hL)
    comparisonRight_naturality := fun f g _ _ ↦ toTensor_naturality_mapBifunctorMapReg X f g
    comparisonRight_eq_comparison := fun _ _ _ _ ↦ rfl
    comparisonLeft := fun K L hK ↦
      @asIso _ _ _ _ _ (isIso_toTensor_of_kFlat_left X K L hK)
    comparisonLeft_naturality := fun f g _ _ ↦ toTensor_naturality_mapBifunctorMapReg X f g
    comparisonLeft_eq_comparison := fun _ _ _ _ ↦ rfl
    toTensor := toTensor X
    toTensor_naturality := fun f g ↦ toTensor_naturality_mapBifunctorMapReg X f g
    toTensor_eq_comparisonRight := fun _ _ _ ↦ rfl
    toTensor_eq_comparisonLeft := fun _ _ _ ↦ rfl
    commShift₂ := hcs
    exact_left := hel
    exact_right := her
    toTensor_commShift₂ := hts }

end DCAG.SheafOfModules

end
