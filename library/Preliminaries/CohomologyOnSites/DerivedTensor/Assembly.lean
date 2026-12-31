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
# Assembling the derived tensor product from its comparison data

This file fills every field of `DCAG.SheafOfModules.DerivedTensorProduct` except the shift
coherence, the two exactness fields and the commutation of the canonical map with the shifts,
which are taken as hypotheses here and supplied elsewhere.

All three comparison isomorphisms of the structure — the two-sided one and the two one-sided
ones — are the *same* morphism `DCAG.SheafOfModules.toTensor`, promoted to an isomorphism by
whichever K-flatness hypothesis is available. Consequently the four equations relating them
(`comparisonRight_eq_comparison`, `comparisonLeft_eq_comparison`,
`toTensor_eq_comparisonRight`, `toTensor_eq_comparisonLeft`) hold by definition, and the three
naturality statements are all the single naturality of `toTensor`. That is the point of
`DCAG.SheafOfModules.toTensor_comp_of_kFlat`: the canonical map is pinned down by its
behaviour on an arbitrary map out of a K-flat complex, not by a choice.

## Main definitions

* `DCAG.SheafOfModules.toTensorCurried`: the canonical map `DCAG.SheafOfModules.toTensor` as
  a natural transformation of curried bifunctors on complexes.
* `DCAG.SheafOfModules.derivedTensorProductOfExact`: the assembled datum.

## Implementation notes

`CategoryTheory.IsIso` is a `Prop`, so the two isomorphism structures obtained from the two
different K-flatness hypotheses are the same term by proof irrelevance; that is why
`comparisonLeft_eq_comparison` is `rfl`.

The naturality fields of the structure spell the induced map of total tensor complexes as
`HomologicalComplex.mapBifunctorMap f g`, whereas `toTensor_naturality` spells it as the
composite of the two one-variable images; the generic
`HomologicalComplex.mapBifunctorMap_eq_map₂_comp` converts between them.

Those fields are proved by a tactic acting on the structure's own already-elaborated field
type, never through an intermediate lemma restating it. That is deliberate: a statement which
mixes the two spellings of a map of total tensor complexes needs the equality of the two
spellings of its *source and target* as well, and establishing that from scratch unfolds the
total complex and its direct sums. Working on the structure's own field type, those types are
already fixed, so only the equality of the two morphisms remains and the generic lemma
supplies it.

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

/-- The canonical map `Q K ⊗^L Q L ⟶ Q Tot(K ⊗_O L)` of Stacks 0FPH,
`DCAG.SheafOfModules.toTensor`, as a natural transformation of curried bifunctors on
complexes. -/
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
