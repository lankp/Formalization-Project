/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/RightUnitorNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.DerivedCategories.KoszulSymmetric
public import Mathlib.Algebra.Homology.Monoidal
import Preliminaries.Tags.StacksAttribute

/-!
# The right unit constraint of the derived tensor product is natural

Let `(C, 𝒪)` be a ringed site and let `T` be a derived tensor product on it in the sense of
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct`. The structure sheaf in degree zero is a right
unit for `⊗^𝐋_𝒪`, and `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitIso` provides the
isomorphism `A ⊗^𝐋_𝒪 𝒪 ≅ A` for each object. This file constructs an isomorphism of functors on
`D(𝒪)`:

`- ⊗^𝐋_𝒪 𝒪[0] ≅ 𝟭 D(𝒪)`.

## Main definitions

* `DCAG.DerivedTensor.RingedSite.tensorComplexRightUnitorNatIso`: the right unitor of the
  *total tensor complex*, `Tot(K ⊗_𝒪 𝒪[0]) ≅ K`, naturally in the complex `K`.
* `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitorComparisonNatIso`: the
  right unitor on the images of complexes, `Q K ⊗^𝐋_𝒪 𝒪[0] ≅ Q K`, naturally in `K`.
* `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitorNatIso`: the right unit
  constraint of `⊗^𝐋_𝒪` as a natural isomorphism `- ⊗^𝐋_𝒪 𝒪[0] ≅ 𝟭 D(𝒪)`.

## Main results

* `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitorNatIso_naturality_uncurry`: the
  naturality square of that isomorphism, at a morphism of `D(𝒪)`.
* `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitorNatIso_hom_app_q`: the value
  of that isomorphism at the image of a complex, which is where a computation with it starts.
* `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.comparisonRight_unitObject_naturality`:
  the right K-flat comparison at the unit complex, natural in the left complex.

## Implementation notes

On complexes the right unitor `Tot(K ⊗_𝒪 𝒪[0]) ≅ K` is that of Mathlib's monoidal structure
`HomologicalComplex.monoidalCategory`, for the monoidal structure
`SheafOfModules.monoidalCategorySheafTensor` on `Mod(𝒪)`.

The structure sheaf in degree zero is K-flat (`DCAG.SheafOfModules.isKFlat_single_unit`), so `Q K
⊗^𝐋_𝒪 𝒪[0]` is the class of `Tot(K ⊗_𝒪 𝒪[0])` for every complex `K`. The isomorphism of functors on
complexes that this gives descends to `D(𝒪)`, by `CategoryTheory.Localization.liftNatIso`. No
resolution is chosen.

`tensorComplexWhiskerUnit` is `HomologicalComplex.mapBifunctorMap h (𝟙 𝒪[0])` with its type written
as in the fields of `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct`.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 0FPQ](https://stacks.math.columbia.edu/tag/0FPQ)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped CategoryTheory.Prod

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.DerivedTensor.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K L : CochainComplex (Modules X.O) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

attribute [local instance] _root_.SheafOfModules.monoidalCategorySheafTensor
  _root_.SheafOfModules.symmetricCategorySheafTensor
  _root_.SheafOfModules.monoidalPreadditiveSheafTensor
  _root_.SheafOfModules.monoidalClosedSheafTensor
  _root_.SheafOfModules.preservesColimit_tensorRight_sheafTensor

/-- Tensoring a morphism of complexes with the identity of the structure sheaf in degree zero,
with its type **ascribed** at the total-tensor-complex spelling
`((Tot(- ⊗_𝒪 -)).obj K).obj 𝒪[0]` rather than at `HomologicalComplex.mapBifunctor`. The two
are equal by `rfl`; the ascription is what makes the statements below rewritable. -/
def tensorComplexWhiskerUnit {K K' : CochainComplex (Modules X.O) ℤ} (h : K ⟶ K') :
    ((DCAG.SheafOfModules.Tensor.tensorComplex X.O).obj K).obj (unitComplex X) ⟶
      ((DCAG.SheafOfModules.Tensor.tensorComplex X.O).obj K').obj (unitComplex X) :=
  HomologicalComplex.mapBifunctorMap h (𝟙 (unitComplex X))
    (DCAG.SheafOfModules.Tensor.sheafTensor X.O) (ComplexShape.up ℤ)

/-- **The right unitor of the total tensor complex, naturally in the complex**:
`Tot(K ⊗_𝒪 𝒪[0]) ≅ K`.

This is the right unitor of the monoidal structure of [Stacks, Tag 0FPQ] on complexes of
modules, whose tensor product is the total tensor complex and whose unit is the structure sheaf
in degree zero; naturality is one of the monoidal axioms. -/
def tensorComplexRightUnitorNatIso :
    (DCAG.SheafOfModules.Tensor.tensorComplex X.O).flip.obj (unitComplex X) ≅
      𝟭 (CochainComplex (Modules X.O) ℤ) :=
  (MonoidalCategory.rightUnitorNatIso (CochainComplex (Modules X.O) ℤ) :)

/-- The naturality square of `tensorComplexRightUnitorNatIso`, written out. -/
theorem tensorComplexWhiskerUnit_comp_rightUnitor
    {K K' : CochainComplex (Modules X.O) ℤ} (h : K ⟶ K') :
    tensorComplexWhiskerUnit X h ≫ ((tensorComplexRightUnitorNatIso X).app K').hom =
      ((tensorComplexRightUnitorNatIso X).app K).hom ≫ h :=
  (tensorComplexRightUnitorNatIso X).hom.naturality h

namespace DerivedTensorProduct

variable (T : DerivedTensorProduct X.O)

/-- **The right K-flat comparison at the unit complex is natural in the left complex.** This is
the field `comparisonRight_naturality` with the right morphism taken to be the identity of
`𝒪[0]`, restated at the unit object `𝒪[0]` of `D(𝒪)` and at the ascribed whiskering. -/
theorem comparisonRight_unitObject_naturality
    {K K' : CochainComplex (Modules X.O) ℤ} (h : K ⟶ K') :
    (T.tensor.map (DerivedCategory.Q.map h)).app (unitObject X) ≫
        (T.comparisonRight K' (unitComplex X)
          (DCAG.SheafOfModules.isKFlat_single_unit X.O)).hom =
      (T.comparisonRight K (unitComplex X)
          (DCAG.SheafOfModules.isKFlat_single_unit X.O)).hom ≫
        DerivedCategory.Q.map (tensorComplexWhiskerUnit X h) := by
  have hc := T.comparisonRight_naturality h (𝟙 (unitComplex X))
    (DCAG.SheafOfModules.isKFlat_single_unit X.O)
    (DCAG.SheafOfModules.isKFlat_single_unit X.O)
  rw [DerivedCategory.Q.map_id, (T.tensor.obj (DerivedCategory.Q.obj K')).map_id,
    Category.id_comp] at hc
  exact hc

/-- **The right unit constraint on the image of a complex, naturally in that complex**:
`Q K ⊗^𝐋_𝒪 𝒪[0] ≅ Q K`.

The structure sheaf in degree zero is K-flat, so the right K-flat comparison computes the
derived tensor product with it as the total tensor complex, where the right unitor is that of the
monoidal category of complexes. No K-flat model of `K` is chosen. -/
def rightUnitorComparisonNatIso :
    DerivedCategory.Q ⋙ T.tensor.flip.obj (unitObject X) ≅
      DerivedCategory.Q (C := Modules X.O) :=
  NatIso.ofComponents
    (fun K => T.comparisonRight K (unitComplex X)
        (DCAG.SheafOfModules.isKFlat_single_unit X.O) ≪≫
      DerivedCategory.Q.mapIso ((tensorComplexRightUnitorNatIso X).app K))
    (fun {K K'} h => by
      dsimp only [Functor.comp_map, Functor.flip_obj_map, Iso.trans_hom, Functor.mapIso_hom]
      rw [← Category.assoc, comparisonRight_unitObject_naturality X T h]
      simp only [Category.assoc, ← Functor.map_comp]
      rw [tensorComplexWhiskerUnit_comp_rightUnitor X h])

/-- **The right unit constraint of the derived tensor product, as a natural isomorphism**:
`- ⊗^𝐋_𝒪 𝒪[0] ≅ 𝟭 D(𝒪)`.

`DerivedCategory.Q` is a localization functor at the quasi-isomorphisms, so the natural
isomorphism `rightUnitorComparisonNatIso` on the images of complexes extends uniquely to
`D(𝒪)`. -/
def rightUnitorNatIso :
    T.tensor.flip.obj (unitObject X) ≅ 𝟭 (DerivedModules X.O) :=
  Localization.liftNatIso (DerivedCategory.Q (C := Modules X.O))
    (HomologicalComplex.quasiIso (Modules X.O) (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ T.tensor.flip.obj (unitObject X))
    (DerivedCategory.Q (C := Modules X.O))
    (T.tensor.flip.obj (unitObject X)) (𝟭 _)
    (rightUnitorComparisonNatIso X T)

/-- **The value of the right unit constraint at the image of a complex.** The lift adds nothing
to `rightUnitorComparisonNatIso` at an object of the form `Q K`: there it is the right K-flat
comparison followed by `Q` of the right unitor of complexes. This is the formula a computation
with `rightUnitorNatIso` has to start from, since every object of `D(𝒪)` is isomorphic to some
`Q K`. -/
theorem rightUnitorNatIso_hom_app_q (K : CochainComplex (Modules X.O) ℤ) :
    (T.rightUnitorNatIso X).hom.app (DerivedCategory.Q.obj K) =
      (T.comparisonRight K (unitComplex X)
          (DCAG.SheafOfModules.isKFlat_single_unit X.O)).hom ≫
        DerivedCategory.Q.map ((tensorComplexRightUnitorNatIso X).app K).hom := by
  dsimp only [rightUnitorNatIso, Localization.liftNatIso]
  rw [Localization.liftNatTrans_app]
  simp [Localization.Lifting.iso, rightUnitorComparisonNatIso]

/-- **Naturality of the right unit constraint of `⊗^𝐋_𝒪`, with the tensor product read as a
functor on the product category.** Here `u ⊗ 𝟙 𝒪[0]` is the image of `(u, 𝟙 𝒪[0])` under
`CategoryTheory.Functor.uncurry` of the derived tensor bifunctor. -/
theorem rightUnitorNatIso_naturality_uncurry {A B : DerivedModules X.O} (u : A ⟶ B) :
    (Functor.uncurry.obj T.tensor).map
          ((u ×ₘ 𝟙 (unitObject X)) :
            ((A, unitObject X) : _ × _) ⟶ (B, unitObject X)) ≫
        ((T.rightUnitorNatIso X).app B).hom =
      ((T.rightUnitorNatIso X).app A).hom ≫ u := by
  rw [Functor.uncurry_obj_map, (T.tensor.obj B).map_id, Category.comp_id]
  exact (T.rightUnitorNatIso X).hom.naturality u

end DerivedTensorProduct

end DCAG.DerivedTensor.RingedSite

end
