/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/PullbackComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingModule
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies

/-!
# The map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)`

Let `f : X ⟶ Y` be a morphism of schemes and `a` a right adjoint of
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`.  A comparison `α` of `Lf^*` with derived tensor products gives
the projection formula map `K ⊗ᴸ Rf_*E ⟶ Rf_*(Lf^*K ⊗ᴸ E)`.  When it is invertible, the map

```
Rf_*(Lf^*K ⊗ᴸ a(L)) ≅ K ⊗ᴸ Rf_*(a(L)) ⟶ K ⊗ᴸ L
```

given by the counit of `Rf_* ⊣ a` corresponds to a map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)`.

## Main definitions

* `DCAG.Duality.quasiCoherentDerivedTensorSwap`: the functor `(K₁, K₂) ↦ K₂ ⊗ᴸ K₁` on `D_QCoh(𝒪_Z)`.
* `DCAG.Duality.projectionFormulaMap`: the map `K ⊗ᴸ Rf_*E ⟶ Rf_*(Lf^*K ⊗ᴸ E)`.
* `DCAG.Duality.compareWithPullbackTensor`: the map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)`.

## Main results

* `DCAG.Duality.projectionFormulaMap_naturality`: the projection formula map is natural in both
  variables.
* `DCAG.Duality.homEquiv_symm_compareWithPullbackTensor`: the map `Rf_*(Lf^*K ⊗ᴸ a(L)) ⟶ K ⊗ᴸ L`
  corresponding to `compareWithPullbackTensor`.
* `DCAG.Duality.compareWithPullbackTensor_naturality_left`: the map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` is
  natural in `K`.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0A9S](https://stacks.math.columbia.edu/tag/0A9S)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped CategoryTheory.Prod

universe u

namespace DCAG.Duality

/-- The derived tensor product with its two variables exchanged, `(K₁, K₂) ↦ K₂ ⊗ᴸ K₁`, as a functor
on pairs of objects of `D_QCoh(𝒪_Z)`. -/
abbrev quasiCoherentDerivedTensorSwap (Z : Scheme.{u}) :
    quasiCoherentDerivedCategory Z × quasiCoherentDerivedCategory Z ⥤
      quasiCoherentDerivedCategory Z :=
  CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj (quasiCoherentDerivedTensor Z)

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (α : quasiCoherentDerivedTensorSwap Y ⋙ quasiCoherentDerivedPullback' f ⟶
      (quasiCoherentDerivedPullback' f).prod (quasiCoherentDerivedPullback' f) ⋙
        quasiCoherentDerivedTensorSwap X)

/-! ### The projection formula map -/

/-- **The projection formula map `K ⊗ᴸ Rf_*E ⟶ Rf_*(Lf^*K ⊗ᴸ E)`** on `D_QCoh`, for a natural map
`α` from `Lf^*(K₂ ⊗ᴸ K₁)` to `Lf^*K₂ ⊗ᴸ Lf^*K₁`.  See also [Stacks, Tag 08EU]. -/
def projectionFormulaMap (E : quasiCoherentDerivedCategory X)
    (K : quasiCoherentDerivedCategory Y) :
    ((quasiCoherentDerivedTensor Y).obj K).obj
        ((quasiCoherentDerivedPushforward f hpush).obj E) ⟶
      (quasiCoherentDerivedPushforward f hpush).obj
        (((quasiCoherentDerivedTensor X).obj
          ((quasiCoherentDerivedPullback' f).obj K)).obj E) :=
  CategoryTheory.adjunctionTensorMap
    (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f) hpush)
    (quasiCoherentDerivedTensorSwap Y) (quasiCoherentDerivedTensorSwap X) α E K

/-- The projection formula map is natural in both variables. -/
theorem projectionFormulaMap_naturality {E E' : quasiCoherentDerivedCategory X}
    {K K' : quasiCoherentDerivedCategory Y} (φ : E ⟶ E') (h : K ⟶ K') :
    (((quasiCoherentDerivedTensor Y).map h).app
          ((quasiCoherentDerivedPushforward f hpush).obj E) ≫
        ((quasiCoherentDerivedTensor Y).obj K').map
          ((quasiCoherentDerivedPushforward f hpush).map φ)) ≫
      projectionFormulaMap f hpush α E' K' =
    projectionFormulaMap f hpush α E K ≫
      (quasiCoherentDerivedPushforward f hpush).map
        (((quasiCoherentDerivedTensor X).map
            ((quasiCoherentDerivedPullback' f).map h)).app E ≫
          ((quasiCoherentDerivedTensor X).obj
            ((quasiCoherentDerivedPullback' f).obj K')).map φ) :=
  CategoryTheory.adjunctionTensorMap_natural
    (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f) hpush)
    (quasiCoherentDerivedTensorSwap Y) (quasiCoherentDerivedTensorSwap X) α φ h

/-- The projection formula map is natural in the variable `K`. -/
theorem projectionFormulaMap_naturality_left (E : quasiCoherentDerivedCategory X)
    {K K' : quasiCoherentDerivedCategory Y} (h : K ⟶ K') :
    ((quasiCoherentDerivedTensor Y).map h).app
        ((quasiCoherentDerivedPushforward f hpush).obj E) ≫
      projectionFormulaMap f hpush α E K' =
    projectionFormulaMap f hpush α E K ≫
      (quasiCoherentDerivedPushforward f hpush).map
        (((quasiCoherentDerivedTensor X).map
          ((quasiCoherentDerivedPullback' f).map h)).app E) := by
  simpa using projectionFormulaMap_naturality f hpush α (𝟙 E) h

/-! ### The map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` -/

section Comparison

variable [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
    IsIso (projectionFormulaMap f hpush α E K)]
  {a : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X}
  (adj : quasiCoherentDerivedPushforward f hpush ⊣ a)

/-- **The map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)`** for a right adjoint `a` of `Rf_*`: it corresponds to the
inverse of the projection formula map followed by `K` tensored with the counit `Rf_*(a(L)) ⟶ L`.
See also [Stacks, Tag 0A9S]. -/
def compareWithPullbackTensor (K L : quasiCoherentDerivedCategory Y) :
    ((quasiCoherentDerivedTensor X).obj
        ((quasiCoherentDerivedPullback' f).obj K)).obj (a.obj L) ⟶
      a.obj (((quasiCoherentDerivedTensor Y).obj K).obj L) :=
  adj.homEquiv _ _ (inv (projectionFormulaMap f hpush α (a.obj L) K) ≫
    ((quasiCoherentDerivedTensor Y).obj K).map (adj.counit.app L))

/-- The map `Rf_*(Lf^*K ⊗ᴸ a(L)) ⟶ K ⊗ᴸ L` corresponding to `compareWithPullbackTensor` is the
inverse of the projection formula map followed by `K` tensored with the counit `Rf_*(a(L)) ⟶ L`. -/
theorem homEquiv_symm_compareWithPullbackTensor (K L : quasiCoherentDerivedCategory Y) :
    (adj.homEquiv _ _).symm (compareWithPullbackTensor f hpush α adj K L) =
      inv (projectionFormulaMap f hpush α (a.obj L) K) ≫
        ((quasiCoherentDerivedTensor Y).obj K).map (adj.counit.app L) :=
  (adj.homEquiv _ _).symm_apply_apply _

/-- A commuting square stays commutative when two opposite isomorphisms are inverted. -/
private theorem comp_inv_eq_inv_comp {C : Type*} [Category C] {A B A' B' : C} {p : A ⟶ B}
    {p' : A' ⟶ B'} [IsIso p] [IsIso p'] {u : A ⟶ A'} {v : B ⟶ B'} (h : u ≫ p' = p ≫ v) :
    v ≫ inv p' = inv p ≫ u := by
  rw [IsIso.comp_inv_eq, Category.assoc, h, IsIso.inv_hom_id_assoc]

/-- A square formed with two of the maps `compareWithPullbackTensor` commutes if the square of the
corresponding maps under `Rf_* ⊣ a` does. -/
private theorem comp_compareWithPullbackTensor_eq {K K' L L' : quasiCoherentDerivedCategory Y}
    (u : ((quasiCoherentDerivedTensor X).obj
        ((quasiCoherentDerivedPullback' f).obj K)).obj (a.obj L) ⟶
      ((quasiCoherentDerivedTensor X).obj
        ((quasiCoherentDerivedPullback' f).obj K')).obj (a.obj L'))
    (v : ((quasiCoherentDerivedTensor Y).obj K).obj L ⟶
      ((quasiCoherentDerivedTensor Y).obj K').obj L')
    (h : (quasiCoherentDerivedPushforward f hpush).map u ≫
        inv (projectionFormulaMap f hpush α (a.obj L') K') ≫
          ((quasiCoherentDerivedTensor Y).obj K').map (adj.counit.app L') =
      inv (projectionFormulaMap f hpush α (a.obj L) K) ≫
        ((quasiCoherentDerivedTensor Y).obj K).map (adj.counit.app L) ≫ v) :
    u ≫ compareWithPullbackTensor f hpush α adj K' L' =
      compareWithPullbackTensor f hpush α adj K L ≫ a.map v := by
  apply (adj.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    homEquiv_symm_compareWithPullbackTensor, homEquiv_symm_compareWithPullbackTensor]
  simpa using h

/-- The map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` is natural in `K`. -/
theorem compareWithPullbackTensor_naturality_left {K K' : quasiCoherentDerivedCategory Y}
    (h : K ⟶ K') (L : quasiCoherentDerivedCategory Y) :
    ((quasiCoherentDerivedTensor X).map
          ((quasiCoherentDerivedPullback' f).map h)).app (a.obj L) ≫
        compareWithPullbackTensor f hpush α adj K' L =
      compareWithPullbackTensor f hpush α adj K L ≫
        a.map (((quasiCoherentDerivedTensor Y).map h).app L) := by
  apply comp_compareWithPullbackTensor_eq
  rw [← Category.assoc,
    comp_inv_eq_inv_comp (projectionFormulaMap_naturality_left f hpush α (a.obj L) h),
    Category.assoc]
  exact congrArg (_ ≫ ·) (((quasiCoherentDerivedTensor Y).map h).naturality _).symm

end Comparison

end DCAG.Duality

end
