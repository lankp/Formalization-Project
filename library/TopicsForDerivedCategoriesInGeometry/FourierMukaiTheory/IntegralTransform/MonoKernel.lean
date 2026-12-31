/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHom
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Transport
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperShriekPullback

/-!
# Integral transforms over a monomorphism are tensor products

For a monomorphism `f : Y ⟶ Z` of algebraic spaces the two projections `Y ×_Z Y ⟶ Y` agree and are
isomorphisms.  A kernel on `Y ×_Z Y` is therefore the pullback of an object `N ∈ D(𝒪_Y)`, and its
integral transform is `- ⊗^L N`.  For `N = 𝒪_Y[n]` this is the shift by `n`.

## Main definitions

* `DCAG.IntegralTransform.transformOverPullFstIso`: `Φ_{Lp₁^*N} ≅ - ⊗^L N` over a
  monomorphism.
* `DCAG.IntegralTransform.transformOverMapIso`: isomorphic kernels have isomorphic
  transforms.
* `DCAG.IntegralTransform.tensorRightUnitorOfBraiding`: `- ⊗^L 𝒪 ≅ 𝟭`.
* `DCAG.IntegralTransform.tensorShiftIso`: `- ⊗^L N[n] ≅ (- ⊗^L N)[n]`.
* `DCAG.IntegralTransform.tensorBiprodIso`: `- ⊗^L (M ⊞ N) ≅ (- ⊗^L M) ⊞ (- ⊗^L N)`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0FPT.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Tensor

variable (X : AlgebraicSpaces B S hS)

/-- **The right unit law of `⊗^L`**, `- ⊗^L 𝒪_X ≅ 𝟭`: the left unit law
(`IntegralTransform.tensorLeftUnitor`) through the braiding (Stacks 0FPT). -/
def tensorRightUnitorOfBraiding : (tensor X).flip.obj (structureObj X) ≅ 𝟭 (D B S hS X) :=
  ((tensorBraiding X).app (structureObj X)).symm ≪≫ tensorLeftUnitor X

variable {X}

/-- `- ⊗^L N[n] ≅ (- ⊗^L N)[n]`, as functors: the compatibility of `⊗^L` with the shifts in its
second variable is natural in the first. -/
def tensorShiftIso (N : D B S hS X) (n : ℤ) :
    (tensor X).flip.obj (N⟦n⟧) ≅ (tensor X).flip.obj N ⋙ shiftFunctor (D B S hS X) n :=
  NatIso.ofComponents (fun E ↦ (((tensor X).obj E).commShiftIso n).app N) fun a ↦
    have : NatTrans.CommShift ((tensor X).map a) ℤ :=
      (smallEtaleDerivedTensorProduct B S hS X).commShift₂.commShift_map a
    (NatTrans.shift_app_comm ((tensor X).map a) n N).symm

/-- The derived tensor product is additive in its second variable, as a functor to the category of
endofunctors of `D(𝒪_X)`. -/
instance additive_tensor_flip : (tensor X).flip.Additive where
  map_add {_ _ f g} := by
    ext E
    exact ((tensor X).obj E).map_add

/-- `- ⊗^L (M ⊞ N) ≅ (- ⊗^L M) ⊞ (- ⊗^L N)`, as functors. -/
def tensorBiprodIso (M N : D B S hS X) :
    (tensor X).flip.obj (M ⊞ N) ≅ (tensor X).flip.obj M ⊞ (tensor X).flip.obj N :=
  have := preservesBinaryBiproduct_of_preservesBiproduct (tensor X).flip M N
  (tensor X).flip.mapBiprod M N

end Tensor

/-- Isomorphic kernels have isomorphic integral transforms. -/
def transformOverMapIso {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z)
    {K K' : D B S hS (pullback g₁ g₂)} (e : K ≅ K') :
    transformOver g₁ g₂ K ≅ transformOver g₁ g₂ K' :=
  spanTransformMapIso _ _ e

/-- The isomorphism of transforms induced by an isomorphism of kernels is the transformation induced
by its morphism. -/
@[simp]
theorem transformOverMapIso_hom {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z)
    {K K' : D B S hS (pullback g₁ g₂)} (e : K ≅ K') :
    (transformOverMapIso g₁ g₂ e).hom = transformOverMap g₁ g₂ e.hom :=
  rfl

/-- An isomorphism of kernels on `Y₁ ×_Z Y₂` induces an isomorphism of transforms. -/
instance instIsIsoTransformOverMap {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z)
    {K K' : D B S hS (pullback g₁ g₂)} (w : K ⟶ K') [IsIso w] :
    IsIso (transformOverMap g₁ g₂ w) := by
  rw [← asIso_hom w, ← transformOverMapIso_hom]
  infer_instance

section Mono

variable {Y Z : AlgebraicSpaces B S hS} (f : Y ⟶ Z) [Mono f]

/-- **An integral transform over a monomorphism `f : Y ⟶ Z` is a tensor product**: for
`N ∈ D(𝒪_Y)` and the projection `p₁ : Y ×_Z Y ⟶ Y`, which is an isomorphism equal to the second
projection, `Φ_{Lp₁^*N} ≅ - ⊗^L N`. -/
def transformOverPullFstIso (N : D B S hS Y) :
    transformOver f f ((pull (pullback.fst f f)).obj N) ≅ (tensor Y).flip.obj N :=
  eqToIso (by rw [transformOver, ← fst_eq_snd_of_mono_eq f, Category.comp_id]) ≪≫
    spanTransformPullIso (pullback.fst f f) (𝟙 Y) (𝟙 Y) N ≪≫
    Functor.isoWhiskerRight ((DerivedPullbackComposition.canonical B S hS).idIso Y) _ ≪≫
      Functor.leftUnitor _ ≪≫
    Functor.isoWhiskerLeft ((tensor Y).flip.obj N)
      ((BaseChange.pullPseudofunctor B S hS).pushId Y) ≪≫ Functor.rightUnitor _

end Mono

end DCAG.IntegralTransform
