/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.CompositionNaturality

/-!
# Integral transforms and convolutions as functors of several variables

## Main definitions

* `AlgebraicGeometry.fourierMukaiBifunctor`: the functor $(M, K) \mapsto \Phi_K(M)$.
* `AlgebraicGeometry.convolutionBifunctor`: the functor which sends $(K, K')$ to the convolution
  $\mathbf R(p_{13})_*(\mathbf Lp_{12}^*K \otimes^{\mathbf L} \mathbf Lp_{23}^*K')$.
* `CategoryTheory.ObjectProperty.bifunctorOfMap`: a bifunctor on full subcategories from its
  values on objects and its maps in each variable.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {S X Y Z W : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S) (k : W ⟶ S)
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
  [QuasiCompact h] [QuasiSeparated h] [QuasiCompact k] [QuasiSeparated k]

section Functors

/-- The functor of two variables with values `obj X Y` in a full subcategory, from an action `map`
of pairs of morphisms on the underlying objects. -/
@[simps]
def _root_.CategoryTheory.ObjectProperty.bifunctorOfMap {A B C : Type*} [Category* A] [Category* B]
    [Category* C] {P : ObjectProperty A} {Q : ObjectProperty B} {R : ObjectProperty C}
    (obj : P.FullSubcategory → Q.FullSubcategory → R.FullSubcategory)
    (map : ∀ {X X' : P.FullSubcategory} {Y Y' : Q.FullSubcategory}, (X.obj ⟶ X'.obj) →
      (Y.obj ⟶ Y'.obj) → ((obj X Y).obj ⟶ (obj X' Y').obj))
    (map_id : ∀ X Y, map (𝟙 X.obj) (𝟙 Y.obj) = 𝟙 (obj X Y).obj)
    (map_comp : ∀ {X X' X'' : P.FullSubcategory} {Y Y' Y'' : Q.FullSubcategory}
      (a : X.obj ⟶ X'.obj) (a' : X'.obj ⟶ X''.obj) (b : Y.obj ⟶ Y'.obj) (b' : Y'.obj ⟶ Y''.obj),
      map (a ≫ a') (b ≫ b') = map a b ≫ map a' b') :
    P.FullSubcategory ⥤ Q.FullSubcategory ⥤ R.FullSubcategory where
  obj X :=
    { obj Y := obj X Y
      map b := ObjectProperty.homMk (map (𝟙 X.obj) b.hom)
      map_id Y := by ext; exact map_id X Y
      map_comp b b' := by ext; simp [← map_comp] }
  map a :=
    { app Y := ObjectProperty.homMk (map a.hom (𝟙 Y.obj))
      naturality _ _ b := by ext; simp [← map_comp] }
  map_id X := by ext Y; exact map_id X Y
  map_comp a a' := by ext Y; simp [← map_comp]

omit [QuasiCompact g] [QuasiSeparated g] in
/-- The integral transform $\Phi_K(M)$ as a functor of the complex $M$ and the kernel $K$, on the
complexes with quasi-coherent cohomology. -/
def fourierMukaiBifunctor : QuasicoherentDerivedCategory X ⥤
    QuasicoherentDerivedCategory (pullback f g) ⥤ QuasicoherentDerivedCategory Y :=
  ObjectProperty.bifunctorOfMap
    (fun M K ↦ (quasiCoherentFourierMukai f g K.obj K.property).obj M)
    (fun m u ↦ fourierMukaiMap f g m u) (fun M K ↦ fourierMukaiMap_id f g M.obj K.obj)
    (fun m n u v ↦ fourierMukaiMap_comp f g m n u v)

/-- The convolution of kernels as a functor of both kernels, on the complexes with quasi-coherent
cohomology. -/
def convolutionBifunctor : QuasicoherentDerivedCategory (pullback f g) ⥤
    QuasicoherentDerivedCategory (pullback g h) ⥤ QuasicoherentDerivedCategory (pullback f h) :=
  ObjectProperty.bifunctorOfMap
    (fun K K' ↦ ⟨fourierMukaiConvolution f g h K.obj K'.obj,
      isQuasicoherent_homology_fourierMukaiConvolution f g h K.property K'.property⟩)
    (fun u u' ↦ fourierMukaiConvolutionMap f g h u u')
    (fun K K' ↦ fourierMukaiConvolutionMap_id f g h K.obj K'.obj)
    (fun u v u' v' ↦ fourierMukaiConvolutionMap_comp f g h u v u' v')

end Functors

end AlgebraicGeometry
