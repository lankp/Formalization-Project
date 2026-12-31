/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/CechComplexComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.CechComplex

/-!
# Comparison of Čech complexes

Let `U₁ : ι → C₁` and `U₂ : ι → C₂` be families with the same index type, `P₁` and `P₂` presheaves
with values in `A₁` and `A₂`, and `G₁ : A₁ ⥤ B` and `G₂ : A₂ ⥤ B` additive functors. Isomorphisms
`G₁(P₁(inter U₁ x)) ≅ G₂(P₂(inter U₂ x))` for all nonempty tuples `x`, compatible with reindexing,
give an isomorphism `G₁(Č(U₁, P₁)) ≅ G₂(Č(U₂, P₂))` of Čech complexes.

## Main definitions

* `DCAG.CategoryTheory.CechComplex.cechComparisonIso`: the isomorphism if `G₁` and `G₂` preserve
  the products in the Čech complexes.
* `DCAG.CategoryTheory.CechComplex.cechComparisonIsoOfAdditive`: the isomorphism if `ι` is finite.

## Main results

* `DCAG.CategoryTheory.CechComplex.cechComparisonHom_comm_d`: the maps in each degree commute with
  the differentials.

## Implementation notes

The empty tuple is not asked for: for a covering of a scheme by affine open sets the isomorphism
over a nonempty intersection is affine base change, while over the whole scheme it is what is to
be proved.

## References

* [Stacks Project, Tag 01FG](https://stacks.math.columbia.edu/tag/01FG)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v₁ v₂ vA vA' vB u₁ u₂ uA uA' uB

namespace DCAG.CategoryTheory.CechComplex

section Comparison

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {A₁ : Type uA} [Category.{vA} A₁] [Preadditive A₁] [HasProducts.{w} A₁]
  {A₂ : Type uA'} [Category.{vA'} A₂] [Preadditive A₂] [HasProducts.{w} A₂]
  {B : Type uB} [Category.{vB} B] [Preadditive B]
  [HasFiniteProducts C₁] [HasFiniteProducts C₂]
  {ι : Type w} (U₁ : ι → C₁) (U₂ : ι → C₂)
  (P₁ : C₁ᵒᵖ ⥤ A₁) (P₂ : C₂ᵒᵖ ⥤ A₂) (G₁ : A₁ ⥤ B) (G₂ : A₂ ⥤ B)

/-- If `G` preserves the product, then the image of the term of degree `n` of the Čech complex is
the product of the images of the sections over the `inter U₁ x`. -/
def isLimitFanMap (G : A₁ ⥤ B) (n : ℕ)
    [PreservesLimit (Discrete.functor (fun x : Fin (n + 1) → ι ↦ P₁.obj (op (inter U₁ x)))) G] :
    IsLimit (Fan.mk (G.obj (((cechComplexFunctor U₁).obj P₁).X n))
      (fun x ↦ G.map (π U₁ P₁ n x)) :
        Fan fun x : Fin (n + 1) → ι ↦ G.obj (P₁.obj (op (inter U₁ x)))) :=
  isLimitFanMkObjOfIsLimit G _ _ (isLimitFan U₁ P₁ n)

variable (e : ∀ {m : ℕ} (x : Fin (m + 1) → ι),
    G₁.obj (P₁.obj (op (inter U₁ x))) ≅ G₂.obj (P₂.obj (op (inter U₂ x))))
  (h₁ : ∀ n : ℕ, IsLimit (Fan.mk (G₁.obj (((cechComplexFunctor U₁).obj P₁).X n))
      (fun x ↦ G₁.map (π U₁ P₁ n x)) :
        Fan fun x : Fin (n + 1) → ι ↦ G₁.obj (P₁.obj (op (inter U₁ x)))))
  (h₂ : ∀ n : ℕ, IsLimit (Fan.mk (G₂.obj (((cechComplexFunctor U₂).obj P₂).X n))
      (fun x ↦ G₂.map (π U₂ P₂ n x)) :
        Fan fun x : Fin (n + 1) → ι ↦ G₂.obj (P₂.obj (op (inter U₂ x)))))

/-- The map of the terms of degree `n` whose component at `x` is the isomorphism `e x`. -/
def cechComparisonHom (n : ℕ) :
    G₁.obj (((cechComplexFunctor U₁).obj P₁).X n) ⟶
      G₂.obj (((cechComplexFunctor U₂).obj P₂).X n) :=
  (h₂ n).lift (Fan.mk (G₁.obj (((cechComplexFunctor U₁).obj P₁).X n))
    (fun x ↦ G₁.map (π U₁ P₁ n x) ≫ (e x).hom))

/-- The map of the terms of degree `n` whose component at `x` is the inverse of `e x`. -/
def cechComparisonInv (n : ℕ) :
    G₂.obj (((cechComplexFunctor U₂).obj P₂).X n) ⟶
      G₁.obj (((cechComplexFunctor U₁).obj P₁).X n) :=
  (h₁ n).lift (Fan.mk (G₂.obj (((cechComplexFunctor U₂).obj P₂).X n))
    (fun x ↦ G₂.map (π U₂ P₂ n x) ≫ (e x).inv))

omit [Preadditive B] in
/-- The component of `cechComparisonHom` at `x` is `e x`. -/
@[reassoc]
theorem cechComparisonHom_comp_π (n : ℕ) (x : Fin (n + 1) → ι) :
    cechComparisonHom U₁ U₂ P₁ P₂ G₁ G₂ e h₂ n ≫ G₂.map (π U₂ P₂ n x) =
      G₁.map (π U₁ P₁ n x) ≫ (e x).hom :=
  (h₂ n).fac _ ⟨x⟩

omit [Preadditive B] in
/-- The component of `cechComparisonInv` at `x` is the inverse of `e x`. -/
@[reassoc]
theorem cechComparisonInv_comp_π (n : ℕ) (x : Fin (n + 1) → ι) :
    cechComparisonInv U₁ U₂ P₁ P₂ G₁ G₂ e h₁ n ≫ G₁.map (π U₁ P₁ n x) =
      G₂.map (π U₂ P₂ n x) ≫ (e x).inv :=
  (h₁ n).fac _ ⟨x⟩

omit [Preadditive B] in
/-- The composite of `cechComparisonHom` and `cechComparisonInv` is the identity. -/
theorem cechComparisonHom_comp_inv (n : ℕ) :
    cechComparisonHom U₁ U₂ P₁ P₂ G₁ G₂ e h₂ n ≫
        cechComparisonInv U₁ U₂ P₁ P₂ G₁ G₂ e h₁ n = 𝟙 _ := by
  refine (h₁ n).hom_ext fun j ↦ ?_
  obtain ⟨x⟩ := j
  rw [Category.assoc]
  simp only [Fan.mk_π_app]
  rw [cechComparisonInv_comp_π, cechComparisonHom_comp_π_assoc]
  simp

omit [Preadditive B] in
/-- The composite of `cechComparisonInv` and `cechComparisonHom` is the identity. -/
theorem cechComparisonInv_comp_hom (n : ℕ) :
    cechComparisonInv U₁ U₂ P₁ P₂ G₁ G₂ e h₁ n ≫
        cechComparisonHom U₁ U₂ P₁ P₂ G₁ G₂ e h₂ n = 𝟙 _ :=
  cechComparisonHom_comp_inv U₂ U₁ P₂ P₁ G₂ G₁ (fun x ↦ (e x).symm) h₂ h₁ n

/-- The isomorphism of the terms of degree `n`. -/
def cechComparisonIsoDeg (n : ℕ) :
    G₁.obj (((cechComplexFunctor U₁).obj P₁).X n) ≅
      G₂.obj (((cechComplexFunctor U₂).obj P₂).X n) where
  hom := cechComparisonHom U₁ U₂ P₁ P₂ G₁ G₂ e h₂ n
  inv := cechComparisonInv U₁ U₂ P₁ P₂ G₁ G₂ e h₁ n
  hom_inv_id := cechComparisonHom_comp_inv U₁ U₂ P₁ P₂ G₁ G₂ e h₁ h₂ n
  inv_hom_id := cechComparisonInv_comp_hom U₁ U₂ P₁ P₂ G₁ G₂ e h₁ h₂ n

variable (he : ∀ {m m' : ℕ} (x : Fin (m + 1) → ι) (h : Fin (m' + 1) → Fin (m + 1)),
    (e (x ∘ h)).hom ≫ G₂.map (P₂.map (interMap U₂ x h).op) =
      G₁.map (P₁.map (interMap U₁ x h).op) ≫ (e x).hom)

include he in
/-- The maps `cechComparisonHom` commute with the Čech differentials. -/
theorem cechComparisonHom_comm_d [G₁.Additive] [G₂.Additive] (n : ℕ) :
    cechComparisonHom U₁ U₂ P₁ P₂ G₁ G₂ e h₂ n ≫
          G₂.map (((cechComplexFunctor U₂).obj P₂).d n (n + 1)) =
      G₁.map (((cechComplexFunctor U₁).obj P₁).d n (n + 1)) ≫
        cechComparisonHom U₁ U₂ P₁ P₂ G₁ G₂ e h₂ (n + 1) := by
  refine (h₂ (n + 1)).hom_ext fun j ↦ ?_
  obtain ⟨y⟩ := j
  simp only [Fan.mk_π_app, Category.assoc]
  rw [← G₂.map_comp, d_comp_π, cechComparisonHom_comp_π, ← Category.assoc, ← G₁.map_comp,
    d_comp_π]
  rw [G₂.map_sum, G₁.map_sum, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [G₂.map_zsmul, G₁.map_zsmul, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  refine congrArg (fun z ↦ ((-1 : ℤ) ^ (i : ℕ)) • z) ?_
  rw [G₂.map_comp, G₁.map_comp, ← Category.assoc, cechComparisonHom_comp_π, Category.assoc,
    Category.assoc, he y i.succAbove]

include he in
/-- Isomorphisms on the sections over the `inter U x`, compatible with reindexing, give an
isomorphism of the images of the Čech complexes if `G₁` and `G₂` preserve the products in them. -/
def cechComparisonIso [G₁.Additive] [G₂.Additive] :
    (G₁.mapHomologicalComplex (ComplexShape.up ℕ)).obj ((cechComplexFunctor U₁).obj P₁) ≅
      (G₂.mapHomologicalComplex (ComplexShape.up ℕ)).obj ((cechComplexFunctor U₂).obj P₂) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ cechComparisonIsoDeg U₁ U₂ P₁ P₂ G₁ G₂ e h₁ h₂ n) (fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      exact cechComparisonHom_comm_d U₁ U₂ P₁ P₂ G₁ G₂ e h₂ he i)

end Comparison

section Additive

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂]
  {A₁ : Type uA} [Category.{vA} A₁] [Preadditive A₁] [HasProducts.{w} A₁]
  {A₂ : Type uA'} [Category.{vA'} A₂] [Preadditive A₂] [HasProducts.{w} A₂]
  {B : Type uB} [Category.{vB} B] [Preadditive B]
  [HasFiniteProducts C₁] [HasFiniteProducts C₂]
  {ι : Type w} [Finite ι] (U₁ : ι → C₁) (U₂ : ι → C₂)
  (P₁ : C₁ᵒᵖ ⥤ A₁) (P₂ : C₂ᵒᵖ ⥤ A₂) (G₁ : A₁ ⥤ B) (G₂ : A₂ ⥤ B)
  [G₁.Additive] [G₂.Additive]

/-- For a finite index type and additive functors, isomorphisms on the sections over the `inter U
x`, compatible with reindexing, give an isomorphism of the images of the Čech complexes. -/
def cechComparisonIsoOfAdditive
    (e : ∀ {m : ℕ} (x : Fin (m + 1) → ι),
      G₁.obj (P₁.obj (op (inter U₁ x))) ≅ G₂.obj (P₂.obj (op (inter U₂ x))))
    (he : ∀ {m m' : ℕ} (x : Fin (m + 1) → ι) (h : Fin (m' + 1) → Fin (m + 1)),
      (e (x ∘ h)).hom ≫ G₂.map (P₂.map (interMap U₂ x h).op) =
        G₁.map (P₁.map (interMap U₁ x h).op) ≫ (e x).hom) :
    (G₁.mapHomologicalComplex (ComplexShape.up ℕ)).obj ((cechComplexFunctor U₁).obj P₁) ≅
      (G₂.mapHomologicalComplex (ComplexShape.up ℕ)).obj ((cechComplexFunctor U₂).obj P₂) :=
  cechComparisonIso U₁ U₂ P₁ P₂ G₁ G₂ e
    (fun n ↦ isLimitFanMap U₁ P₁ G₁ n) (fun n ↦ isLimitFanMap U₂ P₂ G₂ n) he

end Additive

end DCAG.CategoryTheory.CechComplex
