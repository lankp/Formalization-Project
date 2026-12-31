/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/CoproductComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Preliminaries.DerivedCategories.Elementary

/-!
# Exact functors and coproducts

Let `R : C ⥤ D` be an exact functor of pretriangulated categories, and let `Xⱼ ⟶ Yⱼ ⟶ Zⱼ ⟶ Xⱼ⟦1⟧` be
distinguished triangles. If the morphisms `∐ⱼ R(Xⱼ) ⟶ R(∐ⱼ Xⱼ)` and `∐ⱼ R(Zⱼ) ⟶ R(∐ⱼ Zⱼ)` are
isomorphisms, then so is `∐ⱼ R(Yⱼ) ⟶ R(∐ⱼ Yⱼ)`. The morphism is
`CategoryTheory.Limits.sigmaComparison`.

## Main definitions

* `CategoryTheory.Pretriangulated.coproductTriangle`: the coproduct of a family of triangles.
* `CategoryTheory.Pretriangulated.coproductMapTriangle`: the coproduct of the images of the
  triangles.
* `CategoryTheory.Pretriangulated.coproductMapTriangleHom`: the morphism between the coproduct of
  the images and the image of the coproduct.

## Main results

* `CategoryTheory.Limits.sigmaComparison_naturality`, `CategoryTheory.Limits.sigmaComparison_comp`:
  the comparison morphism is natural and compatible with composition.
* `CategoryTheory.Pretriangulated.coproductTriangle_distinguished`: a coproduct of distinguished
  triangles is distinguished.
* `CategoryTheory.Pretriangulated.isIso_sigmaComparison_of_distTriang`: the statement above.
* `CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_isIso_sigmaComparison`: a functor
  preserves coproducts if all comparison morphisms are isomorphisms.

## Implementation notes

The objects `(R.mapTriangle.obj (T j)).obj₁` and `R.obj (T j).obj₁` are equal by definition, but not
for `rw`. The triangle `coproductMapTriangle` is therefore written with the second form.

## References

* [Stacks Project, Tag 0CRG](https://stacks.math.columbia.edu/tag/0CRG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v v' u u' v'' u''

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] (R : C ⥤ D) {J : Type w}

/-- The comparison morphism `∐ⱼ R(Xⱼ) ⟶ R(∐ⱼ Xⱼ)` is natural. -/
theorem sigmaComparison_naturality {X Y : J → C} (φ : ∀ j, X j ⟶ Y j)
    [HasCoproduct X] [HasCoproduct Y] [HasCoproduct fun j ↦ R.obj (X j)]
    [HasCoproduct fun j ↦ R.obj (Y j)] :
    (Limits.Sigma.map fun j ↦ R.map (φ j)) ≫ sigmaComparison R Y
      = sigmaComparison R X ≫ R.map (Limits.Sigma.map φ) := by
  refine Sigma.hom_ext _ _ fun j ↦ ?_
  simp only [Sigma.ι_map_assoc, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc]
  rw [← R.map_comp, ← R.map_comp, Limits.Sigma.ι_map]

/-- If the comparison morphism of a family is an isomorphism, then the functor preserves its
coproduct. -/
theorem preservesColimit_discreteFunctor_of_isIso_sigmaComparison
    (X : J → C) [HasCoproduct X] [HasCoproduct fun j ↦ R.obj (X j)]
    (h : IsIso (sigmaComparison R X)) :
    PreservesColimit (Discrete.functor X) R :=
  have := h
  PreservesCoproduct.of_iso_comparison R X

/-- If a functor preserves the coproduct of a family, then the comparison morphism is an
isomorphism. -/
theorem isIso_sigmaComparison_of_preservesColimit
    (X : J → C) [HasCoproduct X] [HasCoproduct fun j ↦ R.obj (X j)]
    (h : PreservesColimit (Discrete.functor X) R) :
    IsIso (sigmaComparison R X) :=
  have := h
  inferInstance

/-- If the comparison morphisms of all families with index set `J` are isomorphisms, then the
functor preserves coproducts with index set `J`. -/
theorem preservesColimitsOfShape_discrete_of_isIso_sigmaComparison
    [HasCoproductsOfShape J C] [HasCoproductsOfShape J D]
    (h : ∀ X : J → C, IsIso (sigmaComparison R X)) :
    PreservesColimitsOfShape (Discrete J) R where
  preservesColimit {K} :=
    have := preservesColimit_discreteFunctor_of_isIso_sigmaComparison R
      (K.obj ∘ Discrete.mk) (h _)
    preservesColimit_of_iso_diagram R (Discrete.natIsoFunctor (F := K)).symm

/-! ### The comparison morphism of a composite -/

section Comp

variable {E : Type u''} [Category.{v''} E] (S : D ⥤ E)

/-- The images under a composite have a coproduct if the iterated images have one. -/
instance hasCoproduct_comp_obj (X : J → C) [HasCoproduct fun j ↦ S.obj (R.obj (X j))] :
    HasCoproduct fun j ↦ (R ⋙ S).obj (X j) :=
  inferInstanceAs (HasCoproduct fun j ↦ S.obj (R.obj (X j)))

/-- The comparison morphism of a composite `R ⋙ S` is the composite of the one of `S` and the image
under `S` of the one of `R`. -/
theorem sigmaComparison_comp (X : J → C) [HasCoproduct X]
    [HasCoproduct fun j ↦ R.obj (X j)] [HasCoproduct fun j ↦ S.obj (R.obj (X j))] :
    sigmaComparison (R ⋙ S) X
      = sigmaComparison S (fun j ↦ R.obj (X j)) ≫ S.map (sigmaComparison R X) := by
  refine Sigma.hom_ext _ _ fun j ↦ ?_
  refine (ι_comp_sigmaComparison (R ⋙ S) X j).trans ?_
  calc (R ⋙ S).map (Sigma.ι X j)
      = S.map (Sigma.ι (fun b ↦ R.obj (X b)) j ≫ sigmaComparison R X) :=
        (congrArg S.map (ι_comp_sigmaComparison R X j)).symm
    _ = S.map (Sigma.ι (fun b ↦ R.obj (X b)) j) ≫ S.map (sigmaComparison R X) := S.map_comp _ _
    _ = (Sigma.ι (fun b ↦ S.obj (R.obj (X b))) j ≫ sigmaComparison S (fun b ↦ R.obj (X b)))
          ≫ S.map (sigmaComparison R X) := by rw [ι_comp_sigmaComparison]
    _ = Sigma.ι (fun b ↦ S.obj (R.obj (X b))) j ≫
          sigmaComparison S (fun b ↦ R.obj (X b)) ≫ S.map (sigmaComparison R X) :=
        Category.assoc _ _ _

/-- If the comparison morphisms of `R ⋙ S` and `S` are isomorphisms, then so is the image under `S`
of the one of `R`. -/
theorem isIso_map_sigmaComparison_of_isIso_comp (X : J → C) [HasCoproduct X]
    [HasCoproduct fun j ↦ R.obj (X j)] [HasCoproduct fun j ↦ S.obj (R.obj (X j))]
    (h : IsIso (sigmaComparison (R ⋙ S) X))
    (hS : IsIso (sigmaComparison S fun j ↦ R.obj (X j))) :
    IsIso (S.map (sigmaComparison R X)) := by
  have := hS
  have : IsIso ((sigmaComparison S fun j ↦ R.obj (X j)) ≫ S.map (sigmaComparison R X)) := by
    rwa [← sigmaComparison_comp R S X]
  exact IsIso.of_isIso_comp_left (sigmaComparison S fun j ↦ R.obj (X j)) _

/-- If the comparison morphisms of `R ⋙ S` and `S` are isomorphisms and `S` reflects isomorphisms,
then the comparison morphism of `R` is an isomorphism. -/
theorem isIso_sigmaComparison_of_isIso_comp (X : J → C) [HasCoproduct X]
    [HasCoproduct fun j ↦ R.obj (X j)] [HasCoproduct fun j ↦ S.obj (R.obj (X j))]
    (hrefl : S.ReflectsIsomorphisms) (h : IsIso (sigmaComparison (R ⋙ S) X))
    (hS : IsIso (sigmaComparison S fun j ↦ R.obj (X j))) :
    IsIso (sigmaComparison R X) := by
  have := hrefl
  have : IsIso (S.map (sigmaComparison R X)) :=
    isIso_map_sigmaComparison_of_isIso_comp R S X h hS
  exact isIso_of_reflects_iso _ S

end Comp

end CategoryTheory.Limits

namespace CategoryTheory.Pretriangulated

/-! ### The coproduct of a family of triangles -/

section Coproduct

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] {J : Type w} (T : J → Triangle C)
  [HasCoproduct fun j ↦ (T j).obj₁] [HasCoproduct fun j ↦ (T j).obj₂]
  [HasCoproduct fun j ↦ (T j).obj₃]

/-- The coproduct `∐ⱼ Xⱼ ⟶ ∐ⱼ Yⱼ ⟶ ∐ⱼ Zⱼ ⟶ (∐ⱼ Xⱼ)⟦1⟧` of a family of triangles. -/
def coproductTriangle : Triangle C :=
  Triangle.mk (Limits.Sigma.map fun j ↦ (T j).mor₁) (Limits.Sigma.map fun j ↦ (T j).mor₂)
    (Sigma.desc fun j ↦ (T j).mor₃ ≫ (Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧')

end Coproduct

section Distinguished

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
  {J : Type w} (T : J → Triangle C)
  [HasCoproduct fun j ↦ (T j).obj₁] [HasCoproduct fun j ↦ (T j).obj₂]
  [HasCoproduct fun j ↦ (T j).obj₃]

/-- A coproduct of distinguished triangles is distinguished. -/
theorem coproductTriangle_distinguished (hT : ∀ j, T j ∈ distTriang C) :
    coproductTriangle T ∈ distTriang C :=
  (shiftFunctor_preservesProductsCoproducts_and_productCoproductTriangle_distinguished
    (C := C) J).2.2.2 T hT

end Distinguished

/-! ### The comparison morphism of triangles -/

section Comparison

variable {C : Type u} [Category.{v} C] [HasShift C ℤ] {D : Type u'} [Category.{v'} D]
  [HasShift D ℤ] (R : C ⥤ D) {J : Type w}

omit [HasShift C ℤ] in
/-- The shift of the comparison morphism is compatible with the coprojections. -/
theorem shift_ι_comp_shift_sigmaComparison (X : J → C) [HasCoproduct X]
    [HasCoproduct fun j ↦ R.obj (X j)] (j : J) (n : ℤ) :
    (Sigma.ι (fun j ↦ R.obj (X j)) j)⟦n⟧' ≫ (sigmaComparison R X)⟦n⟧'
      = (R.map (Sigma.ι X j))⟦n⟧' :=
  ((CategoryTheory.shiftFunctor D n).map_comp _ _).symm.trans
    (congrArg (fun u ↦ (CategoryTheory.shiftFunctor D n).map u) (ι_comp_sigmaComparison R X j))

variable [R.CommShift ℤ] (T : J → Triangle C)
  [HasCoproduct fun j ↦ (T j).obj₁] [HasCoproduct fun j ↦ (T j).obj₂]
  [HasCoproduct fun j ↦ (T j).obj₃]
  [HasCoproduct fun j ↦ R.obj ((T j).obj₁)] [HasCoproduct fun j ↦ R.obj ((T j).obj₂)]
  [HasCoproduct fun j ↦ R.obj ((T j).obj₃)]

/-- The first objects of the images of the triangles have a coproduct. -/
instance hasCoproduct_mapTriangle_obj₁ :
    HasCoproduct fun j ↦ (R.mapTriangle.obj (T j)).obj₁ :=
  inferInstanceAs (HasCoproduct fun j ↦ R.obj ((T j).obj₁))

/-- The second objects of the images of the triangles have a coproduct. -/
instance hasCoproduct_mapTriangle_obj₂ :
    HasCoproduct fun j ↦ (R.mapTriangle.obj (T j)).obj₂ :=
  inferInstanceAs (HasCoproduct fun j ↦ R.obj ((T j).obj₂))

/-- The third objects of the images of the triangles have a coproduct. -/
instance hasCoproduct_mapTriangle_obj₃ :
    HasCoproduct fun j ↦ (R.mapTriangle.obj (T j)).obj₃ :=
  inferInstanceAs (HasCoproduct fun j ↦ R.obj ((T j).obj₃))

/-- The coproduct `∐ⱼ R(Xⱼ) ⟶ ∐ⱼ R(Yⱼ) ⟶ ∐ⱼ R(Zⱼ) ⟶ (∐ⱼ R(Xⱼ))⟦1⟧` of the images of a family of
triangles. -/
def coproductMapTriangle : Triangle D :=
  Triangle.mk (Limits.Sigma.map fun j ↦ R.map ((T j).mor₁))
    (Limits.Sigma.map fun j ↦ R.map ((T j).mor₂))
    (Sigma.desc fun j ↦ (R.map ((T j).mor₃) ≫ (R.commShiftIso (1 : ℤ)).hom.app ((T j).obj₁)) ≫
      (Sigma.ι (fun j ↦ R.obj ((T j).obj₁)) j)⟦(1 : ℤ)⟧')

omit [HasCoproduct fun j ↦ (T j).obj₂] [HasCoproduct fun j ↦ R.obj ((T j).obj₂)] in
/-- The comparison morphisms are compatible with the third morphisms of the triangles, on each
coprojection. -/
theorem coproductMapTriangleHom_comm₃_app (j : J) :
    ((R.map ((T j).mor₃) ≫ (R.commShiftIso (1 : ℤ)).hom.app ((T j).obj₁)) ≫
        (Sigma.ι (fun j ↦ R.obj ((T j).obj₁)) j)⟦(1 : ℤ)⟧') ≫
          (sigmaComparison R fun j ↦ (T j).obj₁)⟦(1 : ℤ)⟧'
      = Sigma.ι (fun j ↦ R.obj ((T j).obj₃)) j ≫
          (sigmaComparison R fun j ↦ (T j).obj₃) ≫
            R.map (Sigma.desc fun j ↦ (T j).mor₃ ≫ (Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧') ≫
              (R.commShiftIso (1 : ℤ)).hom.app (∐ fun j ↦ (T j).obj₁) := by
  rw [Category.assoc, shift_ι_comp_shift_sigmaComparison, ι_comp_sigmaComparison_assoc,
    ← R.map_comp_assoc, Sigma.ι_comp_desc, R.map_comp]
  simp only [Category.assoc]
  rw [R.commShiftIso_hom_naturality]

/-- The morphism from the coproduct of the images of the triangles to the image of their coproduct
given by the comparison morphisms. -/
def coproductMapTriangleHom :
    coproductMapTriangle R T ⟶ R.mapTriangle.obj (coproductTriangle T) :=
  Triangle.homMk _ _ (sigmaComparison R fun j ↦ (T j).obj₁)
    (sigmaComparison R fun j ↦ (T j).obj₂) (sigmaComparison R fun j ↦ (T j).obj₃)
    (sigmaComparison_naturality R fun j ↦ (T j).mor₁)
    (sigmaComparison_naturality R fun j ↦ (T j).mor₂)
    (by
      refine Sigma.hom_ext _ _ fun j ↦ ?_
      change Sigma.ι (fun j ↦ R.obj ((T j).obj₃)) j ≫
          (Sigma.desc fun j ↦ (R.map ((T j).mor₃) ≫
            (R.commShiftIso (1 : ℤ)).hom.app ((T j).obj₁)) ≫
              (Sigma.ι (fun j ↦ R.obj ((T j).obj₁)) j)⟦(1 : ℤ)⟧') ≫
            (sigmaComparison R fun j ↦ (T j).obj₁)⟦(1 : ℤ)⟧'
        = Sigma.ι (fun j ↦ R.obj ((T j).obj₃)) j ≫
          (sigmaComparison R fun j ↦ (T j).obj₃) ≫
            R.map (Sigma.desc fun j ↦ (T j).mor₃ ≫
              (Sigma.ι (fun j ↦ (T j).obj₁) j)⟦(1 : ℤ)⟧') ≫
              (R.commShiftIso (1 : ℤ)).hom.app (∐ fun j ↦ (T j).obj₁)
      rw [← Category.assoc, Sigma.ι_comp_desc]
      exact coproductMapTriangleHom_comm₃_app R T j)

omit [HasCoproduct fun j ↦ (T j).obj₁] [HasCoproduct fun j ↦ (T j).obj₂]
  [HasCoproduct fun j ↦ (T j).obj₃] in
/-- The coproduct of the images of distinguished triangles under an exact functor is
distinguished. -/
theorem coproductMapTriangle_mem_distTriang [Preadditive C] [HasZeroObject C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    [Preadditive D] [HasZeroObject D]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
    [R.IsTriangulated] (hT : ∀ j, T j ∈ distTriang C) :
    coproductMapTriangle R T ∈ distTriang D :=
  coproductTriangle_distinguished (fun j ↦ R.mapTriangle.obj (T j))
    fun j ↦ R.map_distinguished _ (hT j)

/-- Let the triangles be distinguished. If the comparison morphisms of the first and the third
objects are isomorphisms, then so is the one of the second objects. -/
theorem isIso_sigmaComparison_hom₂ [Preadditive C] [HasZeroObject C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    [Preadditive D] [HasZeroObject D]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
    [R.IsTriangulated] (hT : ∀ j, T j ∈ distTriang C)
    (h₁ : IsIso (sigmaComparison R fun j ↦ (T j).obj₁))
    (h₃ : IsIso (sigmaComparison R fun j ↦ (T j).obj₃)) :
    IsIso (sigmaComparison R fun j ↦ (T j).obj₂) :=
  isIso₂_of_isIso₁₃ (coproductMapTriangleHom R T)
    (coproductMapTriangle_mem_distTriang R T hT)
    (R.map_distinguished _ (coproductTriangle_distinguished T hT)) h₁ h₃

end Comparison

section Families

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  (R : C ⥤ D) [R.CommShift ℤ] [R.IsTriangulated] {J : Type w}

/-- Let `Xⱼ ⟶ Yⱼ ⟶ Zⱼ ⟶ Xⱼ⟦1⟧` be distinguished triangles. If the comparison morphisms of `X` and
`Z` are isomorphisms, then so is the one of `Y`. -/
theorem isIso_sigmaComparison_of_distTriang {X Y Z : J → C}
    [HasCoproduct X] [HasCoproduct Y] [HasCoproduct Z]
    [HasCoproduct fun j ↦ R.obj (X j)] [HasCoproduct fun j ↦ R.obj (Y j)]
    [HasCoproduct fun j ↦ R.obj (Z j)]
    (f : ∀ j, X j ⟶ Y j) (g : ∀ j, Y j ⟶ Z j) (h : ∀ j, Z j ⟶ (X j)⟦(1 : ℤ)⟧)
    (hT : ∀ j, Triangle.mk (f j) (g j) (h j) ∈ distTriang C)
    (h₁ : IsIso (sigmaComparison R X)) (h₃ : IsIso (sigmaComparison R Z)) :
    IsIso (sigmaComparison R Y) := by
  let i₁ : HasCoproduct fun j ↦ (Triangle.mk (f j) (g j) (h j)).obj₁ :=
    inferInstanceAs (HasCoproduct X)
  let i₂ : HasCoproduct fun j ↦ (Triangle.mk (f j) (g j) (h j)).obj₂ :=
    inferInstanceAs (HasCoproduct Y)
  let i₃ : HasCoproduct fun j ↦ (Triangle.mk (f j) (g j) (h j)).obj₃ :=
    inferInstanceAs (HasCoproduct Z)
  let j₁ : HasCoproduct fun j ↦ R.obj ((Triangle.mk (f j) (g j) (h j)).obj₁) :=
    inferInstanceAs (HasCoproduct fun j ↦ R.obj (X j))
  let j₂ : HasCoproduct fun j ↦ R.obj ((Triangle.mk (f j) (g j) (h j)).obj₂) :=
    inferInstanceAs (HasCoproduct fun j ↦ R.obj (Y j))
  let j₃ : HasCoproduct fun j ↦ R.obj ((Triangle.mk (f j) (g j) (h j)).obj₃) :=
    inferInstanceAs (HasCoproduct fun j ↦ R.obj (Z j))
  exact isIso_sigmaComparison_hom₂ R (fun j ↦ Triangle.mk (f j) (g j) (h j)) hT h₁ h₃

end Families

end CategoryTheory.Pretriangulated

end
