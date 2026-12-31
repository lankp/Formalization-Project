/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityPullbackComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsKernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentGrothendieck
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# Comparing the right adjoint of the direct image with the derived pullback

Let `f : X ⟶ Y` be a morphism of quasi-compact quasi-separated algebraic spaces and `a` a right
adjoint of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`. For `K` and `L` in `D_QCoh(𝒪_Y)` there is a map `Lf^*
K ⊗ a(L) ⟶ a(K ⊗ L)`, adjoint to the inverse of the projection formula followed by `K` tensored with
the trace `Rf_* a(L) ⟶ L`. For `L = 𝒪_Y` it gives `Lf^* K ⊗ a(𝒪_Y) ⟶ a(K)`.

## Main definitions

* `AlgebraicGeometry.Space.derivedStructureSheaf`: the structure sheaf as an object of `D_QCoh`.
* `AlgebraicGeometry.Space.PullbackComparisonData`: tensor products on `D_QCoh` of the source and
  the target, with an adjunction between them that is compatible with the tensor products.
* `AlgebraicGeometry.Space.PullbackComparisonData.projectionFormulaMap`: the map
  `K ⊗ Rf_* E ⟶ Rf_*(Lf^* K ⊗ E)`.
* `AlgebraicGeometry.Space.PullbackComparisonData.compareWithPullbackTensor`: the map
  `Lf^* K ⊗ a(L) ⟶ a(K ⊗ L)`.
* `AlgebraicGeometry.Space.PullbackComparisonData.compareWithPullbackNatTrans`: the map
  `Lf^* K ⊗ a(𝒪_Y) ⟶ a(K)`, natural in `K`.

## Main results

* `AlgebraicGeometry.Space.PullbackComparisonData.compareWithPullbackTensor_naturality`,
  `compareWithPullback_naturality`: both maps are natural.

## References

* [Stacks Project, Tag 0E5P](https://stacks.math.columbia.edu/tag/0E5P)
* [Stacks Project, Tag 0E55](https://stacks.math.columbia.edu/tag/0E55)
* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
* [Stacks Project, Tag 071X](https://stacks.math.columbia.edu/tag/071X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open scoped CategoryTheory.Prod

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

/-! ### The structure sheaf in degree zero -/

section StructureSheaf

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
  [HasSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A quasi-coherent module in degree zero is in `D_QCoh(𝒪_F)`. -/
theorem derivedCategoryB_singleFunctor_obj (M : Modules.{u, u} B S hS F hF)
    (hM : M.IsQuasicoherentOnSite) :
    DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)))
      ((DerivedCategory.singleFunctor (Modules.{u, u} B S hS F hF) 0).obj M) := by
  intro i
  rcases lt_trichotomy i 0 with h | rfl | h
  · exact SheafOfModules.IsQuasicoherentOnSite.of_isZero
      (DerivedCategory.isZero_of_isGE (C := Modules.{u, u} B S hS F hF)
        ((DerivedCategory.singleFunctor (Modules.{u, u} B S hS F hF) 0).obj M) 0 i h)
  · exact (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).prop_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso
        (Modules.{u, u} B S hS F hF) 0).app M).symm hM
  · exact SheafOfModules.IsQuasicoherentOnSite.of_isZero
      (DerivedCategory.isZero_of_isLE (C := Modules.{u, u} B S hS F hF)
        ((DerivedCategory.singleFunctor (Modules.{u, u} B S hS F hF) 0).obj M) 0 i h)

/-- The structure sheaf `𝒪_F` in degree zero, as an object of `D_QCoh(𝒪_F)`. -/
def derivedStructureSheaf : QuasicoherentDerivedCategory.{u, u} B S hS F hF :=
  ⟨(DerivedCategory.singleFunctor (Modules.{u, u} B S hS F hF) 0).obj
      (SheafOfModules.unit
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))),
    derivedCategoryB_singleFunctor_obj B S hS F hF _ inferInstance⟩

end StructureSheaf

/-! ### The data entering the comparison -/

/-- Tensor products on `D_QCoh(𝒪_X)` and `D_QCoh(𝒪_Y)`, for a quasi-compact quasi-separated morphism
`f : X ⟶ Y`, with adjoint functors `Lf^* ⊣ Rf_*` between them and a comparison of `Lf^*` with the
tensor products. -/
structure PullbackComparisonData (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    [HasSheafify (smallEtaleRingedSite B S hS X.1 X.2).J AddCommGrpCat.{u}]
    [(smallEtaleRingedSite B S hS X.1 X.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasSheafify (smallEtaleRingedSite B S hS Y.1 Y.2).J AddCommGrpCat.{u}]
    [(smallEtaleRingedSite B S hS Y.1 Y.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}] where
  /-- The morphism is quasi-compact. -/
  isQuasiCompact : IsQuasiCompact B S hS f.hom
  /-- The morphism is quasi-separated. -/
  isQuasiSeparated : IsQuasiSeparated B S hS f.hom
  /-- The derived tensor product of `D_QCoh(𝒪_X)`, curried. -/
  tensorX : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 ⥤
    QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 ⥤
    QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2
  /-- The derived tensor product of `D_QCoh(𝒪_Y)`, curried. -/
  tensorY : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 ⥤
    QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 ⥤
    QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2
  /-- Derived pullback `Lf^*`. -/
  pullback : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 ⥤
    QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2
  /-- Derived pushforward `Rf_*`. -/
  pushforward : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 ⥤
    QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2
  /-- The adjunction `Lf^* ⊣ Rf_*`. -/
  adj : pullback ⊣ pushforward
  /-- The compatibility of derived pullback with the two tensor products: at `(K₁, K₂)` it is
  the map `Lf^*(K₂ ⊗ᴸ_{𝒪_Y} K₁) ⟶ Lf^*K₂ ⊗ᴸ_{𝒪_X} Lf^*K₁`, natural in both arguments. -/
  tensorPullbackComparison :
    (CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj tensorY) ⋙ pullback ⟶
      pullback.prod pullback ⋙
        (CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj tensorX)

/-- Morphisms into `G.obj _` are intertwined by `α` and `β` if their transposes are. -/
private theorem adjunction_naturality_of_homEquiv_symm {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {P P' : C} {Q Q' : D} (α : P ⟶ P') (β : Q ⟶ Q')
    (c : P ⟶ G.obj Q) (c' : P' ⟶ G.obj Q')
    (h : F.map α ≫ (adj.homEquiv _ _).symm c' = (adj.homEquiv _ _).symm c ≫ β) :
    α ≫ c' = c ≫ G.map β := by
  apply (adj.homEquiv _ _).symm.injective
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm]
  exact h

namespace PullbackComparisonData

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS} {f : X ⟶ Y}
  [HasSheafify (smallEtaleRingedSite B S hS X.1 X.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS X.1 X.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (smallEtaleRingedSite B S hS Y.1 Y.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS Y.1 Y.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (D : PullbackComparisonData B S hS f)

/-! ### The projection-formula map -/

/-- The map `K ⊗ Rf_* E ⟶ Rf_*(Lf^* K ⊗ E)` of the projection formula. It is adjoint to the
comparison of `Lf^*` with the tensor products, followed by the counit of `Lf^* ⊣ Rf_*` in the second
factor. -/
def projectionFormulaMap (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    (D.tensorY.obj K).obj (D.pushforward.obj E) ⟶
      D.pushforward.obj ((D.tensorX.obj (D.pullback.obj K)).obj E) :=
  CategoryTheory.adjunctionTensorMap D.adj
    (CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj D.tensorY)
    (CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj D.tensorX)
    D.tensorPullbackComparison E K

/-- The map of the projection formula is natural in both arguments. -/
theorem projectionFormulaMap_naturality
    {E E' : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2}
    {K K' : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2} (φ : E ⟶ E') (h : K ⟶ K') :
    ((D.tensorY.map h).app (D.pushforward.obj E) ≫
        (D.tensorY.obj K').map (D.pushforward.map φ)) ≫ D.projectionFormulaMap E' K' =
      D.projectionFormulaMap E K ≫
        D.pushforward.map ((D.tensorX.map (D.pullback.map h)).app E ≫
          (D.tensorX.obj (D.pullback.obj K')).map φ) :=
  CategoryTheory.adjunctionTensorMap_natural D.adj
    (CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj D.tensorY)
    (CategoryTheory.Prod.swap _ _ ⋙ Functor.uncurry.obj D.tensorX)
    D.tensorPullbackComparison φ h

/-- The map `K ⊗ Rf_* E ⟶ Rf_*(Lf^* K ⊗ E)` is natural in `K`. -/
theorem projectionFormulaMap_naturality_left
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    {K K' : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2} (h : K ⟶ K') :
    (D.tensorY.map h).app (D.pushforward.obj E) ≫ D.projectionFormulaMap E K' =
      D.projectionFormulaMap E K ≫
        D.pushforward.map ((D.tensorX.map (D.pullback.map h)).app E) := by
  simpa using D.projectionFormulaMap_naturality (𝟙 E) h

/-- The map `K ⊗ Rf_* E ⟶ Rf_*(Lf^* K ⊗ E)` is natural in `E`. -/
theorem projectionFormulaMap_naturality_right
    {E E' : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2} (φ : E ⟶ E')
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    (D.tensorY.obj K).map (D.pushforward.map φ) ≫ D.projectionFormulaMap E' K =
      D.projectionFormulaMap E K ≫
        D.pushforward.map ((D.tensorX.obj (D.pullback.obj K)).map φ) := by
  simpa using D.projectionFormulaMap_naturality φ (𝟙 K)

/-! ### The two-variable comparison map -/

section Comparison

variable [∀ (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2),
    IsIso (D.projectionFormulaMap E K)]
  {a : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 ⥤
    QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2}
  (adja : D.pushforward ⊣ a)

/-- The map `Lf^* K ⊗ a(L) ⟶ a(K ⊗ L)`, for a right adjoint `a` of `Rf_*`. It is adjoint to the
inverse of the projection formula `K ⊗ Rf_* a(L) ≅ Rf_*(Lf^* K ⊗ a(L))`, followed by `K` tensored
with the trace `Rf_* a(L) ⟶ L`. -/
@[stacks 0E5P "two-variable construction"]
def compareWithPullbackTensor (K L : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    (D.tensorX.obj (D.pullback.obj K)).obj (a.obj L) ⟶ a.obj ((D.tensorY.obj K).obj L) :=
  adja.homEquiv _ _ (inv (D.projectionFormulaMap (a.obj L) K) ≫
    (D.tensorY.obj K).map (adja.counit.app L))

/-- The map `Lf^* K ⊗ a(L) ⟶ a(K ⊗ L)` is adjoint to the inverse of the projection formula followed
by `K` tensored with the trace. -/
@[stacks 0E5P "two-variable adjunction characterization"]
theorem homEquiv_symm_compareWithPullbackTensor
    (K L : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    (adja.homEquiv _ _).symm (D.compareWithPullbackTensor adja K L) =
      inv (D.projectionFormulaMap (a.obj L) K) ≫
        (D.tensorY.obj K).map (adja.counit.app L) :=
  (adja.homEquiv _ _).symm_apply_apply _

/-- The direct image of `Lf^* K ⊗ a(L) ⟶ a(K ⊗ L)`, followed by the trace, is the inverse of the
projection formula followed by `K` tensored with the trace. -/
theorem map_compareWithPullbackTensor_comp_counit
    (K L : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    D.pushforward.map (D.compareWithPullbackTensor adja K L) ≫
        adja.counit.app ((D.tensorY.obj K).obj L) =
      inv (D.projectionFormulaMap (a.obj L) K) ≫
        (D.tensorY.obj K).map (adja.counit.app L) :=
  D.homEquiv_symm_compareWithPullbackTensor adja K L

/-- The two-variable comparison map is natural in `K`. -/
theorem compareWithPullbackTensor_naturality_left
    {K K' : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2} (h : K ⟶ K')
    (L : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    (D.tensorX.map (D.pullback.map h)).app (a.obj L) ≫
        D.compareWithPullbackTensor adja K' L =
      D.compareWithPullbackTensor adja K L ≫ a.map ((D.tensorY.map h).app L) := by
  have key' : D.pushforward.map ((D.tensorX.map (D.pullback.map h)).app (a.obj L)) ≫
      inv (D.projectionFormulaMap (a.obj L) K') =
    inv (D.projectionFormulaMap (a.obj L) K) ≫
      (D.tensorY.map h).app (D.pushforward.obj (a.obj L)) := by
    rw [IsIso.comp_inv_eq, Category.assoc, D.projectionFormulaMap_naturality_left (a.obj L) h,
      IsIso.inv_hom_id_assoc]
  refine adjunction_naturality_of_homEquiv_symm adja _ _ _ _ ?_
  rw [D.homEquiv_symm_compareWithPullbackTensor adja,
    D.homEquiv_symm_compareWithPullbackTensor adja,
    reassoc_of% key', Category.assoc]
  exact congrArg _ ((D.tensorY.map h).naturality (adja.counit.app L)).symm

/-- The two-variable comparison map is natural in `L`. -/
theorem compareWithPullbackTensor_naturality_right
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    {L L' : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2} (g : L ⟶ L') :
    (D.tensorX.obj (D.pullback.obj K)).map (a.map g) ≫
        D.compareWithPullbackTensor adja K L' =
      D.compareWithPullbackTensor adja K L ≫ a.map ((D.tensorY.obj K).map g) := by
  have key' : D.pushforward.map ((D.tensorX.obj (D.pullback.obj K)).map (a.map g)) ≫
      inv (D.projectionFormulaMap (a.obj L') K) =
    inv (D.projectionFormulaMap (a.obj L) K) ≫
      (D.tensorY.obj K).map (D.pushforward.map (a.map g)) := by
    rw [IsIso.comp_inv_eq, Category.assoc, D.projectionFormulaMap_naturality_right (a.map g) K,
      IsIso.inv_hom_id_assoc]
  refine adjunction_naturality_of_homEquiv_symm adja _ _ _ _ ?_
  rw [D.homEquiv_symm_compareWithPullbackTensor adja,
    D.homEquiv_symm_compareWithPullbackTensor adja,
    reassoc_of% key', Category.assoc]
  refine congrArg _ ?_
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (adja.counit_naturality g)

/-- The two-variable comparison map is natural in `K` and `L` jointly. -/
@[stacks 0E5P "two-variable naturality"]
theorem compareWithPullbackTensor_naturality
    {K K' L L' : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2} (h : K ⟶ K') (g : L ⟶ L') :
    (D.tensorX.map (D.pullback.map h)).app (a.obj L) ≫
        (D.tensorX.obj (D.pullback.obj K')).map (a.map g) ≫
          D.compareWithPullbackTensor adja K' L' =
      D.compareWithPullbackTensor adja K L ≫
        a.map ((D.tensorY.map h).app L ≫ (D.tensorY.obj K').map g) := by
  rw [D.compareWithPullbackTensor_naturality_right adja, ← Category.assoc,
    D.compareWithPullbackTensor_naturality_left adja, Category.assoc, ← Functor.map_comp]

/-! ### The displayed comparison map -/

variable (ρ : D.tensorY.flip.obj (derivedStructureSheaf B S hS Y.1 Y.2) ≅ 𝟭 _)

/-- The map `Lf^* K ⊗ a(𝒪_Y) ⟶ a(K)`, for an isomorphism `ρ` from `K ⊗ 𝒪_Y` to `K` that is natural
in `K`. -/
@[stacks 0E5P]
def compareWithPullback (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    (D.tensorX.obj (D.pullback.obj K)).obj
        (a.obj (derivedStructureSheaf B S hS Y.1 Y.2)) ⟶ a.obj K :=
  D.compareWithPullbackTensor adja K (derivedStructureSheaf B S hS Y.1 Y.2) ≫
    a.map (ρ.hom.app K)

/-- The map `Lf^* K ⊗ a(𝒪_Y) ⟶ a(K)` is natural in `K`. -/
@[stacks 0E5P "functoriality in K"]
theorem compareWithPullback_naturality
    {K K' : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2} (h : K ⟶ K') :
    (D.tensorX.map (D.pullback.map h)).app
          (a.obj (derivedStructureSheaf B S hS Y.1 Y.2)) ≫
        D.compareWithPullback adja ρ K' =
      D.compareWithPullback adja ρ K ≫ a.map h := by
  have hρ : (D.tensorY.map h).app (derivedStructureSheaf B S hS Y.1 Y.2) ≫ ρ.hom.app K' =
      ρ.hom.app K ≫ h := ρ.hom.naturality h
  have hnat := D.compareWithPullbackTensor_naturality_left adja h
    (derivedStructureSheaf B S hS Y.1 Y.2)
  change (D.tensorX.map (D.pullback.map h)).app
        (a.obj (derivedStructureSheaf B S hS Y.1 Y.2)) ≫
      (D.compareWithPullbackTensor adja K' (derivedStructureSheaf B S hS Y.1 Y.2) ≫
        a.map (ρ.hom.app K')) =
    (D.compareWithPullbackTensor adja K (derivedStructureSheaf B S hS Y.1 Y.2) ≫
      a.map (ρ.hom.app K)) ≫ a.map h
  rw [← Category.assoc, hnat, Category.assoc, ← Functor.map_comp, hρ, Functor.map_comp,
    Category.assoc]

end Comparison

/-- The functor that sends `K` to `Lf^* K ⊗ T`. -/
def compareWithPullbackSource (T : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 ⥤
      QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 :=
  D.pullback ⋙ D.tensorX.flip.obj T

section NatTrans

variable [∀ (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2),
    IsIso (D.projectionFormulaMap E K)]
  {a : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 ⥤
    QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2}
  (adja : D.pushforward ⊣ a)
  (ρ : D.tensorY.flip.obj (derivedStructureSheaf B S hS Y.1 Y.2) ≅ 𝟭 _)

/-- The map `Lf^* K ⊗ a(𝒪_Y) ⟶ a(K)`, as a natural transformation in `K`. -/
@[stacks 0E5P "functoriality in K, as a natural transformation"]
def compareWithPullbackNatTrans :
    D.compareWithPullbackSource (a.obj (derivedStructureSheaf B S hS Y.1 Y.2)) ⟶ a where
  app K := D.compareWithPullback adja ρ K
  naturality _ _ h := D.compareWithPullback_naturality adja ρ h

end NatTrans

end PullbackComparisonData

/-! ### The shift on the quasi-coherent derived category -/

section Shift

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
  [HasSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The shift of a complex with quasi-coherent cohomology has quasi-coherent cohomology. -/
instance derivedCategoryB_isQuasicoherentOnSite_isStableUnderShift :
    (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS F hF).O)))).IsStableUnderShift ℤ := by
  refine ⟨fun a => ⟨fun K hK => ?_⟩⟩
  rw [ObjectProperty.prop_shift_iff]
  intro n
  exact (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).prop_of_iso
    (((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS F hF) 0).shiftIso
      a n (a + n) rfl).app K).symm (hK (a + n))

end Shift

namespace PullbackComparisonData

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS} {f : X ⟶ Y}
  [HasSheafify (smallEtaleRingedSite B S hS X.1 X.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS X.1 X.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (smallEtaleRingedSite B S hS Y.1 Y.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS Y.1 Y.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (D : PullbackComparisonData B S hS f)

/-! ### Compatibility with distinguished triangles -/

/-- The map `K ⊗ Rf_* E ⟶ Rf_*(Lf^* K ⊗ E)`, as a natural transformation in `K`. -/
def projectionFormulaNatTrans (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    D.tensorY.flip.obj (D.pushforward.obj E) ⟶
      D.compareWithPullbackSource E ⋙ D.pushforward where
  app K := D.projectionFormulaMap E K
  naturality K K' h := by
    simpa [compareWithPullbackSource] using D.projectionFormulaMap_naturality_left E h

/-- The functor that sends `K` to `Lf^* K ⊗ T` commutes with the shift if `Lf^*` and the tensor
product do. -/
instance compareWithPullbackSourceCommShift
    (T : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    [D.pullback.CommShift ℤ] [D.tensorX.CommShift₂Int] :
    (D.compareWithPullbackSource T).CommShift ℤ := by
  unfold compareWithPullbackSource
  infer_instance

section Triangles

variable [∀ (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2),
    IsIso (D.projectionFormulaMap E K)]
  {a : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2 ⥤
    QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2}
  (adja : D.pushforward ⊣ a)
  (ρ : D.tensorY.flip.obj (derivedStructureSheaf B S hS Y.1 Y.2) ≅ 𝟭 _)

/-- If the maps of the projection formula are isomorphisms, then so is the natural transformation.
-/
instance isIso_projectionFormulaNatTrans
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    IsIso (D.projectionFormulaNatTrans E) := by
  have : ∀ (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2),
      IsIso ((D.projectionFormulaNatTrans E).app K) := fun K =>
    inferInstanceAs (IsIso (D.projectionFormulaMap E K))
  exact NatIso.isIso_of_isIso_app _

end Triangles

end PullbackComparisonData

end AlgebraicGeometry.Space

end
