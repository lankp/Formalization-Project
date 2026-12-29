/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/DerivedCompletionRinged/Pushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sites.Cohomology.Localization.DerivedDirectImageAndRestriction
public import SchemeTheory.AlgebraicAndFormalGeometry.DerivedCompletionRinged.Products

public import Preliminaries.CohomologyOnSites.DerivedPullback.AcyclicityOfDegreewisePullback
public import Preliminaries.CohomologyOnSites.DerivedPullback.InverseImageExactness

public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackPreservesFlatness

/-!
# Derived direct image preserves derived completeness

Let `f : (Sh(𝒟), 𝒪') ⟶ (Sh(𝒞), 𝒪)` be a morphism of ringed sites with underlying continuous
functor `u`, and let `ℐ ⊂ 𝒪` and `ℐ' ⊂ 𝒪'` be sheaves of ideals such that `f^♯` sends `f^{-1}ℐ`
into `ℐ'`, that is, such that `f^♯(g) ∈ ℐ'(u(V))` for every object `V` of `𝒞` and every
`g ∈ ℐ(V)`. Then `Rf_*` carries `D_comp(𝒪', ℐ')` into `D_comp(𝒪, ℐ)`. Here derived completeness is
`AlgebraicGeometry.RingedSite.IsDerivedComplete`: for every object `U` and every `g ∈ ℐ(U)` the
Milnor difference `1 - g · shift` is invertible on `∏_{n ∈ ℕ} (K|_U)`, that is `T(K|_U, g) = 0`.

## Main results

* `DCAG.SemilinearFunctor.map_smul_id_mapHomologicalComplex`,
  `DCAG.SemilinearFunctor.map_smul_id_mapHomotopyCategory`,
  `DCAG.SemilinearFunctor.map_smul_id_comp` and
  `DCAG.SemilinearFunctor.map_smul_id_rightDerived`: a functor carrying multiplication by `a`
  to multiplication by `b` keeps doing so on complexes, on the homotopy category, after
  postcomposition with a linear functor, and after right derivation.

## References

* [Stacks Project, Tag 099J](https://stacks.math.columbia.edu/tag/099J)
* [Stacks Project, Tag 0999](https://stacks.math.columbia.edu/tag/0999)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction
open DCAG.Cohomology.Localization
open scoped IsMulCommutative

universe v₁ u₁ w m u

namespace CategoryTheory.Linear

/-- Multiplication by a scalar on an identity morphism is the component at that object of the
central element the scalar defines. -/
theorem smul_id_eq_toCatCenter_app {A : Type*} [Ring A] {C : Type*} [Category C] [Preadditive C]
    [Linear A C] (a : A) (M : C) : a • 𝟙 M = (Linear.toCatCenter A C a).app M := rfl

end CategoryTheory.Linear

namespace DCAG.SemilinearFunctor

/-- A linear functor carries multiplication by `a` on an identity morphism to multiplication by
`a` on the identity of the image. -/
private theorem map_smul_id_eq {R : Type*} [Ring R] {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear R A] [Linear R B] (F : A ⥤ B) [F.Linear R]
    (a : R) (M : A) : F.map (a • 𝟙 M) = a • 𝟙 (F.obj M) := by
  rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]

/-- An additive functor carrying multiplication by `a` to multiplication by `b` does the same
degreewise on homological complexes. -/
theorem map_smul_id_mapHomologicalComplex
    {R S : Type*} [Ring R] [Ring S] {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear R A] [Linear S B]
    (F : A ⥤ B) [F.Additive] (a : R) (b : S)
    (h : ∀ M : A, F.map (a • 𝟙 M) = b • 𝟙 (F.obj M))
    {ι : Type*} (c : ComplexShape ι) (E : HomologicalComplex A c) :
    (F.mapHomologicalComplex c).map (a • 𝟙 E) =
      b • 𝟙 ((F.mapHomologicalComplex c).obj E) := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  change F.map ((a • 𝟙 E).f n) = _
  rw [HomologicalComplex.smul_f_apply, HomologicalComplex.smul_f_apply,
    HomologicalComplex.id_f, HomologicalComplex.id_f]
  exact h (E.X n)

/-- An additive functor carrying multiplication by `a` to multiplication by `b` does the same on
the homotopy category of complexes. -/
theorem map_smul_id_mapHomotopyCategory
    {R S : Type*} [Ring R] [Ring S] {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear R A] [Linear S B]
    (F : A ⥤ B) [F.Additive] (a : R) (b : S)
    (h : ∀ M : A, F.map (a • 𝟙 M) = b • 𝟙 (F.obj M))
    {ι : Type*} (c : ComplexShape ι) (M : HomotopyCategory A c) :
    (F.mapHomotopyCategory c).map (a • 𝟙 M) =
      b • 𝟙 ((F.mapHomotopyCategory c).obj M) := by
  obtain ⟨E⟩ := M
  change (F.mapHomotopyCategory c).map (a • 𝟙 ((HomotopyCategory.quotient A c).obj E)) =
    b • 𝟙 ((F.mapHomotopyCategory c).obj ((HomotopyCategory.quotient A c).obj E))
  rw [← map_smul_id_eq (HomotopyCategory.quotient A c) a E,
    CategoryTheory.Functor.mapHomotopyCategory_map,
    map_smul_id_mapHomologicalComplex F a b h c E, map_smul_id_eq]
  rfl

/-- Postcomposition with a linear functor preserves the property of carrying multiplication by
`a` to multiplication by `b`. -/
theorem map_smul_id_comp
    {R S : Type*} [Ring R] [Ring S] {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive B] [Preadditive C] [Linear R A] [Linear S B] [Linear S C]
    (F : A ⥤ B) (G : B ⥤ C) [Functor.Linear S G] (a : R) (b : S)
    (h : ∀ M : A, F.map (a • 𝟙 M) = b • 𝟙 (F.obj M)) (M : A) :
    (F ⋙ G).map (a • 𝟙 M) = b • 𝟙 ((F ⋙ G).obj M) := by
  change G.map (F.map (a • 𝟙 M)) = _
  rw [h M, map_smul_id_eq]
  rfl

/-- If `G` carries multiplication by `a` to multiplication by `b`, then so does any right derived
functor `RF` of `G` along a linear localization functor `L`. -/
theorem map_smul_id_rightDerived
    {R S : Type*} [Ring R] [Ring S]
    {H₁ D₁ D₂ : Type*} [Category* H₁] [Category* D₁] [Category* D₂]
    [Preadditive H₁] [Preadditive D₁] [Preadditive D₂]
    [Linear R H₁] [Linear R D₁] [Linear S D₂]
    {G : H₁ ⥤ D₂} {L : H₁ ⥤ D₁} (RF : D₁ ⥤ D₂) (α : G ⟶ L ⋙ RF)
    (W : MorphismProperty H₁) [L.IsLocalization W] [RF.IsRightDerivedFunctor α W]
    [Functor.Linear R L] (a : R) (b : S)
    (h : ∀ M : H₁, G.map (a • 𝟙 M) = b • 𝟙 (G.obj M)) (K : D₁) :
    RF.map (a • 𝟙 K) = b • 𝟙 (RF.obj K) := by
  let τ₁ : RF ⟶ RF :=
    { app := fun K ↦ RF.map (a • 𝟙 K)
      naturality := fun K K' φ ↦ by
        rw [← RF.map_comp, ← RF.map_comp, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
          Category.comp_id] }
  let τ₂ : RF ⟶ RF :=
    { app := fun K ↦ b • 𝟙 (RF.obj K)
      naturality := fun K K' φ ↦ by
        rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id] }
  have hτ : τ₁ = τ₂ := by
    refine Functor.rightDerived_ext RF α W RF τ₁ τ₂ ?_
    ext M
    change α.app M ≫ RF.map (a • 𝟙 (L.obj M)) = α.app M ≫ (b • 𝟙 (RF.obj (L.obj M)))
    have hn : G.map (a • 𝟙 M) ≫ α.app M = α.app M ≫ RF.map (L.map (a • 𝟙 M)) :=
      α.naturality (a • 𝟙 M)
    rw [← map_smul_id_eq L a M, ← hn, h M, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
    simp
  exact NatTrans.congr_app hτ K

end DCAG.SemilinearFunctor

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat

variable {X Y : RingedSite.{u, u, u}} (f : RingedSite.Hom X Y) (V : Y.C)

/-- The structure sheaf of a ringed site is a sheaf of commutative rings, hence so is its
restriction to a slice site. -/
local instance isMulComm (Z : RingedSite.{u, u, u}) (U : Z.C) :
    ∀ W, IsMulCommutative
      (((DCAG.SheafOfModules.Tensor.ringSheaf Z.O).over U).obj.obj W) := fun W ↦ by
  change IsMulCommutative (Z.O.obj.obj (op W.unop.left))
  infer_instance

/-- The same, in the spelling in which the structure sheaf of the localized ringed site is
written. -/
local instance isMulCommLocalized (Z : RingedSite.{u, u, u}) (U : Z.C) :
    ∀ W, IsMulCommutative
      ((DCAG.SheafOfModules.Tensor.ringSheaf (Z.over U).ringedTopos.O).obj.obj W) := fun W ↦ by
  change IsMulCommutative (Z.O.obj.obj (op W.unop.left))
  infer_instance

/-- Continuity of the functor underlying the localized morphism of ringed sites, in the shape
instance search keys on. -/
local instance isContinuous_localized :
    (f.localized V).toRingedToposSiteHom.u.IsContinuous
      (Y.over V).ringedTopos.J (X.over (f.u.obj V)).ringedTopos.J :=
  (f.localized V).isContinuous

/-- Restriction of sheaves of modules to a slice site preserves finite limits. -/
local instance overFunctorPreservesFiniteLimits (Z : RingedSite.{u, u, u}) (U : Z.C) :
    PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) U) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits U

/-- Restriction of sheaves of modules to a slice site preserves finite colimits. -/
local instance overFunctorPreservesFiniteColimits (Z : RingedSite.{u, u, u}) (U : Z.C) :
    PreservesFiniteColimits
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.O) U) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits U

/-- The sheaves of modules on a slice site form a category linear over the centre of itself, by
the tautological ring map. -/
@[instance_reducible]
local instance overLinear (Z : RingedSite.{u, u, u}) (U : Z.C) :
    Linear (CatCenter (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Z.O).over U)))
      (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Z.O).over U)) :=
  Linear.ofRingMorphism (RingHom.id _)

/-- The derived category of the sheaves of modules on a slice site has countable products. -/
local instance overHasProductsOfShapeNat (Z : RingedSite.{u, u, u}) (U : Z.C) :
    HasProductsOfShape ℕ (DerivedCategory
      (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Z.O).over U))) :=
  hasProductsOfShape_nat_derivedCategory_over.{u, u, u} Z U

end AlgebraicGeometry.RingedSite

end
