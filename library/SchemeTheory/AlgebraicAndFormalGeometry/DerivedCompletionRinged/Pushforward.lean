/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/DerivedCompletionRinged/Pushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Functors and multiplication by scalars

## Main results

* `DCAG.SemilinearFunctor.map_smul_id_rightDerived`: if a functor maps multiplication by `a` to
  multiplication by `b`, then so does its right derived functor.

## References

* [Stacks Project, Tag 099J](https://stacks.math.columbia.edu/tag/099J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open scoped IsMulCommutative

universe u

namespace CategoryTheory.Linear

/-- Multiplication by `a` on `M` is the value at `M` of the element of the centre that `a` defines.
-/
theorem smul_id_eq_toCatCenter_app {A : Type*} [Ring A] {C : Type*} [Category C] [Preadditive C]
    [Linear A C] (a : A) (M : C) : a • 𝟙 M = (Linear.toCatCenter A C a).app M := rfl

end CategoryTheory.Linear

namespace DCAG.SemilinearFunctor

/-- A linear functor maps multiplication by `a` to multiplication by `a`. -/
private theorem map_smul_id_eq {R : Type*} [Ring R] {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear R A] [Linear R B] (F : A ⥤ B) [F.Linear R]
    (a : R) (M : A) : F.map (a • 𝟙 M) = a • 𝟙 (F.obj M) := by
  rw [CategoryTheory.Functor.map_smul, CategoryTheory.Functor.map_id]

/-- If `F` maps multiplication by `a` to multiplication by `b`, then so does the functor on
complexes. -/
theorem map_smul_id_mapHomologicalComplex
    {R S : Type*} [Ring R] [Ring S] {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear R A] [Linear S B]
    (F : A ⥤ B) [F.Additive] (a : R) (b : S)
    (h : ∀ M : A, F.map (a • 𝟙 M) = b • 𝟙 (F.obj M))
    {ι : Type*} (c : ComplexShape ι) (E : HomologicalComplex A c) :
    (F.mapHomologicalComplex c).map (a • 𝟙 E) =
      b • 𝟙 ((F.mapHomologicalComplex c).obj E) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  change F.map ((a • 𝟙 E).f n) = _
  rw [HomologicalComplex.smul_f_apply, HomologicalComplex.smul_f_apply,
    HomologicalComplex.id_f, HomologicalComplex.id_f]
  exact h (E.X n)

/-- If `F` maps multiplication by `a` to multiplication by `b`, then so does the functor on homotopy
categories. -/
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
    map_smul_id_mapHomologicalComplex F a b h c E]
  exact map_smul_id_eq (HomotopyCategory.quotient B c) b _

/-- If `F` maps multiplication by `a` to multiplication by `b`, then so does its composition with a
linear functor. -/
theorem map_smul_id_comp
    {R S : Type*} [Ring R] [Ring S] {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Preadditive B] [Preadditive C] [Linear R A] [Linear S B] [Linear S C]
    (F : A ⥤ B) (G : B ⥤ C) [Functor.Linear S G] (a : R) (b : S)
    (h : ∀ M : A, F.map (a • 𝟙 M) = b • 𝟙 (F.obj M)) (M : A) :
    (F ⋙ G).map (a • 𝟙 M) = b • 𝟙 ((F ⋙ G).obj M) :=
  (congrArg G.map (h M)).trans (map_smul_id_eq G b (F.obj M))

/-- If `G` maps multiplication by `a` to multiplication by `b`, then so does its right derived
functor. -/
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

/-- The structure sheaf on a slice of a ringed site is commutative. -/
local instance isMulComm (Z : RingedSite.{u, u, u}) (U : Z.C) :
    ∀ W, IsMulCommutative
      (((DCAG.SheafOfModules.Tensor.ringSheaf Z.O).over U).obj.obj W) := fun W ↦ by
  change IsMulCommutative (Z.O.obj.obj (op W.unop.left))
  infer_instance

/-- The structure sheaf of a localized ringed site is commutative. -/
local instance isMulCommLocalized (Z : RingedSite.{u, u, u}) (U : Z.C) :
    ∀ W, IsMulCommutative
      ((DCAG.SheafOfModules.Tensor.ringSheaf (Z.over U).ringedTopos.O).obj.obj W) := fun W ↦ by
  change IsMulCommutative (Z.O.obj.obj (op W.unop.left))
  infer_instance

/-- The functor of a localized morphism of ringed sites is continuous. -/
local instance isContinuous_localized :
    (f.localized V).toRingedToposSiteHom.u.IsContinuous
      (Y.over V).ringedTopos.J (X.over (f.u.obj V)).ringedTopos.J :=
  (f.localized V).isContinuous

/-- The category of sheaves of modules on a slice is linear over its centre. -/
@[instance_reducible]
local instance overLinear (Z : RingedSite.{u, u, u}) (U : Z.C) :
    Linear (CatCenter (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Z.O).over U)))
      (SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf Z.O).over U)) :=
  Linear.ofRingMorphism (RingHom.id _)

end AlgebraicGeometry.RingedSite
