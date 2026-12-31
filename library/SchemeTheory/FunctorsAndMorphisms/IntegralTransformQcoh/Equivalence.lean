/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FunctorsAndMorphisms/IntegralTransformQcoh/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Indization.ParallelPair
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.CategoryTheory.ObjectProperty.Ind
public import Mathlib.CategoryTheory.Preadditive.LiftToFinset
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.CategoryTheory.Presentable.Type
public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import SchemeTheory.CohomologyOfSchemes.Duality.AffinePushforwardQcohExact
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineQcohUnit.Equivalence
import Preliminaries.HomologicalAlgebra.DerivedCoherent.SerreClass

/-!
# Multiplication by a global section

## Main definitions

* `AlgebraicGeometry.IntegralTransformQcoh.sectionScalar`: the multiplication by a global section of
  the structure sheaf, as an endomorphism of a sheaf of modules.

## Main results

* `AlgebraicGeometry.IntegralTransformQcoh.sectionScalar_unit_surjective`: every endomorphism of the
  structure sheaf as a module over itself is the multiplication by a global section.
* `AlgebraicGeometry.IntegralTransformQcoh.sectionScalar_base`: for a scheme over `R`, the
  multiplication by the image of `r` in the global sections is the action of `r`.

## References

* [Stacks Project, Tag 0FZB](https://stacks.math.columbia.edu/tag/0FZB)
* [Stacks Project, Tag 0GNQ](https://stacks.math.columbia.edu/tag/0GNQ)
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.IntegralTransformQcoh

attribute [local implicit_reducible] TopCat.Sheaf
  AlgebraicGeometry.Scheme.Modules CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

open scoped IsMulCommutative

/-- The multiplication by a global section of the structure sheaf, as an endomorphism of a sheaf of
modules. -/
noncomputable def sectionScalar (X : Scheme.{u}) (a : Γ(X, ⊤))
    (M : X.Modules) : M ⟶ M where
  val.app U := by
    let : CommRing (X.ringCatSheaf.obj.obj U) :=
      inferInstanceAs (CommRing (X.presheaf.obj U))
    exact ModuleCat.ofHom
      ((show X.ringCatSheaf.obj.obj U from X.presheaf.map U.unop.leTop.op a) •
        LinearMap.id (R := X.ringCatSheaf.obj.obj U) (M := M.val.obj U))
  val.naturality {U V} f := by
    ext x
    change (show X.ringCatSheaf.obj.obj V from X.presheaf.map V.unop.leTop.op a) •
        (show M.val.obj V from M.val.map f x) =
      M.val.map f
        ((show X.ringCatSheaf.obj.obj U from X.presheaf.map U.unop.leTop.op a) • x)
    rw [M.val.map_smul]
    congr 1
    exact (congrArg (fun k ↦ k a) (X.presheaf.map_comp U.unop.leTop.op f))

/-- Every endomorphism of the structure sheaf as a module over itself is the multiplication by a
global section. -/
lemma sectionScalar_unit_surjective (X : Scheme.{u})
    (f : SheafOfModules.unit X.ringCatSheaf ⟶ SheafOfModules.unit X.ringCatSheaf) :
    ∃ a, sectionScalar X a _ = f := by
  refine ⟨f.val.app (.op ⊤) (1 : Γ(X, ⊤)), ?_⟩
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change X.presheaf.obj U at x
  have h := PresheafOfModules.naturality_apply f.val U.unop.leTop.op (1 : Γ(X, ⊤))
  change f.val.app U (X.presheaf.map U.unop.leTop.op 1) =
    X.presheaf.map U.unop.leTop.op (f.val.app (.op ⊤) (1 : Γ(X, ⊤))) at h
  rw [map_one] at h
  change X.presheaf.map U.unop.leTop.op (f.val.app (.op ⊤) (1 : Γ(X, ⊤))) * x = f.val.app U x
  exact (congrArg (fun r ↦ r * x) h.symm).trans
    ((mul_comm _ _).trans
      (((f.val.app U).hom.map_smul x (1 : X.presheaf.obj U)).symm.trans
        (congrArg (f.val.app U).hom (mul_one x))))

/-- For a scheme over `R`, the multiplication by the image of `r` in the global sections is the
action of `r`. -/
lemma sectionScalar_base (R : Type u) [CommRing R]
    (X : Over (Spec (.of R))) (r : R) (M : X.left.Modules) :
    letI : Linear R X.left.Modules := AlgebraicGeometry.modulesLinear R X
    sectionScalar X.left (X.hom.appTop ((Scheme.ΓSpecIso (.of R)).inv r)) M = r • 𝟙 M := by
  dsimp only
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (show X.left.ringCatSheaf.obj.obj U from X.left.presheaf.map U.unop.leTop.op
      (X.hom.appTop ((Scheme.ΓSpecIso (.of R)).inv r))) • x =
    ((AlgebraicGeometry.baseScalar R X r).app M).val.app U x
  rfl

end AlgebraicGeometry.IntegralTransformQcoh
