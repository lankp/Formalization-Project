/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Devissage/CompactGeneratedNatTransPositions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Preliminaries.Categories.EqToHomAbsorption
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorBimoduleCoproduct
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorCounitDevissage
public import Preliminaries.DifferentialGradedAlgebra.Module.HomotopyLifting
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.FibreCohomologyVanishing
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext

/-!
# Transformations of exact functors on a distinguished triangle

Let `τ : F ⟶ G` be a transformation of exact functors of triangulated categories that commutes with
the shift. If `τ` is an isomorphism on two objects of a distinguished triangle, it is one on the
third. Here the third object is the second or the first of the triangle.

## Main results

* `DCAG.CompactDevissage.isIso_app_obj₂`: `τ` is an isomorphism on the second object.
* `DCAG.CompactDevissage.isIso_app_obj₁`: `τ` is an isomorphism on the first object.

## References

* [Stacks Project, Tag 0FQE](https://stacks.math.columbia.edu/tag/0FQE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Pretriangulated

universe u₁ u₂ v₁ v₂

namespace DCAG.CompactDevissage

open DCAG.NatTransDevissage

section FiveLemma

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Limits.HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type u₂} [Category.{v₂} D'] [Preadditive D'] [Limits.HasZeroObject D'] [HasShift D' ℤ]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor D' n).Additive] [Pretriangulated D']
  {F G : D ⥤ D'} [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
  (τ : F ⟶ G) [NatTrans.CommShift τ ℤ]

/-- If `τ` is an isomorphism on the first and the third object of a distinguished triangle, it is
one on the second. -/
theorem isIso_app_obj₂ (T : Pretriangulated.Triangle D)
    (hT : T ∈ Pretriangulated.distinguishedTriangles) (h₁ : IsIso (τ.app T.obj₁))
    (h₃ : IsIso (τ.app T.obj₃)) : IsIso (τ.app T.obj₂) :=
  isIso_app_obj₃ τ T.invRotate
    (Pretriangulated.inv_rot_of_distTriang T hT)
    (isIso_app_shift τ h₃ (-1)) h₁

/-- If `τ` is an isomorphism on the second and the third object of a distinguished triangle, it is
one on the first. -/
theorem isIso_app_obj₁ (T : Pretriangulated.Triangle D)
    (hT : T ∈ Pretriangulated.distinguishedTriangles) (h₂ : IsIso (τ.app T.obj₂))
    (h₃ : IsIso (τ.app T.obj₃)) : IsIso (τ.app T.obj₁) := by
  have h : IsIso (τ.app ((CategoryTheory.shiftFunctor D (1 : ℤ)).obj T.obj₁)) :=
    isIso_app_obj₃ τ T.rotate
      (Pretriangulated.rot_of_distTriang T hT) h₂ h₃
  exact isIso_app_of_iso τ
    ((shiftFunctorCompIsoId D (1 : ℤ) (-1) (by lia)).app T.obj₁)
    (isIso_app_shift τ h (-1))

end FiveLemma

end DCAG.CompactDevissage
