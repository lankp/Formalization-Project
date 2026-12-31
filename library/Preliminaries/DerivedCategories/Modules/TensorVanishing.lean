/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Colimits
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorsTriangle
public import Preliminaries.DerivedCategories.PostnikovSystems
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.DerivedCategory.ProductsAndCoproducts
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Preliminaries.Categories.Monoidal.LinearVanishing
public import Preliminaries.Categories.ObjectProperty.Kernel
public import Preliminaries.DerivedCategories.Modules.SubcomplexLocalizing
public import Preliminaries.DerivedCategories.Quotient

/-!
# Vanishing of tensor products in the derived category of a ring

Let `D(R)` have a monoidal structure `⊗` that is linear over `R` and, in the second variable,
triangulated and compatible with coproducts, such as the derived tensor product.  Then `K ⊗ W` is
zero if some `s ∈ R` is zero on `K` and invertible on `W`, and also if every element of the complex
`W` is annihilated by some `s` of a multiplicative set whose elements are invertible on `K`.

The objects that an exact functor sends to zero form a triangulated subcategory (Stacks 05RC); it is
closed under retracts and under the colimits that the functor preserves
(`Preliminaries.Categories.ObjectProperty.Kernel`).

## Main results

* `CategoryTheory.Functor.instIsTriangulatedKernel`: the kernel of an exact functor.
* `DerivedCategory.isZero_tensorObj_of_forall_exists_smul_eq_zero`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 05RC.

## Tags

derived category, tensor product, localizing subcategory
-/

@[expose] public section

universe u w

open CategoryTheory Limits Pretriangulated MonoidalCategory ZeroObject DCAG.SubcomplexEnlargement

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [F.CommShift ℤ] [F.IsTriangulated]

/-- The kernel of an exact functor is a triangulated subcategory (Stacks 05RC,
`CategoryTheory.Functor.isTriangulated_and_isSaturated_kernel`). -/
instance instIsTriangulatedKernel : F.kernel.IsTriangulated :=
  F.isTriangulated_and_isSaturated_kernel.1

end CategoryTheory.Functor

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- Multiplication by `s` is invertible in `D(R)` on a complex if `s` acts bijectively on its
terms. -/
theorem isIso_smul_id_Q_obj (s : R) (C : CochainComplex (ModuleCat.{u} R) ℤ)
    (h : ∀ i, Function.Bijective fun x : C.X i ↦ s • x) : IsIso (s • 𝟙 (Q.obj C)) := by
  have : IsIso (s • 𝟙 C) := by
    have (i : ℤ) : IsIso ((s • 𝟙 C).f i) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (h i)
    exact HomologicalComplex.Hom.isIso_of_components _
  have h' : s • 𝟙 (Q.obj C) = Q.map (s • 𝟙 C) := by rw [Functor.map_smul, Q.map_id]
  rw [h']
  infer_instance

/-- Multiplication by `s` is zero in `D(R)` on a complex if `s` annihilates its terms. -/
theorem smul_id_Q_obj_eq_zero (s : R) (C : CochainComplex (ModuleCat.{u} R) ℤ)
    (h : ∀ i, ∀ x : C.X i, s • x = 0) : s • 𝟙 (Q.obj C) = 0 := by
  have h' : s • 𝟙 C = 0 := by
    ext i x
    exact h i x
  rw [← Q.map_id, ← Functor.map_smul, h', Functor.map_zero]

variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} R))]
  [MonoidalPreadditive (DerivedCategory (ModuleCat.{u} R))]
  [MonoidalLinear R (DerivedCategory (ModuleCat.{u} R))]

variable [∀ K : DerivedCategory (ModuleCat.{u} R), (tensorLeft K).CommShift ℤ]
  [∀ K : DerivedCategory (ModuleCat.{u} R), (tensorLeft K).IsTriangulated]
  [∀ (K : DerivedCategory (ModuleCat.{u} R)) (J : Type u),
    PreservesColimitsOfShape (Discrete J) (tensorLeft K)]

/-- Let `M` be a multiplicative set whose elements are invertible on `K`, and `W` a complex each of
whose elements is annihilated by an element of `M`.  Then `K ⊗ W = 0`. -/
theorem isZero_tensorObj_of_forall_exists_smul_eq_zero (M : Submonoid R)
    (K : DerivedCategory (ModuleCat.{u} R)) (hK : ∀ s ∈ M, IsIso (s • 𝟙 K))
    (W : CochainComplex (ModuleCat.{u} R) ℤ) (hW : ∀ i, ∀ x : W.X i, ∃ s ∈ M, s • x = 0) :
    IsZero (K ⊗ Q.obj W) := by
  let F (s : M) : SubcomplexFamily W := ⟨fun i ↦ LinearMap.ker (LinearMap.lsmul R (W.X i) s.1),
    fun i j x hx ↦ ((W.d i j).hom.map_smul s.1 x).symm.trans
      ((congrArg _ hx).trans (map_zero _))⟩
  let : Preorder M := Preorder.lift F
  have : IsDirectedOrder M := ⟨fun s t ↦ ⟨s * t, fun i x (hx : s.1 • x = 0) ↦
    show (s.1 * t.1) • x = 0 by rw [mul_comm, mul_smul, hx, smul_zero],
    fun i x (hx : t.1 • x = 0) ↦ show (s.1 * t.1) • x = 0 by rw [mul_smul, hx, smul_zero]⟩⟩
  exact prop_Q_obj_of_directed (tensorLeft K).kernel F (fun _ _ h ↦ h)
    (fun i x ↦ (hW i x).elim fun s h ↦ ⟨⟨s, h.1⟩, h.2⟩) fun s ↦
      MonoidalLinear.isZero_tensorObj_of_smul_id_right_eq_zero s.1 (hK s.1 s.2)
        (smul_id_Q_obj_eq_zero s.1 _ fun i x ↦ Subtype.ext x.2)

end DerivedCategory
