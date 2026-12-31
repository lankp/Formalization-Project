/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedQuasiCoherent
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulOrthogonality.AffineComparison
import Preliminaries.DerivedCategories.Duality.KoszulOrthogonality.Abstract
import Preliminaries.DerivedCategories.Duality.CompactGeneration.AffineGenerator
public import Preliminaries.MoreOnAlgebra.Koszul.DerivedKoszul
public import Preliminaries.MoreOnAlgebra.Koszul.Tensor.Basic

/-!
# The derived tensor product of cones is the Koszul complex

Let `R` be a commutative ring and `x₁, …, x_q ∈ R`.  The derived tensor product
`K(x₁) ⊗^L ⋯ ⊗^L K(x_q)` of the mapping cones of the `x_i : R ⟶ R` is represented by the Koszul
complex `K_•(x₁, …, x_q)`.

## Main results

* `DerivedCategory.Koszul.nonempty_derivedKoszul_iso_obj`.

## References

* [Lan26m] P. Lank, §2.5, before Lemma 2.16.
* [Stacks] The Stacks Project, Tags 0621, 0625 and 0629.

## Tags

Koszul complex, mapping cone, derived tensor product
-/

public section

universe w u

open CategoryTheory MonoidalCategory Pretriangulated DerivedCategory.DerivedTensor
open DCAG.Koszul.Truncation

namespace DerivedCategory.Koszul

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- If the Koszul object of `s₁, …, s_r` is isomorphic to `K`, then that of `y, s₁, …, s_r` is
isomorphic to `K(y) ⊗^L K`: both are the cone of multiplication by `y`. -/
private theorem nonempty_derivedKoszul_cons_iso {r : ℕ} {s : Fin r → R}
    {K : DerivedCategory (ModuleCat.{u} R)} (e : derivedKoszul s ≅ K) (y : R) :
    Nonempty (derivedKoszul (Fin.cons y s : Fin (r + 1) → R) ≅ cone y ⊗ K) := by
  obtain ⟨b, c, hT⟩ := exists_derivedKoszul_snoc_triangle s y
  obtain ⟨δ, hT'⟩ := exists_distinguished_coneι_whiskerRight y K
  have hcone : Nonempty (derivedKoszul (Fin.snoc s y) ≅ cone y ⊗ K) := by
    obtain ⟨g, h₁, h₂⟩ := complete_distinguished_triangle_morphism _ _ hT hT' e.hom e.hom (by simp)
    have : IsIso g := isIso₃_of_isIso₁₂ (T := .mk _ b c) (T' := .mk _ _ δ)
      (Triangle.homMk _ _ e.hom e.hom g (by simp) h₁ h₂) hT hT' e.isIso_hom e.isIso_hom
    exact ⟨asIso g⟩
  let P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)) := fun L ↦ Nonempty (L ≅ cone y ⊗ K)
  have : P.IsClosedUnderIsomorphisms := ⟨fun f ⟨g⟩ ↦ ⟨f.symm ≪≫ g⟩⟩
  have h := derivedKoszul_comp_perm_mem P hcone (finRotate _).symm
  rwa [Fin.snoc_eq_cons_rotate, show (fun i ↦ (Fin.cons y s : Fin (r + 1) → R) (finRotate _ i)) ∘
    (finRotate _).symm = (Fin.cons y s : Fin (r + 1) → R) from
      funext fun i ↦ congrArg _ ((finRotate _).apply_symm_apply i)] at h

/-- The Koszul complex `K_•(x₁, …, x_q)` of a sequence in `R`, placed in degrees `-q, …, 0`
(AxiomMath's `Koszul.seqComplex`, [Stacks, Tag 0621]), represents the derived tensor product
`K(x₁) ⊗^L ⋯ ⊗^L K(x_q)` of the mapping cones of the `x_i`.  Both are the cone of multiplication by
`x₁` on the object of `x₂, …, x_q`. -/
theorem nonempty_derivedKoszul_iso_obj (x : List R) : Nonempty (derivedKoszul x.get ≅ obj x) := by
  induction x with
  | nil => exact ⟨DerivedCategory.Q.mapIso
      ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R)).mapIso
        (DCAG.Duality.Affine.seqComplexEmptyIso _) ≪≫
          HomologicalComplex.extendSingleIso _ _ 0 0 rfl) ≪≫ (unitIso R).symm⟩
  | cons y x ih =>
    obtain ⟨e⟩ := ih
    have h : (y :: x).get = (Fin.cons y x.get : Fin (x.length + 1) → R) :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    exact h ▸ nonempty_derivedKoszul_cons_iso e y

end DerivedCategory.Koszul
