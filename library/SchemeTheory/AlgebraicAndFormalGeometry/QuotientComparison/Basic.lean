/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/QuotientComparison/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice

/-!
# The unit of an adjunction on a quotient

## Main results

* `DCAG.Algebraization.isIso_map_of_unit_fac`: a left adjoint maps a quotient `A ⟶ Q` to an
  isomorphism if the unit of `A` factors through `Q`. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped AlgebraicGeometry

universe v₁ v₂ u₁ u₂ u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

/-- Let `L ⊣ R` be an adjunction and `q : A ⟶ Q` an epimorphism through which the unit `A ⟶ R(L(A))`
factors. Then `L(q)` is an isomorphism. -/
theorem isIso_map_of_unit_fac {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {A Q : C} (q : A ⟶ Q) [Epi q]
    (c : Q ⟶ R.obj (L.obj A)) (hc : q ≫ c = adj.unit.app A) :
    IsIso (L.map q) := by
  have := adj.isLeftAdjoint
  have h1 : L.map q ≫ (adj.homEquiv Q (L.obj A)).symm c = 𝟙 (L.obj A) := by
    apply (adj.homEquiv A (L.obj A)).injective
    rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, hc,
      Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  refine ⟨(adj.homEquiv Q (L.obj A)).symm c, h1, ?_⟩
  rw [← cancel_epi (L.map q), ← Category.assoc, h1, Category.id_comp, Category.comp_id]

variable {X Z : Scheme.{u}}

/-- A function on `U ⊆ X` that is zero on `f⁻¹(U)` annihilates the sections on `U` of direct images
along `f`. -/
theorem pushforward_smul_eq_zero (f : Z ⟶ X) {M : Z.Modules} {U : X.Opens}
    {a : Γ(X, U)} (ha : f.app U a = 0) (t : Γ((Scheme.Modules.pushforward f).obj M, U)) :
    a • t = 0 := by
  change (f.app U a) • (show Γ(M, f ⁻¹ᵁ U) from t) = 0
  rw [ha, zero_smul]

end DCAG.Algebraization
