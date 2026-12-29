/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Tor/TorOneBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.Equalizer
public import Preliminaries.Tags.StacksAttribute

/-!
# Base change for `Tor₁`

## Main definitions

* `DCAG.TorOneBaseChange.restrictScalarsSelfEquiv`: the two `R`-module structures on an `R`-algebra
  `S` agree.
* `DCAG.TorOneBaseChange.tensorRestrictScalarsEquiv`: the induced isomorphism of tensor products.
* `DCAG.TorOneBaseChange.tensorEquivExtendScalars`: `S ⊗[R] A` is the extension of scalars of the
  category of modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace DCAG.TorOneBaseChange

universe u

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R'] [Algebra R R']
  {R'' : Type u} [CommRing R''] [Algebra R' R''] [Algebra R R''] [IsScalarTower R R' R'']

/-- The base-change functor `extendScalars (R → S) = S ⊗ᴿ (-)` is additive. -/
noncomputable instance extendScalars_additive {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) : (ModuleCat.extendScalars.{u, u, u} f).Additive := by
  have : PreservesColimitsOfShape (Discrete WalkingPair)
      (ModuleCat.extendScalars.{u, u, u} f) := inferInstance
  have : PreservesBinaryBiproducts (ModuleCat.extendScalars.{u, u, u} f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts (ModuleCat.extendScalars.{u, u, u} f)

/-! ### The derived functor `Tor₁ᴿ(M, S)` as an `S`-module -/

variable {F2 F1 F0 : Type u} [AddCommGroup F2] [Module R F2] [AddCommGroup F1] [Module R F1]
  [AddCommGroup F0] [Module R F0]

/-- The `R`-linear identity between the ambient `R`-module structure on `S` (via
`Algebra R S`) and the one used by `ModuleCat.extendScalars (algebraMap R S)` (via
`restrictScalars`).  These structures agree propositionally (`Algebra.smul_def`) but are
distinct instances, so we record the transport explicitly. -/
noncomputable def restrictScalarsSelfEquiv (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] :
    (S) ≃ₗ[R] ((ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S) : Type u) where
  toFun := id; invFun := id; left_inv := fun _ => rfl; right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := by intro r s; change (r • s : S) = _; rw [Algebra.smul_def]; rfl

/-- The induced `R`-linear transport on tensor products. -/
noncomputable def tensorRestrictScalarsEquiv (S : Type u) [CommRing S] [Algebra R S]
    (A : ModuleCat.{u} R) :
    (S ⊗[R] (A : Type u)) ≃ₗ[R]
      (((ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S) : Type u) ⊗[R] (A :
          Type u)) :=
  TensorProduct.congr (restrictScalarsSelfEquiv R S) (LinearEquiv.refl R (A : Type u))

-- needed: the structure fields of `tensorEquivExtendScalars` are only definitionally the
-- required maps once `restrictScalars`/`extendScalars` are unfolded past the default transparency
set_option backward.isDefEq.respectTransparency false in
/-- The `S`-linear transport `S ⊗[R] A ≃ₗ[S] (extendScalars (algebraMap R S)).obj A`,
identifying the ambient base change with the genuine functorial one. -/
noncomputable def tensorEquivExtendScalars (S : Type u) [CommRing S] [Algebra R S]
    (A : ModuleCat.{u} R) :
    (S ⊗[R] (A : Type u)) ≃ₗ[S] ((ModuleCat.extendScalars (algebraMap R S)).obj A : Type u) where
  toFun := tensorRestrictScalarsEquiv S A; invFun := (tensorRestrictScalarsEquiv S A).symm
  left_inv := (tensorRestrictScalarsEquiv S A).left_inv
  right_inv := (tensorRestrictScalarsEquiv S A).right_inv
  map_add' := (tensorRestrictScalarsEquiv S A).map_add'
  map_smul' := by
    intro c x
    induction x using TensorProduct.inductionOn with
    | tmul s a =>
        rw [TensorProduct.smul_tmul']
        change tensorRestrictScalarsEquiv S A ((c * s) ⊗ₜ[R] a)
          = c • tensorRestrictScalarsEquiv S A (s ⊗ₜ[R] a)
        simp only [tensorRestrictScalarsEquiv, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
          restrictScalarsSelfEquiv, LinearEquiv.coe_mk]
        rw [TensorProduct.smul_tmul']; rfl
    | add x y hx hy => rw [map_add, smul_add, map_add, hx, hy, smul_add]

end DCAG.TorOneBaseChange

end
