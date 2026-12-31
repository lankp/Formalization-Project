/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/ExtendScalarsUlift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Extension of scalars and the tensor product of an algebra

Extension of scalars along `algebraMap R S` uses the `R`-module structure `Module.compHom S
(algebraMap R S)` on `S`, which is not `Algebra.toModule` by definition.

## Main definitions

* `ModuleCat.extendScalarsAlgebraEquiv`: the `S`-linear equivalence from extension of scalars to `S
  ⊗[R] M`, for independent universes.
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct
open scoped ChangeOfRings

universe u₁ u₂ v w

namespace ModuleCat

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] [Algebra R S]

/-- Extension of scalars of `M` along `algebraMap R S` is `S ⊗[R] M`; the map is the identity on
elements. -/
def extendScalarsAlgebraEquiv (M : ModuleCat.{w} R) :
    ((ModuleCat.extendScalars (algebraMap R S)).obj M) ≃ₗ[S] S ⊗[R] M := by
  have hcomm : SMulCommClass R S ((ModuleCat.restrictScalars (algebraMap R S)).obj
      (ModuleCat.of S S)) :=
    ⟨fun r s t ↦ mul_left_comm (algebraMap R S r) s (t : S)⟩
  let e : (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S) ≃ₗ[R] S :=
    { AddEquiv.refl S with map_smul' := fun r s ↦ (Algebra.smul_def (R := R) (A := S) r s).symm }
  let e' : ((ModuleCat.extendScalars (algebraMap R S)).obj M) ≃+ (S ⊗[R] M) :=
    (TensorProduct.congr e (LinearEquiv.refl R M)).toAddEquiv
  refine { e' with map_smul' := ?_ }
  change ∀ (s : S) (z : (ModuleCat.extendScalars (algebraMap R S)).obj M),
    e' (s • z) = s • e' z
  intro s z
  induction z using TensorProduct.inductionOn with
  | tmul t m => rfl
  | add z z' hz hz' =>
      calc
        e' (s • (z + z')) = e' (s • z + s • z') := congrArg e' (smul_add s z z')
        _ = e' (s • z) + e' (s • z') := e'.map_add _ _
        _ = s • e' z + s • e' z' := congrArg₂ (· + ·) hz hz'
        _ = s • (e' z + e' z') := (smul_add s _ _).symm
        _ = s • e' (z + z') := congrArg (fun x ↦ s • x) (e'.map_add z z').symm

/-- The equivalence `extendScalarsAlgebraEquiv` sends `s ⊗ m` to `s ⊗ m`. -/
@[simp]
lemma extendScalarsAlgebraEquiv_apply_tmul (M : ModuleCat.{w} R) (s : S) (m : M) :
    extendScalarsAlgebraEquiv (S := S) M (s ⊗ₜ[R, algebraMap R S] m) = s ⊗ₜ[R] m := rfl

end ModuleCat

end
