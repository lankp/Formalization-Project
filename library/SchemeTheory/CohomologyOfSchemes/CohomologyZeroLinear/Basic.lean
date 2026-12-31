/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CohomologyZeroLinear/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.EulerCharAdditivity.Basic

/-!
# Cohomology in degree zero over a field

Let `X` be a scheme over a field `k` and `ℱ` a module on `X`.  Then `H⁰(X, ℱ)` is the `k`-vector
space `Γ(X, ℱ)`.

## Main definitions

* `AlgebraicGeometry.restrictScalarsOverBase`: modules over `Γ(X, 𝒪_X)` as vector spaces over `k`.
* `AlgebraicGeometry.cohomologyOverFieldZeroLinearIso`: the isomorphism `H⁰(X, ℱ) ≅ Γ(X, ℱ)` over
  `k`. -/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The restriction of scalars from `Γ(X, 𝒪_X)` to `k`, for a scheme `X` over `k`. -/
abbrev restrictScalarsOverBase : ModuleCat.{u} Γ(X, ⊤) ⥤ ModuleCat.{u} k :=
  ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom

/-- The isomorphism `H⁰(X, ℱ) ≅ Γ(X, ℱ)` of vector spaces over `k`. -/
def cohomologyOverFieldZeroLinearIso (F : X.Modules) :
    cohomologyOverField k f F 0 ≅
      (restrictScalarsOverBase k f).obj
        ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).obj F) :=
  (restrictScalarsOverBase k f).mapIso
    ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerivedZeroIsoSelf.app F)

end AlgebraicGeometry
