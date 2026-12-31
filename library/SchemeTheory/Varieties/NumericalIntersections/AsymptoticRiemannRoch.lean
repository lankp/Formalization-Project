/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NumericalIntersections/AsymptoticRiemannRoch.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.Varieties.NumericalIntersections.Positivity

/-!
# Global sections over the ground field

For a module `ℱ` on a scheme `X` over a field `k`, the global sections `Γ(X, ℱ)` are a vector space
over `k`.

## Main definitions

* `AlgebraicGeometry.globalSectionsOverField`: `Γ(X, ℱ)` as a `k`-vector space.

## References

* [EGA, I 2.2.5]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter
open DCAG.SheafOfModules.TensorPower (tensorPower tensorPower_zero isInvertible_tensorPower)
open DCAG.SheafOfModules.Invertible (tensorProductIso)

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

/-! ### Global sections over the ground field -/

/-- The global sections `Γ(X, ℱ)` of a module on a scheme over a field `k`, as a `k`-vector space.
The scalars act through the ring homomorphism `k → Γ(X, 𝒪_X)` given by the structure morphism. -/
@[ega "I 2.2.5" "field base"]
noncomputable def globalSectionsOverField (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (F : X.Modules) : ModuleCat.{u} k :=
  (ModuleCat.restrictScalars
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ ⊤ (by simp)).hom).obj
    ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).obj F)

end AlgebraicGeometry
