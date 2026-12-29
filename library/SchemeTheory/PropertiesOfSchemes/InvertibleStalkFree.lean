/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/InvertibleStalkFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators

/-!
# The stalk of an invertible module is free of rank one

Let `X` be a scheme and `L` an invertible `𝒪_X`-module. Near every point `x` there is a section
of `L` whose germ `m` is a *stalk basis* in the sense of `DCAG.Divisors.IsStalkBasis`
(bijectivity of `r ↦ r • m`). Such a germ generates `L_x`, the stalk `L_x` is free of rank one
on it, and `L_x ≃ₗ 𝒪_{X, x}` by the coordinate in that basis.

For any `𝒪_X`-module `F`, tensoring with `L` does not change the stalk:
`(F ⊗_{𝒪_X} L)_x ≃ₗ F_x`, by the comparison of Tag 01CB followed by `L_x ≃ₗ 𝒪_{X, x}` and
`F_x ⊗ 𝒪_{X, x} ≃ₗ F_x`. This isomorphism carries the product of `n ∈ F_x` with the stalk
basis back to `n`.

## Main definitions

* `DCAG.Divisors.IsStalkBasis.linearEquiv`: multiplication by a stalk basis, as an
  isomorphism `𝒪_{X, x} ≃ₗ L_x`.
* `DCAG.Divisors.IsStalkBasis.coord`: its inverse, the coordinate of `L_x` in the basis.
* `DCAG.Divisors.IsStalkBasis.basis`: the stalk basis read as a `Basis (Fin 1)`.

## Main results

* `DCAG.InvertibleStalk.exists_germ_isStalkBasis`: an invertible module has, near any point, a
  section whose germ is a stalk basis there.

## References

* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct

universe u

namespace DCAG.Divisors

variable {X : Scheme.{u}} {L : X.Modules} {x : X} {m : L.presheaf.stalk x}

/-- **Multiplication by a stalk basis**, as an isomorphism `𝒪_{X, x} ≃ₗ L_x`. -/
def IsStalkBasis.linearEquiv (hm : IsStalkBasis L x m) :
    X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] L.presheaf.stalk x :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ↑(X.presheaf.stalk x) ↑(L.presheaf.stalk x) m) hm

/-- `IsStalkBasis.linearEquiv` sends `r` to `r • m`. -/
@[simp] theorem IsStalkBasis.linearEquiv_apply (hm : IsStalkBasis L x m)
    (r : X.presheaf.stalk x) : hm.linearEquiv r = r • m := rfl

/-- `IsStalkBasis.linearEquiv` sends `1` to the stalk basis. -/
@[simp] theorem IsStalkBasis.linearEquiv_one (hm : IsStalkBasis L x m) :
    hm.linearEquiv 1 = m := (hm.linearEquiv_apply 1).trans (one_smul _ m)

/-- **The coordinate of the stalk in a stalk basis**, `L_x ≃ₗ 𝒪_{X, x}`: the inverse of
multiplication by the basis. -/
def IsStalkBasis.coord (hm : IsStalkBasis L x m) :
    L.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x :=
  hm.linearEquiv.symm

/-- The coordinate of `r • m` is `r`. -/
@[simp] theorem IsStalkBasis.coord_smul (hm : IsStalkBasis L x m) (r : X.presheaf.stalk x) :
    hm.coord (r • m) = r :=
  hm.linearEquiv.symm_apply_apply r

/-- The coordinate of the stalk basis itself is `1`. -/
@[simp] theorem IsStalkBasis.coord_self (hm : IsStalkBasis L x m) : hm.coord m = 1 :=
  (congrArg (fun y : L.presheaf.stalk x => hm.coord y)
    (one_smul ↑(X.presheaf.stalk x) m).symm).trans (hm.coord_smul 1)

/-- The inverse of the coordinate sends `r` to `r • m`. -/
@[simp] theorem IsStalkBasis.coord_symm_apply (hm : IsStalkBasis L x m)
    (r : X.presheaf.stalk x) : hm.coord.symm r = r • m := rfl

/-- Every element of the stalk is its coordinate times the stalk basis. -/
@[simp] theorem IsStalkBasis.smul_coord (hm : IsStalkBasis L x m) (n : L.presheaf.stalk x) :
    hm.coord n • m = n :=
  hm.linearEquiv.apply_symm_apply n

/-- **The stalk is free of rank one on a stalk basis**, read as a one-element `Basis`. -/
def IsStalkBasis.basis (hm : IsStalkBasis L x m) :
    Module.Basis (Fin 1) ↑(X.presheaf.stalk x) ↑(L.presheaf.stalk x) :=
  (Module.Basis.singleton (Fin 1) ↑(X.presheaf.stalk x)).map hm.linearEquiv

/-- The one element of `IsStalkBasis.basis` is the stalk basis. -/
@[simp] theorem IsStalkBasis.basis_apply (hm : IsStalkBasis L x m) (i : Fin 1) :
    hm.basis i = m :=
  ((Module.Basis.singleton (Fin 1) ↑(X.presheaf.stalk x)).map_apply hm.linearEquiv i).trans
    ((congrArg (fun y : X.presheaf.stalk x => hm.linearEquiv y)
      (Module.Basis.singleton_apply (Fin 1) ↑(X.presheaf.stalk x) i)).trans hm.linearEquiv_one)

end DCAG.Divisors

namespace DCAG.InvertibleStalk

open DCAG.Divisors

variable {X : Scheme.{u}}

/-! ### The stalk of an invertible module -/

/-- **An invertible module has a trivializing basis near every point.** Some open neighbourhood
of `x` carries a section of `L` whose germ at `x` is a basis of the free rank-one
`𝒪_{X, x}`-module `L_x`. -/
theorem exists_germ_isStalkBasis (L : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (x : X) :
    ∃ (V : X.Opens) (hx : x ∈ V) (e : Γ(L, V)),
      IsStalkBasis L x (L.presheaf.germ V x hx e) := by
  obtain ⟨V, hx, e, he⟩ := isTrivializedNear_of_isInvertible L x
  exact ⟨V, hx, e, he x hx⟩

end DCAG.InvertibleStalk

end
