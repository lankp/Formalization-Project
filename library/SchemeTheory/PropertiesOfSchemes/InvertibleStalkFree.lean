/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/InvertibleStalkFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators

/-!
# The stalk of an invertible module is free of rank one

Let `L` be a module on a scheme `X` and `m` a basis of the stalk `L_x` in the sense of
`DCAG.Divisors.IsStalkBasis`.

## Main definitions

* `DCAG.Divisors.IsStalkBasis.linearEquiv`: the isomorphism `𝒪_{X, x} ≃ₗ L_x`, `r ↦ r • m`.
* `DCAG.Divisors.IsStalkBasis.coord`: its inverse.
* `DCAG.Divisors.IsStalkBasis.basis`: the basis of `L_x` with the one element `m`.

## Main results

* `DCAG.InvertibleStalk.exists_germ_isStalkBasis`: an invertible module has, near every point, a
  section whose germ is a basis of the stalk.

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

/-- Multiplication by a basis of the stalk, as an isomorphism `𝒪_{X, x} ≃ₗ L_x`. -/
def IsStalkBasis.linearEquiv (hm : IsStalkBasis L x m) :
    X.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] L.presheaf.stalk x :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton ↑(X.presheaf.stalk x) ↑(L.presheaf.stalk x) m) hm

/-- The isomorphism `IsStalkBasis.linearEquiv` sends `r` to `r • m`. -/
@[simp] theorem IsStalkBasis.linearEquiv_apply (hm : IsStalkBasis L x m)
    (r : X.presheaf.stalk x) : hm.linearEquiv r = r • m := rfl

/-- The isomorphism `IsStalkBasis.linearEquiv` sends `1` to `m`. -/
@[simp] theorem IsStalkBasis.linearEquiv_one (hm : IsStalkBasis L x m) :
    hm.linearEquiv 1 = m := (hm.linearEquiv_apply 1).trans (one_smul _ m)

/-- The coordinate `L_x ≃ₗ 𝒪_{X, x}` with respect to a basis of the stalk. -/
def IsStalkBasis.coord (hm : IsStalkBasis L x m) :
    L.presheaf.stalk x ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x :=
  hm.linearEquiv.symm

/-- The coordinate of `r • m` is `r`. -/
@[simp] theorem IsStalkBasis.coord_smul (hm : IsStalkBasis L x m) (r : X.presheaf.stalk x) :
    hm.coord (r • m) = r :=
  hm.linearEquiv.symm_apply_apply r

/-- The coordinate of the basis element is `1`. -/
@[simp] theorem IsStalkBasis.coord_self (hm : IsStalkBasis L x m) : hm.coord m = 1 :=
  (congrArg (fun y : L.presheaf.stalk x ↦ hm.coord y)
    (one_smul ↑(X.presheaf.stalk x) m).symm).trans (hm.coord_smul 1)

/-- The inverse of the coordinate sends `r` to `r • m`. -/
@[simp] theorem IsStalkBasis.coord_symm_apply (hm : IsStalkBasis L x m)
    (r : X.presheaf.stalk x) : hm.coord.symm r = r • m := rfl

/-- Every element of the stalk is its coordinate times the basis element. -/
@[simp] theorem IsStalkBasis.smul_coord (hm : IsStalkBasis L x m) (n : L.presheaf.stalk x) :
    hm.coord n • m = n :=
  hm.linearEquiv.apply_symm_apply n

/-- The basis of `L_x` with the one element `m`. -/
def IsStalkBasis.basis (hm : IsStalkBasis L x m) :
    Module.Basis (Fin 1) ↑(X.presheaf.stalk x) ↑(L.presheaf.stalk x) :=
  (Module.Basis.singleton (Fin 1) ↑(X.presheaf.stalk x)).map hm.linearEquiv

/-- The element of `IsStalkBasis.basis` is `m`. -/
@[simp] theorem IsStalkBasis.basis_apply (hm : IsStalkBasis L x m) (i : Fin 1) :
    hm.basis i = m :=
  ((Module.Basis.singleton (Fin 1) ↑(X.presheaf.stalk x)).map_apply hm.linearEquiv i).trans
    ((congrArg (fun y : X.presheaf.stalk x ↦ hm.linearEquiv y)
      (Module.Basis.singleton_apply (Fin 1) ↑(X.presheaf.stalk x) i)).trans hm.linearEquiv_one)

end DCAG.Divisors

namespace DCAG.InvertibleStalk

open DCAG.Divisors

variable {X : Scheme.{u}}

/-- An invertible module has, on a neighbourhood of `x`, a section whose germ is a basis of the
stalk at `x`. -/
theorem exists_germ_isStalkBasis (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (x : X) :
    ∃ (V : X.Opens) (hx : x ∈ V) (e : Γ(L, V)),
      IsStalkBasis L x (L.presheaf.germ V x hx e) := by
  obtain ⟨V, hx, e, he⟩ := isTrivializedNear_of_isInvertible L x
  exact ⟨V, hx, e, he x hx⟩

end DCAG.InvertibleStalk
