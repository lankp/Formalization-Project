/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, texts, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.Tags.StacksAttribute

/-!
# The genus of a scheme over a field

## Main definitions

* `AlgebraicGeometry.structureSheafCohomology`: the cohomology $H^i(X, \mathcal{O}_X)$ of a scheme
  over an affine scheme $\operatorname{Spec} R$, as an $R$-module.
* `AlgebraicGeometry.genus`: the genus $\dim_k H^1(X, \mathcal{O}_X)$ of a scheme over a field $k$.

## Implementation notes

The cohomology is the right derived functor of the functor that pushes a module forward to
$\operatorname{Spec} R$ and takes global sections, so that it is an $R$-module. The genus is
defined for every scheme over a field.

## References

* [Stacks Project, Tag 0BY7](https://stacks.math.columbia.edu/tag/0BY7)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The cohomology `Hⁱ(X, 𝒪_X)` of a scheme `X` over `Spec R`, as an `R`-module; reducible for the
module structure. -/
noncomputable abbrev structureSheafCohomology {R : Type u} [CommRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) (i : ℕ) : ModuleCat.{u} R :=
  letI : (moduleSpecΓFunctor (R := .of R)).Additive := ⟨by intro M N φ ψ; ext x; rfl⟩
  ((((Scheme.Modules.pushforward f) ⋙ moduleSpecΓFunctor).rightDerived i).obj
    (SheafOfModules.unit X.ringCatSheaf))

/-- The genus `dim_k H¹(X, 𝒪_X)` of a scheme `X` over a field `k`. -/
@[stacks 0BY7, stacks 0B9W "smooth projective geometrically irreducible curve over a field"]
noncomputable def genus {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : ℕ := Module.finrank k (structureSheafCohomology f 1)

/-- The genus of `X` over `k` is the dimension of `H¹(X, 𝒪_X)`. -/
@[simp] theorem genus_eq_finrank_structureSheafCohomology {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    genus f = Module.finrank k (structureSheafCohomology f 1) := rfl

end AlgebraicGeometry
