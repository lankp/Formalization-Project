/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineCohomologyVanishing/InternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.LocallyProjective

/-!
# Locally projective modules and isomorphisms

## Main results

* `AlgebraicGeometry.Scheme.Modules.isLocallyProjective_of_iso`: a module isomorphic to a locally
  projective one is locally projective.

## References

* [Stacks Project, Tag 05JP](https://stacks.math.columbia.edu/tag/05JP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A sheaf of modules isomorphic to a locally projective one is locally projective. -/
theorem isLocallyProjective_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (hM : IsLocallyProjective M) : IsLocallyProjective N := by
  intro U hU
  let : Module Γ(X, U) Γ(N, U) := (N.val.obj (.op U)).isModule
  let φ : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
    { toFun := fun x ↦ e.hom.app U x
      map_add' := fun x y ↦ map_add (e.hom.app U).hom x y
      map_smul' := fun r x ↦ Scheme.Modules.Hom.app_smul e.hom r x }
  exact @Module.Projective.of_equiv' Γ(X, U) _ Γ(N, U) _ (N.val.obj (.op U)).isModule
    Γ(M, U) _ (M.val.obj (.op U)).isModule (hM U hU)
    (LinearEquiv.ofBijective φ (ConcreteCategory.bijective_of_isIso (e.hom.app U)))

end AlgebraicGeometry.Scheme.Modules
