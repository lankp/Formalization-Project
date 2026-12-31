/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/DualBiproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualFiniteLocallyFree
public import SchemeTheory.Divisors.Reflexive.DualMap

/-!
# Duality is additive, and turns a finite biproduct into a finite biproduct

Let `X` be a scheme. Taking the dual `F ↦ F^∨ = SheafHom(F, 𝒪_X)` of an `𝒪_X`-module is
contravariant and *additive*: `(f + g)^∨ = f^∨ + g^∨` on morphisms. An additive contravariant
functor carries a biproduct to a biproduct, because the one identity characterising a biproduct
among bicones in a preadditive category — `∑ⱼ πⱼ ≫ ιⱼ = 𝟙` — is a sum of composites, and both
sums and composites are preserved (composites with the order reversed, which exchanges the two
families of structure maps of the bicone and so leaves the identity in the same shape).

## Main results

* `DCAG.AlgebraicGeometry.ReflexiveModules.dualMap_add`, `dualMap_zero` and `dualMap_sum` —
  additivity of duality on morphisms.

## Implementation notes

Additivity is checked on values: `dualPairing F (f^∨ t) W x = dualPairing G t W (f x)` holds by
definitional unfolding (`dualPairing_dualMap`), addition of morphisms of `𝒪_X`-modules is
pointwise on sections (`AlgebraicGeometry.Scheme.Modules.Hom.add_app`), and what is left is
additivity of one local functional, i.e. `map_add`. Vanishing is then deduced from additivity
rather than proved again, since `dualPairing` at `0` needs the same unfolding with the type of
the zero section supplied by hand.

The biproduct statement is phrased with `CategoryTheory.Limits.isBilimitOfTotal`, whose
hypothesis is exactly the sum identity above; the index type is `Finite` and the `Fintype`
needed to form the sum is supplied classically.

## References

* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

variable {X : Scheme.{u}}

/-! ### Additivity -/

/-- **Duality is additive on morphisms.** -/
public theorem dualMap_add {F G : X.Modules} (f g : F ⟶ G) :
    dualMap (f + g) = dualMap f + dualMap g := by
  refine hom_ext_dualSheaf fun U x W y => ?_
  simp only [dualPairing_dualMap, Scheme.Modules.Hom.add_app]
  change _ = dualPairing _ (Scheme.Modules.Hom.app (dualMap f) U x
      + Scheme.Modules.Hom.app (dualMap g) U x) W y
  change _ = dualPairing _ (Scheme.Modules.Hom.app (dualMap f) U x) W y
      + dualPairing _ (Scheme.Modules.Hom.app (dualMap g) U x) W y
  simp only [dualPairing_dualMap]
  exact map_add _ _ _

/-- **Duality sends the zero morphism to the zero morphism.** -/
public theorem dualMap_zero {F G : X.Modules} : dualMap (0 : F ⟶ G) = 0 :=
  have h : dualMap (0 : F ⟶ G) + (0 : dualSheaf G ⟶ dualSheaf F)
      = dualMap (0 : F ⟶ G) + dualMap (0 : F ⟶ G) := by
    rw [← dualMap_add, add_zero, add_zero]
  (add_left_cancel h).symm

end DCAG.AlgebraicGeometry.ReflexiveModules

end

end
