/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineVanishingUnbounded/Tower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildeEquivalence.Basic

/-!
# Global sections of the truncations of a complex on an affine scheme

Let `M` be a complex of modules over a ring `R` and `m` an integer.

## Main results

* `AlgebraicGeometry.quasiIsoAt_globalSectionsOver_map_tilde_map_πTruncGE`: on `Spec R`, the global
  sections of the morphism from `M̃` to the module associated to the truncation `τ_{≥ m} M` form a
  quasi-isomorphism in the degrees `r ≥ m`.

## References

* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
-/

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
  DerivedCategory

universe u

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-! ### The complexes `M̃^•` and their truncations -/

variable (R : CommRingCat.{u})

/-- Let `M` be a complex of `R`-modules.  The global sections on `Spec R` of the morphism from `M̃`
to the complex associated to `τ_{≥ m} M` form a quasi-isomorphism in every degree `r ≥ m`. -/
theorem quasiIsoAt_globalSectionsOver_map_tilde_map_πTruncGE
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (m r : ℤ) (hr : m ≤ r) :
    QuasiIsoAt (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (M.πTruncGE m))) r := by
  have hnat := (tildeGlobalSectionsComplexUnit R).naturality (M.πTruncGE m)
  dsimp only [Functor.id_map, Functor.comp_map] at hnat
  have : IsIso ((tildeGlobalSectionsComplexUnit R).app M) :=
    NatIso.isIso_app_of_isIso _ _
  have : IsIso ((tildeGlobalSectionsComplexUnit R).app (M.truncGE m)) :=
    NatIso.isIso_app_of_isIso _ _
  have := M.quasiIsoAt_πTruncGE m r hr
  have : QuasiIsoAt ((tildeGlobalSectionsComplexUnit R).app M ≫
      ((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (M.πTruncGE m))) r := by
    rw [← hnat]
    infer_instance
  exact quasiIsoAt_of_comp_left ((tildeGlobalSectionsComplexUnit R).app M) _ r

end AlgebraicGeometry

end
