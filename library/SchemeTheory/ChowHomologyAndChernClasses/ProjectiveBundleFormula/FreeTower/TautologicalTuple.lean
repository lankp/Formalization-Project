/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProjectiveBundleFormula/FreeTower/Hyperplane.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.OverFunctorExact
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceModuli.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction

/-!
# The tautological tuple of a morphism to projective space

A morphism `X ⟶ ℙᵐ_ℤ` is an invertible module on `X` with `m + 1` generating sections, up to
isomorphism: the pullback of `𝒪(1)` with its coordinates.

## Main results

* `DCAG.Chow.FreeTower.isomorphic_tautological_pointsEquiv_symm`: the tautological tuple of the
  morphism classifying a tuple is that tuple.
* `DCAG.Chow.FreeTower.eq_of_isomorphic_tautological`: two morphisms to projective space with
  isomorphic tautological tuples are equal.
* `DCAG.Chow.FreeTower.isomorphic_tautological_comp`: the tautological tuple of a composite is the
  pullback of the tautological tuple.
* `DCAG.Chow.FreeTower.isInvertible_twistingSheafAtUniverse`: `𝒪(1)` on `ℙᵐ_ℤ` is invertible, in the
  spelling the zero scheme is formed in.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.ProjectiveSpaceModuli
open DCAG.AmpleProjectiveImmersion

universe u

namespace DCAG.Chow.FreeTower

attribute [local instance] MvPolynomial.gradedAlgebra

variable (m : ℕ)

/-- The tautological tuple of the morphism classifying a tuple is that tuple. -/
private theorem isomorphic_tautological_symm {X : Scheme.{u}} {n : ℕ} (t : GeneratingTuple X n) :
    Isomorphic (tautological ((pointsEquiv X n).symm ⟦t⟧)) t := by
  have h : pointsEquiv X n ((pointsEquiv X n).symm ⟦t⟧) = ⟦t⟧ := Equiv.apply_symm_apply _ _
  rw [pointsEquiv_apply] at h
  exact Quotient.exact h

section Tuples

variable {X Y : Scheme.{u}} {n : ℕ}

/-- An isomorphism of `𝒪_X`-modules undoes its inverse on sections. -/
theorem app_inv_app_hom {M N : X.Modules} (β : M ≅ N) (U : X.Opens) (x : Γ(M, U)) :
    Scheme.Modules.Hom.app β.inv U (Scheme.Modules.Hom.app β.hom U x) = x := by
  rw [← CategoryTheory.ConcreteCategory.comp_apply,
    show Scheme.Modules.Hom.app β.hom U ≫ Scheme.Modules.Hom.app β.inv U =
      Scheme.Modules.Hom.app (β.hom ≫ β.inv) U from rfl, β.hom_inv_id]
  simp

/-- The tautological tuple of the morphism classifying a tuple is that tuple. -/
theorem isomorphic_tautological_pointsEquiv_symm (t : GeneratingTuple X n) :
    Isomorphic (tautological ((pointsEquiv X n).symm ⟦t⟧)) t :=
  isomorphic_tautological_symm t

/-- Two morphisms to projective space with isomorphic tautological tuples are equal. -/
theorem eq_of_isomorphic_tautological {g g' : X ⟶ projectiveSpaceAtUniverse.{u} n}
    (h : Isomorphic (tautological g) (tautological g')) : g = g' :=
  pointsOfHom_injective (Quotient.sound h)

/-- The tautological tuple of a composite is the pullback of the tautological tuple. -/
theorem isomorphic_tautological_comp (f : Y ⟶ X) (g : X ⟶ projectiveSpaceAtUniverse.{u} n) :
    Isomorphic (tautological (f ≫ g)) (pullbackTuple f (tautological g)) :=
  Quotient.exact (pointsOfHom_comp f g)

end Tuples

/-- `𝒪(1)` on `ℙᵐ_ℤ` is invertible, in the spelling the zero scheme is formed in. -/
instance isInvertible_twistingSheafAtUniverse :
    DCAG.SheafOfModules.IsInvertible (projectiveSpaceAtUniverse.{u} m).sheaf.obj
      (projectiveSpaceAtUniverse.{u} m).ringCatSheaf.property (twistingSheafAtUniverse.{u} m) :=
  DCAG.TwistInvertibleOverBase.isInvertibleModule_twistingSheafAtUniverse m

end DCAG.Chow.FreeTower
