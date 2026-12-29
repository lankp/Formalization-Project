/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProjectiveBundleFormula/FreeTower/Hyperplane.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceModuli.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic

/-!
# The coordinate hyperplane of projective space over the integers

Let `ℙᵐ_ℤ = Proj ℤ[T₀, …, Tₘ]` with its twisting sheaf `𝒪(1)`. By [Stacks, Tag 01NE] a morphism
into `ℙ^{m+1}_ℤ` is an invertible module with `m + 2` generating global sections. The family
`(0, T₀, …, Tₘ)` of sections of `𝒪_{ℙᵐ}(1)` generates, so it classifies a morphism

  `hyperplane m : ℙᵐ_ℤ ⟶ ℙ^{m+1}_ℤ`

pulling `T₀` back to `0` and `T_{k+1}` back to `T_k`. This file shows that `hyperplane m` is the
zero scheme `V(T₀)` of the first coordinate: it factors through the closed immersion of the zero
scheme by an isomorphism, under which the restriction of `𝒪(1)` is `𝒪(1)`.

Both directions are universal properties. A morphism `f` into `ℙ^{m+1}_ℤ` with `f^*T₀ = 0`
factors through `V(T₀)` by [Stacks, Tag 02OR], and factors through `hyperplane m` by Tag 01NE,
since its tuple of sections is `(0, …)`.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 02OR](https://stacks.math.columbia.edu/tag/02OR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.ProjectiveSpaceModuli DCAG.ProjectiveFromSections
open DCAG.AmpleProjectiveImmersion DCAG.TwistPullbackPinned DCAG.SectionsToProjectiveSpace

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

/-! ### Generating tuples -/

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

/-! ### The hyperplane is the zero scheme of `T₀` -/

/-- `𝒪(1)` on `ℙᵐ_ℤ` is invertible, in the spelling the zero scheme is formed in. -/
instance isInvertible_twistingSheafAtUniverse :
    AlgebraicGeometry.SheafOfModules.IsInvertible (projectiveSpaceAtUniverse.{u} m).sheaf.obj
      (projectiveSpaceAtUniverse.{u} m).ringCatSheaf.property (twistingSheafAtUniverse.{u} m) :=
  DCAG.TwistInvertibleOverBase.isInvertibleModule_twistingSheafAtUniverse m

end DCAG.Chow.FreeTower

end
