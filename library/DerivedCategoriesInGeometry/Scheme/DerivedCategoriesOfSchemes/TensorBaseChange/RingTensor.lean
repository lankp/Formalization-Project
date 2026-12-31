/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/TensorBaseChange/RingTensor.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Localizations on cohomology in the derived category and in the homology of complexes

For a morphism of cochain complexes of modules, the map on cohomology computed in the derived
category is a localization if and only if the map on the homology of the complexes is.

## References

* [Stacks Project, Tag 0BYJ](https://stacks.math.columbia.edu/tag/0BYJ)
* [Stacks Project, Tag 0DJ7](https://stacks.math.columbia.edu/tag/0DJ7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct

universe u

namespace RingTheory.TorIndependence

attribute [local instance] HasDerivedCategory.standard

private theorem ModuleCat.isLocalizedModule_iff_of_comm {R : Type u} [CommRing R] (S : Submonoid R)
    {X Y X' Y' : ModuleCat.{u} R} (a : X ⟶ Y) (b : X' ⟶ Y') (e₁ : X ≅ X') (e₂ : Y ≅ Y')
    (h : a ≫ e₂.hom = e₁.hom ≫ b) :
    IsLocalizedModule S a.hom ↔ IsLocalizedModule S b.hom := by
  rw [← IsLocalizedModule.comp_iff_of_bijective_left (S := S) (f := a.hom) e₂.hom.hom
      e₂.toLinearEquiv.bijective,
    ← IsLocalizedModule.comp_iff_of_bijective_right (S := S) (f := b.hom) e₁.hom.hom
      e₁.toLinearEquiv.bijective, ← ModuleCat.hom_comp, h, ModuleCat.hom_comp]

/-- For a morphism `f` of cochain complexes of `R`-modules, the map induced by `f` on the `n`-th
cohomology in the derived category is a localization at `S` if and only if the map
`HomologicalComplex.homologyMap f n` is. -/
theorem isLocalizedModule_homologyFunctor_map_Q_iff {R : Type u} [CommRing R]
    (S : Submonoid R) {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (f : X ⟶ Y) (n : ℤ) :
    IsLocalizedModule S
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map (DerivedCategory.Q.map f)).hom ↔
      IsLocalizedModule S (HomologicalComplex.homologyMap f n).hom :=
  ModuleCat.isLocalizedModule_iff_of_comm S _ _
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).app X)
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).app Y)
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).hom.naturality f)

section TensorModel

variable {R A R' A' R₀ : Type u}
  [CommRing R] [CommRing A] [CommRing R'] [CommRing A'] [CommRing R₀]
  [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
  [IsScalarTower R A A'] [IsScalarTower R R' A']
  [Algebra R R₀] [Algebra R₀ R'] [IsScalarTower R R₀ R']

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local notation "B₀" => A ⊗[R] R₀

end TensorModel

end RingTheory.TorIndependence

namespace RingTheory.TorIndependence

attribute [local instance] HasDerivedCategory.standard Algebra.TensorProduct.rightAlgebra

section TensorCriterion

variable {R A R' A' R₀ : Type u}
  [CommRing R] [CommRing A] [CommRing R'] [CommRing A'] [CommRing R₀]
  [Algebra R A] [Algebra R R'] [Algebra R A'] [Algebra A A'] [Algebra R' A']
  [IsScalarTower R A A'] [IsScalarTower R R' A']
  [Algebra R R₀] [Algebra R₀ R'] [IsScalarTower R R₀ R']

local notation "B₀" => A ⊗[R] R₀

end TensorCriterion

end RingTheory.TorIndependence
