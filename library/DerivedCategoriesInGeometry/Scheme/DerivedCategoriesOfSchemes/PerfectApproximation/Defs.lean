/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectApproximation/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.Tags.StacksAttribute

/-!
# Approximation by perfect complexes

Let `X` be a scheme, `T ⊆ X` a subset, `E` an object of the derived category of `𝒪_X`-modules and
`m` an integer. Approximation holds for `(T, E, m)` if there is a perfect object `P` with cohomology
supported on `T` and a morphism `P ⟶ E` that is an isomorphism on `Hⁱ` for `i > m` and an
epimorphism on `Hᵐ`.

## Main definitions

* `AlgebraicGeometry.HasPerfectApproximation`: approximation holds for `(T, E, m)`.
* `AlgebraicGeometry.HasApproximationByPerfectComplexes`: approximation by perfect complexes holds
  on `X`: for every closed `T` with retrocompact complement there is an integer `r` such that
  approximation holds for `(T, E, m)` if `E` has quasi-coherent cohomology, is
  `(m - r)`-pseudo-coherent and has cohomology supported on `T` in the degrees `≥ m - r`.

## References

* [Stacks, Tag 08EM](https://stacks.math.columbia.edu/tag/08EM)
* [Stacks, Tag 08EN](https://stacks.math.columbia.edu/tag/08EN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

/-- Approximation holds for `(T, E, m)`: there are a perfect object `P` of `D(𝒪_X)` with cohomology
supported on `T` and a morphism `P ⟶ E` that is an isomorphism on `Hⁱ` for `i > m` and an
epimorphism on `Hᵐ`. -/
@[stacks 08EM]
abbrev HasPerfectApproximation (X : Scheme.{u}) (T : Set X)
    (E : DerivedCategory.{u + 1} X.Modules) (m : ℤ) : Prop :=
  ∃ P : DerivedCategory.{u + 1} X.Modules,
    RingedSpace.IsPerfect (X := X.toRingedSpace) P ∧
      CohomologySupportedOn X.ringCatSheaf T P ∧
      ∃ α : P ⟶ E,
        (∀ i : ℤ, m < i → IsIso ((DerivedCategory.homologyFunctor X.Modules i).map α)) ∧
        Epi ((DerivedCategory.homologyFunctor X.Modules m).map α)

/-- Approximation by perfect complexes holds on `X`: for every closed subset `T` with retrocompact
complement there is an integer `r` such that approximation holds for `(T, E, m)` for all `m` and all
`E` in `D(𝒪_X)` with quasi-coherent cohomology that are `(m - r)`-pseudo-coherent and whose
cohomology in the degrees `≥ m - r` is supported on `T`. -/
@[stacks 08EN]
abbrev HasApproximationByPerfectComplexes (X : Scheme.{u}) : Prop :=
  ∀ T : Set X, IsClosed T → IsRetrocompact Tᶜ → ∃ r : ℤ,
    ∀ (E : DerivedCategory.{u + 1} X.Modules) (m : ℤ),
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj E).IsQuasicoherent) →
      RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace) E (m - r) →
      (∀ (i : ℤ) (x : X), m - r ≤ i → x ∉ T →
        IsZero (TopCat.Presheaf.stalk (X := X)
          (((DerivedCategory.homologyFunctor X.Modules i).obj E).val.presheaf) x)) →
      HasPerfectApproximation X T E m

end AlgebraicGeometry
