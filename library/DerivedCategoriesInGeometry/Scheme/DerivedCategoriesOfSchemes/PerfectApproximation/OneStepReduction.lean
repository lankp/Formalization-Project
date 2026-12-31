/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectApproximation/OneStepReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Defs
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.MoreOnAlgebra.DerivedCategory.PerfectApproximation
public import Preliminaries.SheavesOfModules.StalkExactness

/-!
# Approximation by perfect complexes from one step

Let `X` be a scheme, `T ⊆ X` a subset and `Q` a class of objects of `D(𝒪_X)`. Approximation holds
for all objects of `Q` with cohomology bounded above if `Q` is stable under the cones of morphisms
from perfect objects supported on `T`, and if every object of `Q` receives such a morphism that is
surjective on the cohomology of highest degree.

## Main definitions

* `AlgebraicGeometry.PerfectApproximation.IsAdmissible`: the perfect objects with cohomology
  supported on `T`.

## Main results

* `AlgebraicGeometry.PerfectApproximation.hasPerfectApproximation_of_oneStep`: the statement above.

## References

* [Stacks, Tag 08EQ](https://stacks.math.columbia.edu/tag/08EQ)
* [Stacks, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open StrictlyPerfect TopologicalSpace

namespace DCAG.Cohomology.PerfectComplexes

universe u d

/-- The two definitions of a perfect object of the derived category of `𝒪_X`-modules
agree at coinciding space, ring and module universes. -/
theorem isPerfect_iff_ringedSpace {X : RingedSpace.{u, u}}
    [HasDerivedCategory.{d} (OXMod.{u, u, u} X)]
    (K : DerivedCategory (OXMod.{u, u, u} X)) :
    IsPerfect K ↔ RingedSpace.IsPerfect K :=
  Iff.rfl

end DCAG.Cohomology.PerfectComplexes

namespace AlgebraicGeometry.PerfectApproximation

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : Scheme.{u})

/-- The perfect objects of `D(𝒪_X)` with cohomology supported on `T`. -/
def IsAdmissible (T : Set X) (P : DerivedCategory.{u + 1} X.Modules) : Prop :=
  DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) P ∧ CohomologySupportedOn
    X.ringCatSheaf T P

/-- If the outer objects of a distinguished triangle are perfect with cohomology supported on `T`,
then so is the middle one. -/
theorem isAdmissible_obj₂_of_distinguished (T : Set X)
    (S : Triangle (DerivedCategory.{u + 1} X.Modules))
    (hS : S ∈ distTriang (DerivedCategory.{u + 1} X.Modules))
    (h₁ : IsAdmissible X T S.obj₁) (h₃ : IsAdmissible X T S.obj₃) :
    IsAdmissible X T S.obj₂ :=
  ⟨DCAG.Cohomology.PerfectComplexTriangles.isPerfect_obj₂_of_distinguished S hS h₁.1 h₃.1,
    cohomologySupportedOn_obj₂_of_distinguished X.ringCatSheaf T S hS h₁.2 h₃.2⟩

/-- Let `Q` be a class of objects of `D(𝒪_X)`. Suppose that the cone of a morphism from a perfect
object supported on `T` to an object of `Q` is in `Q`, and that for every `F` in `Q` with
`Hⁱ(F) = 0` for all `i > t`, where `t ≥ m`, there are a perfect object `P` supported on `T` with
`Hⁱ(P) = 0` for all `i > t` and a morphism `P ⟶ F` that is an epimorphism on `Hᵗ`. Then
approximation holds for `(T, E, m)` for every `E` in `Q` with cohomology bounded above. -/
theorem hasPerfectApproximation_of_oneStep (T : Set X) (m : ℤ)
    (Q : DerivedCategory.{u + 1} X.Modules → Prop)
    (hcone : ∀ S : Triangle (DerivedCategory.{u + 1} X.Modules),
      S ∈ distTriang (DerivedCategory.{u + 1} X.Modules) →
      IsAdmissible X T S.obj₁ → Q S.obj₂ → Q S.obj₃)
    (hstep : ∀ F : DerivedCategory.{u + 1} X.Modules, Q F → ∀ t : ℤ, m ≤ t →
      (∀ i : ℤ, t < i → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj F)) →
      ∃ P : DerivedCategory.{u + 1} X.Modules, IsAdmissible X T P ∧
        (∀ i : ℤ, t < i → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj P)) ∧
        ∃ α : P ⟶ F, Epi ((DerivedCategory.homologyFunctor X.Modules t).map α))
    (E : DerivedCategory.{u + 1} X.Modules) (hQE : Q E) (t : ℤ)
    (hvan : ∀ i : ℤ, t < i → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj E)) :
    HasPerfectApproximation X T E m :=
  (DerivedCategory.exists_approximatesFrom_of_step Q (IsAdmissible X T) m
    (fun _ _ _ u v w ↦ isAdmissible_obj₂_of_distinguished X T (Triangle.mk u v w))
    hcone hstep E hQE t hvan).imp fun _ ⟨h, hα⟩ ↦ ⟨h.1, h.2, hα⟩

end AlgebraicGeometry.PerfectApproximation
