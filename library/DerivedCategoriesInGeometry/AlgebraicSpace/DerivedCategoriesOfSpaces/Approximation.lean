/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/Approximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects

/-!
# Approximation by perfect complexes on an algebraic space

Approximation holds for a subset `T` of `|F|`, an object `E` of `D_QCoh(𝒪_F)` and an integer `m`
if `E` agrees with a perfect object supported on `T` in degrees above `m`, and is a quotient of it
in degree `m`.

## Main definitions

* `AlgebraicGeometry.Space.ApproximationHolds`: approximation for one triple `(T, E, m)`.
* `AlgebraicGeometry.Space.ApproximationByPerfectComplexes`: approximation on the space.

## References

* [Stacks Project, Tag 08HI](https://stacks.math.columbia.edu/tag/08HI)
* [Stacks Project, Tag 08HJ](https://stacks.math.columbia.edu/tag/08HJ)
-/

@[expose] public section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    [HasSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{m}]
    [(smallEtaleRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{m}]
    [∀ U : (smallEtaleRingedSite B S hS F hF).C,
      HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over U) AddCommGrpCat.{m}]
    [∀ U : (smallEtaleRingedSite B S hS F hF).C,
      ((smallEtaleRingedSite B S hS F hF).J.over U).WEqualsLocallyBijective AddCommGrpCat.{m}]
    [∀ U : (smallEtaleRingedSite B S hS F hF).C,
      ((smallEtaleRingedSite B S hS F hF).J.over U).HasSheafCompose
        (forget₂ RingCat.{u} AddCommGrpCat.{u})]

/-- Approximation holds for the triple `(T, E, m)` if there is a morphism to `E` from a perfect
object of `D(𝒪_F)` supported on `T` that is an isomorphism on `Hⁱ` for `i > m` and surjective on
`Hᵐ`. -/
@[stacks 08HI]
noncomputable abbrev ApproximationHolds (T : Set (points B S hS F))
    (E : QuasicoherentDerivedCategory.{u, m} B S hS F hF) (m : ℤ) : Prop :=
  ∃ P : DerivedCategory (Modules.{u, m} B S hS F hF),
    (smallEtaleRingedSite B S hS F hF).IsPerfect P ∧
      CohomologySupportedOn B S hS F hF T P ∧
      ∃ α : P ⟶ E.obj,
        (∀ i : ℤ, m < i →
          IsIso ((DerivedCategory.homologyFunctor (Modules.{u, m} B S hS F hF) i).map α)) ∧
        Epi ((DerivedCategory.homologyFunctor (Modules.{u, m} B S hS F hF) m).map α)

/-- Approximation by perfect complexes holds on `F` if for each closed `T ⊆ |F|` whose open
complement has quasi-compact inclusion there is an integer `r` such that approximation holds for
each triple `(T, E, m)` with `E` `(m - r)`-pseudo-coherent and `Hⁱ(E)` supported on `T` for `i ≥ m -
r`. -/
@[stacks 08HJ]
noncomputable abbrev ApproximationByPerfectComplexes : Prop :=
  letI : TopologicalSpace (points B S hS F) := pointTopology B S hS F
  ∀ (T : Set (points B S hS F)) (hT : IsClosed T),
    IsQuasiCompact B S hS
      ((openSubspacesOrderIso B S hS F hF).symm ⟨Tᶜ, hT.isOpen_compl⟩).1.ι →
    ∃ r : ℤ, ∀ (E : QuasicoherentDerivedCategory.{u, m} B S hS F hF) (m : ℤ),
      (smallEtaleRingedSite B S hS F hF).IsPseudoCoherentFrom E.obj (m - r) →
      (∀ i : ℤ, m - r ≤ i →
        supportOfSheaf B S hS F
          ((SheafOfModules.toSheaf
              ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).obj
            ((DerivedCategory.homologyFunctor
              (Modules.{u, m} B S hS F hF) i).obj E.obj)) ⊆ T) →
      ApproximationHolds B S hS F hF T E m

end AlgebraicGeometry.Space
