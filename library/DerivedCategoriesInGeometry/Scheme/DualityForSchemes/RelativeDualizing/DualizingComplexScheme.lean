/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DualizingComplexScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import SchemeTheory.Schemes.Modules.TildeExactness

/-!
# Dualizing complexes on a locally Noetherian scheme

An object `K` of `D(𝒪_X)` is a dualizing complex if it is on every affine open `U` the complex of
sheaves of a dualizing complex over the ring `Γ(X, U)`.

## Main definitions

* `DCAG.Duality.HasDualizingModelOn`: the condition on one affine open.
* `DCAG.Duality.IsDualizingComplex`: dualizing complexes, [Stacks, Tag 0A87].

## Main results

* `DCAG.Duality.isDualizingComplex_of_iso`: an object isomorphic to a dualizing complex is one.

## References

* [Stacks Project, Tag 0A86](https://stacks.math.columbia.edu/tag/0A86)
* [Stacks Project, Tag 0A87](https://stacks.math.columbia.edu/tag/0A87)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u w

namespace DCAG.Duality

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]

/-- There is a dualizing complex `ω` over `Γ(X, U)` whose complex of sheaves on the affine open `U
≅ Spec Γ(X, U)` is `K|_U`. -/
def HasDualizingModelOn (K : DerivedCategory X.Modules) (U : X.Opens) (hU : IsAffineOpen U) :
    Prop :=
  letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  letI := HasDerivedCategory.standard U.toScheme.Modules
  letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)),
    Dualizing.IsDualizingComplex ω ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
        (tilde.functor Γ(X, U) ⋙
          Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω)

/-- **Stacks Project, Tag 0A87.**  A *dualizing complex* on a locally Noetherian scheme `X` is an
object of `D(𝒪_X)` that is on every affine open `U` the complex of sheaves of a dualizing complex
over `Γ(X, U)`.  The members of one affine open cover suffice, by
`DCAG.Duality.isDualizingComplex_iff_exists_affineOpenCover`. -/
@[stacks 0A87]
abbrev IsDualizingComplex (K : DerivedCategory X.Modules) : Prop :=
  ∀ (U : X.Opens) (hU : IsAffineOpen U), HasDualizingModelOn K U hU

/-- The condition on an affine open is invariant under isomorphisms of `K`. -/
theorem hasDualizingModelOn_of_iso {K L : DerivedCategory X.Modules} (e : K ≅ L)
    {U : X.Opens} {hU : IsAffineOpen U} (h : HasDualizingModelOn K U hU) :
    HasDualizingModelOn L U hU := by
  let := HasDerivedCategory.standard U.toScheme.Modules
  obtain ⟨ω, hω, ⟨i⟩⟩ := h
  exact ⟨ω, hω, ⟨(Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.mapIso e.symm ≪≫ i⟩⟩

/-- An object isomorphic to a dualizing complex is a dualizing complex. -/
theorem isDualizingComplex_of_iso {K L : DerivedCategory X.Modules} (e : K ≅ L)
    (h : IsDualizingComplex K) : IsDualizingComplex L :=
  fun U hU ↦ hasDualizingModelOn_of_iso e (h U hU)

end DCAG.Duality
