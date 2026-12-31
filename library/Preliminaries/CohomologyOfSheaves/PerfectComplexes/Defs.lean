/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective

/-!
# Perfect complexes on a ringed space

A complex of `O_X`-modules on a ringed space is perfect if it is locally quasi-isomorphic to a
strictly perfect complex. An object of the derived category is perfect if a perfect complex
represents it.

## Main definitions

* `DCAG.Cohomology.PerfectComplexes.IsPerfectComplex`: perfect complexes of modules.
* `DCAG.Cohomology.PerfectComplexes.IsPerfect`: perfect objects of the derived category.

## References

* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace StrictlyPerfect

namespace DCAG.Cohomology.PerfectComplexes

universe u v d

/-- A complex of modules on a ringed space is perfect if on the members of an open cover there are
quasi-isomorphisms from strictly perfect complexes to its restrictions. -/
@[stacks 08CM "perfect complexes"]
def IsPerfectComplex {X : RingedSpace.{u, v}}
    (E : CochainComplex (OXMod.{u, v} X) ℤ) : Prop :=
  ∃ (I : Type v) (U : I → Opens X), iSup U = ⊤ ∧
    ∀ i : I, ∃ P : CochainComplex (OXMod.{u, v} (X.restrict (U i).isOpenEmbedding)) ℤ,
      IsStrictlyPerfect P ∧
        ∃ f : P ⟶ ((RingedSpace.restrictModules X (U i)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj E, QuasiIso f

/-- The definition of a perfect complex. -/
theorem isPerfectComplex_iff {X : RingedSpace.{u, v}}
    (E : CochainComplex (OXMod.{u, v} X) ℤ) :
    IsPerfectComplex E ↔
      ∃ (I : Type v) (U : I → Opens X), iSup U = ⊤ ∧
        ∀ i : I,
          ∃ P : CochainComplex (OXMod.{u, v} (X.restrict (U i).isOpenEmbedding)) ℤ,
            IsStrictlyPerfect P ∧
              ∃ f : P ⟶ ((RingedSpace.restrictModules X (U i)).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj E, QuasiIso f :=
  Iff.rfl

/-- An object of the derived category is perfect if a perfect complex represents it. -/
@[stacks 08CM "perfect derived-category objects"]
def IsPerfect {X : RingedSpace.{u, v}}
    [HasDerivedCategory.{d} (OXMod.{u, v} X)]
    (K : DerivedCategory (OXMod.{u, v} X)) : Prop :=
  ∃ E : CochainComplex (OXMod.{u, v} X) ℤ,
    IsPerfectComplex E ∧ Nonempty (DerivedCategory.Q.obj E ≅ K)

/-- An object isomorphic to a perfect object is perfect. -/
instance isClosedUnderIsomorphisms_isPerfect {X : RingedSpace.{u, v}}
    [HasDerivedCategory.{d} (OXMod.{u, v} X)] :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun K : DerivedCategory (OXMod.{u, v} X) ↦ IsPerfect K) where
  of_iso {K L} e hK := by
    obtain ⟨E, hE, ⟨f⟩⟩ := hK
    exact ⟨E, hE, ⟨f.trans e⟩⟩

end DCAG.Cohomology.PerfectComplexes

end
