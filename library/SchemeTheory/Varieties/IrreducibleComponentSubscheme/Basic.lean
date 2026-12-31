/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IrreducibleComponentSubscheme/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.LimitsOfSchemes.SeparatedStage
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.Varieties.AmpleFromAffineNonvanishing.Basic

/-!
# Ample sheaves on the irreducible components of a scheme of dimension at most one

Let `X` be a Noetherian separated scheme of dimension at most one. Every irreducible component of
`X`, with its reduced induced structure, is a Noetherian integral separated scheme of dimension at
most one, and so has an ample invertible sheaf. A component may have dimension zero. It is then a
point, hence affine, and its structure sheaf is ample.

## Main results

* `DCAG.ComponentIntersection.topologicalKrullDim_le_of_isClosedImmersion`: the bound on the Krull
  dimension passes to the source of a closed immersion.
* `DCAG.ComponentIntersection.isIntegral_subscheme_vanishingIdeal_of_isIrreducible`: the reduced
  induced subscheme on an irreducible closed subset is integral.
* `DCAG.ComponentIntersection.subsingleton_of_topologicalKrullDim_le_zero`: an irreducible scheme
  of dimension at most zero has one point.
* `DCAG.ComponentIntersection.exists_isAmple_of_topologicalKrullDim_le_one`: a Noetherian integral
  separated scheme of dimension at most one has an ample invertible sheaf.
* `DCAG.ComponentIntersection.exists_isAmple_subscheme_vanishingIdeal_irreducibleComponent`: so
  has every irreducible component of a Noetherian separated scheme of dimension at most one.

## References

* [Stacks Project, Tag 09NX](https://stacks.math.columbia.edu/tag/09NX)
* [Stacks Project, Tag 09ND](https://stacks.math.columbia.edu/tag/09ND)
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace DCAG.ComponentIntersection

section ClosedImmersion

variable {X Y : Scheme.{u}}

/-- The source of a closed immersion has no larger Krull dimension than its target. -/
theorem topologicalKrullDim_le_of_isClosedImmersion (f : Y ⟶ X) [IsClosedImmersion f] :
    topologicalKrullDim (Y : Type u) ≤ topologicalKrullDim (X : Type u) :=
  f.isClosedEmbedding.isInducing.topologicalKrullDim_le

end ClosedImmersion

/-- The reduced induced closed subscheme on an irreducible closed subset of a scheme is integral. -/
theorem isIntegral_subscheme_vanishingIdeal_of_isIrreducible {X : Scheme.{u}}
    (Z : Closeds X) (hZ : IsIrreducible (Z : Set X)) :
    IsIntegral (vanishingIdeal Z).subscheme :=
  have : IrreducibleSpace (vanishingIdeal Z).subscheme :=
    irreducibleSpace_subscheme X _ (by rwa [range_subschemeι_vanishingIdeal])
  isIntegral_of_irreducibleSpace_of_isReduced _

section ZeroDimensional

/-- An element of `WithBot ℕ∞` that is less than one is at most zero. -/
theorem le_zero_of_lt_one {x : WithBot ℕ∞} (h : x < 1) : x ≤ 0 :=
  ENat.WithBot.lt_add_one_iff.mp (by simpa using h)

/-- An irreducible scheme of Krull dimension at most zero has exactly one point. See also [EGA, IV
10.7.1]. -/
theorem subsingleton_of_topologicalKrullDim_le_zero (X : Scheme.{u}) [IrreducibleSpace X]
    (hdim : topologicalKrullDim (X : Type u) ≤ 0) : Subsingleton X := by
  have hcl : IsClosed ({genericPoint X} : Set X) :=
    DCAG.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero hdim _
  have huniv : ({genericPoint X} : Set X) = Set.univ := by
    rw [← hcl.closure_eq]
    exact (genericPoint_spec X).def
  have h : ∀ x : X, x = genericPoint X := fun x ↦
    Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ x)
  exact ⟨fun x y ↦ (h x).trans (h y).symm⟩

end ZeroDimensional

/-- A Noetherian integral separated scheme of topological Krull dimension at most one has an ample
invertible sheaf. For dimension one this is [Stacks, Tag 09ND]. -/
theorem exists_isAmple_of_topologicalKrullDim_le_one (X : Scheme.{u}) [IsNoetherian X]
    [IsIntegral X] [X.IsSeparated] (hdim : topologicalKrullDim (X : Type u) ≤ 1) :
    ∃ (L : X.Modules)
      (hL : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
        (structureSheafRing X.toRingedSpace).property
          L),
      @AlgebraicGeometry.Scheme.Modules.IsAmple X L hL := by
  rcases lt_or_eq_of_le hdim with hlt | heq
  · have : Subsingleton X :=
      subsingleton_of_topologicalKrullDim_le_zero X (le_zero_of_lt_one hlt)
    exact AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_isAffine X
  · exact AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_topologicalKrullDim_one X heq

/-- Every irreducible component of a Noetherian separated scheme of dimension at most one, with its
reduced induced structure, has an ample invertible sheaf. This is the first step of the proof of
[Stacks, Tag 09NX]. -/
theorem exists_isAmple_subscheme_vanishingIdeal_irreducibleComponent (X : Scheme.{u})
    [IsNoetherian X] [X.IsSeparated] {Z : Set X}
    (hZ : Z ∈ irreducibleComponents (X : Type u))
    (hdim : topologicalKrullDim (X : Type u) ≤ 1) :
    ∃ (L : (vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme.Modules)
      (hL : DCAG.SheafOfModules.IsInvertible
        (vanishingIdeal
          ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme.toRingedSpace.presheaf
        (structureSheafRing
          (vanishingIdeal
            ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme.toRingedSpace).property
        L),
      @AlgebraicGeometry.Scheme.Modules.IsAmple
        (vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme L hL :=
  have : IsNoetherian
      (vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme :=
    isNoetherian_of_isClosedImmersion (vanishingIdeal _).subschemeι
  have : IsIntegral
      (vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme :=
    isIntegral_subscheme_vanishingIdeal_of_isIrreducible _ hZ.1
  have : (vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme.IsSeparated :=
    Scheme.IsSeparated.of_isSeparated
      (vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subschemeι
  exists_isAmple_of_topologicalKrullDim_le_one _
    ((topologicalKrullDim_le_of_isClosedImmersion
      (vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subschemeι).trans hdim)

end DCAG.ComponentIntersection

end
