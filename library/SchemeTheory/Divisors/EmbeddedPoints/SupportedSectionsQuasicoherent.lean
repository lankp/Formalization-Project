/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EmbeddedPoints/SupportedSectionsQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Sites.Abelian
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.MoreOnFlatness.MoreMorphisms.AlmostBlowUp.SupportedSections
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Schemes.QcohLimits.Basic

/-!
# Retrocompact subsets of locally Noetherian schemes

## Main results

* `DCAG.AlgebraicGeometry.EmbeddedPoints.isRetrocompact_of_isLocallyNoetherian`: each subset of a
  locally Noetherian scheme is retrocompact.

## References

* [Stacks Project, Tag 07ZP](https://stacks.math.columbia.edu/tag/07ZP)
* [Stacks Project, Tag 084L](https://stacks.math.columbia.edu/tag/084L)
* [Stacks Project, Tag 01LC](https://stacks.math.columbia.edu/tag/01LC)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Scheme.Modules

universe u

namespace DCAG.AlgebraicGeometry.EmbeddedPoints

variable {X : Scheme.{u}}

/-- On a locally Noetherian scheme every subset is retrocompact: a compact open subscheme is
Noetherian, and in a Noetherian space every subset is compact. -/
@[ega "IV 1.8.1" "special case"]
lemma isRetrocompact_of_isLocallyNoetherian [IsLocallyNoetherian X] (S : Set X) :
    IsRetrocompact S := by
  intro U hUc hUo
  let V : X.Opens := ⟨U, hUo⟩
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp hUc
  have : IsNoetherian V.toScheme := ⟨⟩
  have hc : IsCompact {x : V | x.1 ∈ S} :=
    @NoetherianSpace.isCompact V _ (inferInstanceAs (NoetherianSpace V.toScheme)) _
  have heq : Subtype.val '' {x : V | x.1 ∈ S} = S ∩ U := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.2⟩
    · rintro ⟨hxS, hxU⟩
      exact ⟨⟨x, hxU⟩, hxS, rfl⟩
  exact heq ▸ hc.image continuous_subtype_val

end DCAG.AlgebraicGeometry.EmbeddedPoints

end
