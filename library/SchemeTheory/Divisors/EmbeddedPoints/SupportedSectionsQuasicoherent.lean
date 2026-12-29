/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EmbeddedPoints/SupportedSectionsQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.Constructible
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.PropertiesOfSchemes.SupportedSections
public import SchemeTheory.MoreOnFlatness.MoreMorphisms.AlmostBlowUp.SupportedSections
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward

/-!
# Quasi-coherence of the sections supported on a closed subset

Let `Z` be a closed subset of a scheme whose open complement `V` is retrocompact, and let `F` be
a quasi-coherent module. The submodule of sections of `F` supported on `Z` is quasi-coherent.

A local section of `F` is supported on `Z` exactly when it restricts to zero on `V`, so the
supported-sections submodule is the kernel of the unit `F ⟶ j_* j^* F` of the restriction
adjunction along the open immersion `j : V ⟶ X`. Retrocompactness of `V` says that `j` is
quasi-compact, hence the pushforward is quasi-coherent, and a kernel of a morphism of
quasi-coherent modules is quasi-coherent.

## Main results

* `DCAG.AlgebraicGeometry.EmbeddedPoints.isRetrocompact_of_isLocallyNoetherian`: on a locally
  Noetherian scheme every subset is retrocompact.

## Implementation notes

The identification of the supported sections with the kernel is checked section by section: the
comparison map is a morphism of sheaves of modules whose component over every open is bijective,
which is enough because a morphism of sheaves of modules is an isomorphism as soon as all its
components are.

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
