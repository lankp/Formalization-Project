/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Functors/Module/ExactSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.RestrictScalarsCoextension
public import Preliminaries.SheavesOnSpaces.Functors.Module.ExactSupportSections
public import Preliminaries.SheavesOfModules.Sheaves.Functors.Module.HomSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.Spaces
import Preliminaries.Tags.StacksAttribute

/-!
# Sheaf Hom with exact support along a closed quotient of ringed spaces

Let `i : Z ⟶ X` be a closed quotient morphism of ringed spaces, with kernel ideal
`ℐ = ker(𝒪_X ⟶ i_* 𝒪_Z)`.  The functor taking an `𝒪_X`-module `F` to the `𝒪_Z`-module whose
sections over `V ⊆ Z` are the sections of `F` over an open `U ⊆ X` with `U ∩ Z = V` which are
annihilated by `ℐ` is right adjoint to pushforward.

## Main definitions

* `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.sheafHomExactSupport` is the
  sheaf Hom functor with exact support.

## Main results

* `ClosedQuotientMorphismOfRingedSpaces.modulePushforwardSheafHomExactSupportAdjunction` gives
  the adjunction with pushforward.

## Implementation notes

The functor is the internal Hom `SheafHom_{𝒪_X}(i_* 𝒪_Z, -)`, which is a module over
`i_* 𝒪_Z`, followed by the descent equivalence of
`ClosedQuotientMorphismOfRingedSpaces.moduleDescend`.  The adjunction is then the composite of
`RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction` — the adjunction of Tag 0A6F, which
lives in `Preliminaries.SheavesOfModules.Sheaves.Functors.Module.HomSheaf` — with
`ClosedQuotientMorphismOfRingedSpaces.moduleDescendAdjunction`, using that pushforward of
modules along `i` is pushforward over `i_* 𝒪_Z` followed by restriction of scalars.

Annihilation by the kernel ideal is sheaf-local: it is required after restriction to every
smaller open, not merely for the global sections of the ideal on `U`.

`sectionsLocallyAnnihilatedByKernelIdeal` is reserved for the section-level description of
`sheafHomExactSupport` — that its sections over `V` are the sections of `F` over `i_! V` killed
by `ℐ` — and has **no consumer yet**: the declarations identifying the two are not available, so
nothing here ties `sheafHomExactSupport` to the exact-support condition.  A consequence is that
`ClosedQuotientMorphismOfRingedSpaces.isLocallySurjective`, one of the two defining fields of a
closed quotient morphism, is used by nothing in the library; the adjunction below needs only
the closed-embedding field.

## References

* [Stacks Project, Tag 0A75](https://stacks.math.columbia.edu/tag/0A75)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace RingedSpaceModuleAdjunction

namespace ClosedQuotientMorphismOfRingedSpaces

variable (S : ClosedQuotientMorphismOfRingedSpaces.{u})

/-- **Stacks Project, Tag 0A75 (the functor).** The sheaf Hom from `𝒪_Z` with exact support,
regarded as a functor from `𝒪_X`-modules to `𝒪_Z`-modules.  It is the internal Hom
`SheafHom_{𝒪_X}(i_* 𝒪_Z, -)`, which is annihilated by the kernel ideal and therefore descends
to `Z`. -/
@[stacks 0A75 "the functor"]
noncomputable def sheafHomExactSupport :
    SheafOfModules.{u} (structureSheafRing S.X) ⥤ SheafOfModules.{u} (structureSheafRing S.Z) :=
  homSheaf (structureSheafHom S.i) ⋙ S.moduleDescend

/-- **Stacks Project, Tag 0A75 (adjunction).** Pushforward from a closed quotient ringed
subspace is left adjoint to sheaf Hom with exact support. -/
@[stacks 0A75 "the adjunction"]
noncomputable def modulePushforwardSheafHomExactSupportAdjunction :
    modulePushforward S.i ⊣ S.sheafHomExactSupport :=
  S.moduleDescendAdjunction.comp (restrictScalarsHomAdjunction (structureSheafHom S.i))

end ClosedQuotientMorphismOfRingedSpaces

end RingedSpaceModuleAdjunction

end
