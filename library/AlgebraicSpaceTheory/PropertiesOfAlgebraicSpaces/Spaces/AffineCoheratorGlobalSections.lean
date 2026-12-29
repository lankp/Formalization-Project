/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineCoheratorGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules

/-!
# The coherator of an affine algebraic space is the associated module of the global sections

Let `X` be an affine algebraic space over a scheme `S` contained in a big fppf site `B` and set
`A = Γ(X, 𝒪_X)`.  Stacks 08H0 (1) says that the coherator

`Q_X : Mod(𝒪_X) ⥤ QCoh(𝒪_X)`

of Stacks 077V (2) is the functor sending an `𝒪_X`-module `𝓕` to the quasi-coherent
`𝒪_X`-module associated to the `A`-module `Γ(X, 𝓕)`.  This file proves its formal step,
in both shapes, with the associated-module equivalence `(-)^~` carried as a binder:
`Γ(X, -) ⋙ (-)^~` is a right adjoint of the inclusion `QCoh(𝒪_X) ⥤ Mod(𝒪_X)`, and consequently
any coherator is naturally isomorphic to it.  The unconditional, registered form of the lemma is
in `StacksFrontier.AlgebraicGeometry.Spaces.AffineSpaceCoheratorAssociatedModule`.

## Main definitions

* `AlgebraicGeometry.Space.globalSectionRingSmallEtale` is `A = Γ(X, 𝒪_X)`, the ring of
  compatible sections of the structure sheaf of the small étale ringed site of `X`.
* `AlgebraicGeometry.Space.moduleGlobalSectionsSmallEtale` is `Γ(X, -)`, global sections of
  `𝒪_X`-modules read as `A`-modules; it is `DCAG.Cohomology.SiteModules.globalSectionsFunctor`
  of Stacks 071H at the small étale ringed site of `X`.

## Main results

These are **not** the registrations of Stacks 08H0 (1): the carried `assoc` is the substance of
the lemma, and at module universe `m := u` it cannot exist at all for a representable affine
algebraic space with nontrivial global functions
(`AlgebraicGeometry.Space.not_nonempty_equivalence_moduleCat_quasicoherentSheaves_yoneda`), so
there the statements are vacuous.  The unconditional Stacks 08H0 (1) is
`AlgebraicGeometry.Space.inclusionAdjunctionGlobalSectionsAssociated_of_isAffineSpace` and
`AlgebraicGeometry.Space.coheratorIsoGlobalSectionsAssociated_of_isAffineSpace` in
`StacksFrontier.AlgebraicGeometry.Spaces.AffineSpaceCoheratorAssociatedModule`.

## What is carried, and why it is an input and not the conclusion

Two data are carried as binders, exactly as the scheme analogue Stacks 08D9 consumes them from
the library (`DCAG.DerivedQCoh.coheratorSpecIso` of
`StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineCoherator`, which takes
`AlgebraicGeometry.coheratorAdjunction` and `AlgebraicGeometry.tildeEquiv` as given).  Both are
quantified over their own data, neither mentions this statement's `𝓕` or its conclusion, and
each constrains the *input*.

**The associated-module equivalence.**  `assoc : Mod(A) ≌ QCoh(𝒪_X)` together with
`adjAssoc : assoc.functor ⋙ ι ⊣ Γ(X, -)`: the functor `M ↦ M^~` taking an `A`-module to the
associated quasi-coherent `𝒪_X`-module, that it is an equivalence onto `QCoh(𝒪_X)`, and that as
a functor to all `𝒪_X`-modules it is left adjoint to global sections.  This is the affine case
of Stacks 03DX (2) / Stacks 03M3 together with Stacks 01BH (4); for an affine *scheme* it is
`AlgebraicGeometry.tildeEquiv` and `AlgebraicGeometry.tilde.adjunction` (Stacks 01I7), which is
how the scheme analogue gets it.  The development does not have it on the small étale site of
an algebraic space: the associated-module functor of Stacks 03DU (4) is built there only for
the small étale site of a *scheme*
(`AlgebraicGeometry.SmallEtale.associatedModule`), and
`DCAG.Cohomology.SiteModules.globalSectionsFunctor` has no left adjoint anywhere in the tree.

**A coherator.**  `Q` together with `adjQ : ι ⊣ Q`, used only by
`AlgebraicGeometry.Space.coheratorIsoAssociatedGlobalSections`.  Stacks 077V (2) is available
here as `AlgebraicGeometry.Space.isLeftAdjoint_ι_quasicoherentSheaves`, which is a
`CategoryTheory.Functor.IsLeftAdjoint`, i.e. the *existence* of a right adjoint; a functor
chosen out of it by `CategoryTheory.Functor.rightAdjoint` is a `Classical.choose` and its
identity is about a chosen witness rather than about the coherator.  So the pair is taken as
data, and the statement is then about every coherator rather than about one chosen one, which
is stronger.

The coherator pair is satisfiable:
`AlgebraicGeometry.Space.exists_coheratorAdjunction_smallEtale` below produces it at the module
universe `u` from Stacks 077V (2), with no hypothesis.  The
associated-module equivalence is **not** satisfiable at `m := u` when `X` is representable with
nontrivial ring of global functions:
`AlgebraicGeometry.Space.not_nonempty_equivalence_moduleCat_quasicoherentSheaves_yoneda` refutes
it there, since `A` lies in `Type (u + 1)` and `ModuleCat.{u + 1} A` is equivalent to no category
with Hom-sets in `Type u`.  So both statements below are vacuous at `m := u`; at `m ≥ u + 1` the
binder may be satisfiable, but it still assumes the input that does the work.

## Implementation notes

The module universe `m` of the `𝒪_X`-modules is free.  No abelian structure is used: both
statements are about adjunctions, and `QCoh(𝒪_X)` is the full subcategory
`AlgebraicGeometry.Space.QuasicoherentSheaves` of Stacks 03G9, which is a category with no
hypothesis.  Global sections of modules at universe `m` on a site whose objects lie in
`Type (u + 1)` are a module at `max (u + 1) m`, so `A`-modules are taken there.

Affineness of `X` is `AlgebraicGeometry.Space.IsAffineSpace`, and it is a binder of both
statements even though the proofs do not use it: the carried associated-module equivalence is
what the source derives *from* affineness, and a statement of Stacks 08H0 must not be about a
non-affine `X`.

## References

* [Stacks Project, Tag 08H0](https://stacks.math.columbia.edu/tag/08H0)
* [Stacks Project, Tag 077V](https://stacks.math.columbia.edu/tag/077V)
* [Stacks Project, Tag 08D9](https://stacks.math.columbia.edu/tag/08D9)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteModules

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- `A = Γ(X, 𝒪_X)`, the ring of compatible sections of the structure sheaf of the small étale
ringed site of the algebraic space `X`. -/
abbrev globalSectionRingSmallEtale :=
  GlobalSectionRing ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))

/-- `Γ(X, -) : Mod(𝒪_X) ⥤ Mod(A)`, global sections of an `𝒪_X`-module read as a module over
`A = Γ(X, 𝒪_X)`.  This is `DCAG.Cohomology.SiteModules.globalSectionsFunctor` of Stacks 071H
at the small étale ringed site of `X`. -/
abbrev moduleGlobalSectionsSmallEtale :
    Modules.{u, m} B S hS F hF ⥤
      ModuleCat.{max (u + 1) m} (globalSectionRingSmallEtale B S hS F hF) :=
  globalSectionsFunctor
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))

end AlgebraicGeometry.Space

end
