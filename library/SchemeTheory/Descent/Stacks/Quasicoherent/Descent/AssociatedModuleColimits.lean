/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/Descent/AssociatedModuleColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits

/-!
# Direct sums and colimits of associated modules

Stacks Lemma 06VE lists ten properties of the functor `𝓕 ↦ 𝓕^a` from the quasi-coherent
modules of a scheme `S` to the modules of its big `τ`-site.  Clauses (2) and (3) — that it
commutes with direct sums and with colimits — rest on two inputs, and this file supplies both
for `τ = fppf`.

The first input is that `𝓕 ↦ 𝓕^a` is a left adjoint: it is the pullback along the morphism of
ringed sites `((Sch/S)_fppf, 𝒪) → (S_Zar, 𝒪_S)`, whose right adjoint is restriction along the
inclusion of the small Zariski site, so it preserves every colimit.  That is Stacks 03DC,
already recorded as
`AlgebraicGeometry.BigFppfOver.preservesColimitsOfSize_associatedModule`.

The second input is that the colimits of the *source* category are the colimits of all
`𝒪_S`-modules.  Quasi-coherence on a scheme is closed under colimits — Schemes, Section 01LA,
in this library `DCAG.AlgebraicGeometry.QuasicoherentColimits.isClosedUnderColimitsOfShape`
— so the inclusion `QCoh(𝒪_S) ⥤ Mod(𝒪_S)` creates, and hence preserves, them.  Composing the
two functors gives the clause.

## Main results

* `AlgebraicGeometry.BigFppfOver.preservesColimitsOfShape_isQuasicoherent_ι` and
  `AlgebraicGeometry.BigFppfOver.hasColimitsOfShape_isQuasicoherent`: the quasi-coherent
  modules of `S` have colimits and the inclusion into all `𝒪_S`-modules preserves them, which
  is the half of the clause that concerns the source category.

## Implementation notes

The per-shape statements leave the index category `K` in arbitrary universes and carry, as
hypotheses, the two colimit existence facts the argument consumes: colimits of shape `K` in the
modules over a commutative ring, which is what the closure of quasi-coherence on an affine is
proved from, and colimits of shape `K` in all `𝒪_S`-modules.  Both are automatic for
`K : Type u` with `Category.{u} K`, which is the instantiation made below.

`AlgebraicGeometry.BigFppfOver.associatedModule` is stated on
`AlgebraicGeometry.Scheme.Modules` while `CategoryTheory.ObjectProperty.ι` lands in
`SheafOfModules.{u} S.ringCatSheaf`.  The two carry definitionally equal but syntactically
different `CategoryTheory.Category` instances, and instance search, which matches only up to
reducible unfolding, does not identify them: the composite of the two functors elaborates, but
no colimit preservation of the second factor is then found for it.  Hence the retyping
`AlgebraicGeometry.BigFppfOver.associatedModuleOfSheaf`, across which the preservation is
transported once, by hand, in
`AlgebraicGeometry.BigFppfOver.preservesColimitsOfShape_associatedModuleOfSheaf`.

The size statement is `CategoryTheory.Limits.PreservesColimitsOfSize.{u, u}`, at the universe
of the site.  A bare `CategoryTheory.Limits.PreservesColimits` would bind the index universe to
the hom universe of the source category, which is unrelated to the universe of `S`; the
source's "commutes with colimits" means small colimits indexed at the size of the site, and
that is what the equal-universe spelling says.  This follows the convention already written
into this library for the analogous clause of Stacks 09JJ and used in
`StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.Descent.QuasicoherentTransfer`.

The declarations below are stated for `τ = fppf`, and that is a property of *these*
declarations, not of the clauses.  `AlgebraicGeometry.FibredSite.baseStructureSheaf`
(`StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/StructureSheaf.lean:59`) supplies a
`CommRingCat`-valued structure sheaf on `AlgebraicGeometry.BigFppfOver.baseOverTopology B S hS τ`
for **every** `τ : SiteKind`, by restricting the fppf structure sheaf along
`AlgebraicGeometry.BigFppfOver.baseOverTopology_le_fppf`, so the category `Mod((Sch/S)_τ, 𝒪)`
*is* available for all five topologies and each clause can be stated.  **The functor is not
missing either**: `AlgebraicGeometry.BigFppfOver.structureMap` has the analogue
`AlgebraicGeometry.BigFppfOver.baseStructureMap`
(`library/SchemeTheory/Descent/AssociatedModule/BaseRingedSite.lean:206`) at every `τ`,
and the pullback along it is `AlgebraicGeometry.BigFppfOver.baseAssociatedModule`
(`library/SchemeTheory/Descent/AssociatedModule/BaseRingedSite.lean:232`), with
`baseAssociatedModule .fppf = associatedModule` by `rfl`.

**The inputs are not fppf-specific either, and clauses (2), (3), (4) are proved at every
`τ`** in
`StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.Descent.BaseAssociatedModuleColimits`,
as `AlgebraicGeometry.BigFppfOver.preservesColimitsOfShape_discrete_baseAssociatedModuleQcoh`,
`…preservesColimitsOfSize_baseAssociatedModuleQcoh` and
`…preservesFiniteColimits_baseAssociatedModuleQcoh`.  The adjunction, and with it cocontinuity
of `𝓕 ↦ 𝓕^a`, is `AlgebraicGeometry.BigFppfOver.baseAssociatedModuleAdjunction` and
`AlgebraicGeometry.BigFppfOver.preservesColimitsOfSize_baseAssociatedModule`
(`library/SchemeTheory/Descent/AssociatedModule/BaseRingedSite.lean:306` and `:317`),
both for every `τ : SiteKind`; the other input,
`AlgebraicGeometry.BigFppfOver.preservesColimitsOfShape_isQuasicoherent_ι` below, is about
`QCoh(𝒪_S)` alone.  (The coarser sites do carry a structure sheaf in this library, the
analogue of the functor is constructed there, and the two inputs just named are available at
every `τ`.)

The fppf statements are kept as they stand: they are what the rest of the development cites, and
at `τ = .fppf` they are the `τ`-general ones, `baseAssociatedModule` and `associatedModule`
agreeing by `rfl`.

The source's second functor, `QCoh(𝒪_S) ⥤ Mod(S_τ, 𝒪)` into the modules of a *small* site of
`S`, is a different construction and is not built here — but it is **not absent from the
library**.  At `τ = étale` it is `AlgebraicGeometry.SmallEtale.associatedModule`
(`library/SchemeTheory/Descent/AssociatedModule/SmallEtaleRingedSite.lean:417`), which
is Definition 03DU (4) at that `τ`, and clauses (2) and (3) for it are proved in
`SchemeTheory.Descent.Descent.SmallEtaleAssociatedModuleColimits`.
03DU (4) defines that functor for `τ ∈ {Zariski, étale}`, and the Zariski half is in the library
too: `AlgebraicGeometry.SmallZariski.associatedModule`
(`StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallZariskiRingedSite.lean:180`), over
`AlgebraicGeometry.SmallZariski.structureSheaf`, the sheaf `T/S ↦ Γ(T, 𝒪_T)` of 03DU (2) at that
`τ`.  Clauses (2) and (3) of 06VE are not stated for it here, though its colimit preservation is
(`ibid.:202`).

`𝓕^a` is taken in the form of Remark 03FH, the pullback along the morphism of ringed sites.
Stacks Definition 03DU (3) instead *defines* `𝓕^a` by its sections,
`(f : T → S) ↦ Γ(T, f^* 𝓕)`, and Remark 03FH is the identification of the two descriptions.
That identification is not proved in this library, and clauses (2) and (3) do not need it: they
assert that the functor is cocontinuous, which is a property of the functor however it is
presented, and the pullback is the presentation Remark 03FH names.  The last result below is
nevertheless stated so that the identification, once available, transfers the two clauses to any
other construction of `𝓕^a` with no further mathematics — in particular to the sections
description, whose presheaf-level half is
`AlgebraicGeometry.BigFppfOver.sectionsPresheafOfModules`.

Quasi-coherence of `𝒪_S`-modules is Mathlib's `SheafOfModules.IsQuasicoherent` rather than this
library's `SheafOfModules.IsQuasicoherentOnSite`, because the closure of quasi-coherence under
colimits on a scheme is proved for the former.

## References

* [Stacks Project, Tag 06VE](https://stacks.math.columbia.edu/tag/06VE)
* [Stacks Project, Tag 03DC](https://stacks.math.columbia.edu/tag/03DC)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03FH](https://stacks.math.columbia.edu/tag/03FH)
* [Stacks Project, Tag 01LA](https://stacks.math.columbia.edu/tag/01LA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe uK vK u

namespace AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Shape

variable (K : Type uK) [Category.{vK} K]
  [∀ R : CommRingCat.{u}, HasColimitsOfShape K (ModuleCat.{u} R)]
  [HasColimitsOfShape K (SheafOfModules.{u} S.ringCatSheaf)]

/-- Quasi-coherent `𝒪_S`-modules are closed under colimits of shape `K`. -/
private instance isClosedUnderColimitsOfShape_isQuasicoherent :
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).IsClosedUnderColimitsOfShape K :=
  DCAG.AlgebraicGeometry.QuasicoherentColimits.isClosedUnderColimitsOfShape S

/-- Colimits of shape `K` of quasi-coherent `𝒪_S`-modules exist: they are the colimits of the
same diagram of all `𝒪_S`-modules, which is quasi-coherent again. -/
public theorem hasColimitsOfShape_isQuasicoherent :
    HasColimitsOfShape K
      (SheafOfModules.isQuasicoherent S.ringCatSheaf).FullSubcategory := by
  exact Limits.hasColimitsOfShape_of_closedUnderColimits K _

/-- The inclusion of the quasi-coherent modules of a scheme into all its modules preserves
colimits of shape `K`: quasi-coherence is closed under those colimits, so the inclusion creates
them, and a functor creating colimits that its target has preserves them.

This is the half of Stacks 06VE (2), (3) that concerns the source category, and it is the
content of Schemes, Section 01LA that the source cites. -/
public theorem preservesColimitsOfShape_isQuasicoherent_ι :
    PreservesColimitsOfShape K (SheafOfModules.isQuasicoherent S.ringCatSheaf).ι := by
  have : CreatesColimitsOfShape K (SheafOfModules.isQuasicoherent S.ringCatSheaf).ι :=
    Limits.createsColimitsOfShapeFullSubcategoryInclusion K _
  infer_instance

end Shape

end AlgebraicGeometry.BigFppfOver

end
