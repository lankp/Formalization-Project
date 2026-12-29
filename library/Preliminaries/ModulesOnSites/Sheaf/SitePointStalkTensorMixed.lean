/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SitePointStalkTensorMixed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensor
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkTensorSheafifyLocallySmall
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.ModulesOnSites.Sites.Point.ModuleStalkSheafExact
public import Preliminaries.ModulesOnSites.RingedSite
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The stalk of a tensor product of sheaves of modules, at a site whose objects are larger than
its sections

Let `(C, J)` be a site, `Φ` a point of it and `O` a sheaf of commutative rings on `C`. The
tensor product of two sheaves of `O`-modules is the sheafification of the objectwise tensor
product of the underlying presheaves, and taking the stalk at `Φ` does not see that
sheafification, so the presheaf-level comparison
`DCAG.moduleFiberTensorIso` upgrades to a sheaf-level one

`(M ⊗_O N)_Φ ≅ M_Φ ⊗_{O_Φ} N_Φ`.

This file states it with the three universes free: the objects of `C` in `Type u`,
its morphisms in `Type v`, the sections and the point in `Type w`, tied together only by
`[LocallySmall.{w} C]`.

That is the shape a *small étale site* has. `AlgebraicGeometry.Space.smallEtaleRingedSite` is a
`CategoryTheory.RingedSite.{u + 1, u, u}`: its objects live in `Type (u + 1)` while its
structure sheaf is `CommRingCat.{u}`-valued, so `[Category.{u} C]` with `C : Type u` cannot be
instantiated there.

The isomorphism itself is
`DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall.stalkSheafTensorIso`, already stated
at free universes; this file records how it acts on germs.

## Main definitions

* `DCAG.tensorSheafModuleFiberIso`: **the stalk of a tensor product of sheaves of modules is
  the tensor product of the stalks**, at free universes.

## Implementation notes

The coefficient sheaf is the canonical `DCAG.SheafOfModules.Tensor.ringSheaf O`.
Its underlying presheaf is `O.obj ⋙ forget₂ CommRingCat RingCat`; the structured ringed-topos
accessor uses the same provider. The tensor product is
`DCAG.SheafOfModules.Tensor.sheafTensor`, the one
`DCAG.SheafOfModules.pushforwardTensorMap` builds its canonical map out of, so the statement
applies to that map's source and target without transport.

`DCAG.SheafOfModules.SitePointStalkSheafify` routes the same composite through
`PresheafOfModules.sheafification` and `DCAG.SheafOfModules.Tensor.ringSheaf`, and
its implementation notes record the cost of identifying that spelling of the presheaf of rings
with `O.obj ⋙ forget₂ CommRingCat RingCat` at the level of morphisms. No such identification is
needed here: every statement below is about objects and elements. The tensor bifunctor sheafifies
with the sealed `DCAG.SheafOfModules.Tensor.sheafification`, so the germ formula
`DCAG.tensorSheafModuleFiberIso_hom_germ` is stated with the unit of the sealed
`DCAG.SheafOfModules.Tensor.sheafificationAdjunction`; its proof passes to Mathlib's unit through
the component of `eqToHom (DCAG.SheafOfModules.Tensor.sheafification_def O)` with which
`DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall.stalkSheafTensorIso` is built.

Deliberately untagged. The clauses of Stacks 03EL are about an arbitrary morphism of ringed
topoi; a point of a site is one particular such morphism, so this covers neither clause, exactly
as `DCAG.SheafOfModules.SitePointStalkSheafify` records for its own statements.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 04EQ](https://stacks.math.columbia.edu/tag/04EQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open AlgebraicGeometry.SheafOfModules

universe w v u

namespace DCAG

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (Φ : J.Point.{w}) (O : Sheaf J CommRingCat.{w})

/-- **The stalk of a tensor product of sheaves of modules is the tensor product of the stalks,
at free universes.** For two sheaves of `O`-modules `M` and `N` on a site `(C, J)` and a point
`Φ` of that site, the stalk at `Φ` of `M ⊗_O N` is `M_Φ ⊗_{O_Φ} N_Φ`.

The objects of `C`, its morphisms, and the sections are at three independent universes, tied
only by `[LocallySmall.{w} C]`, so this applies to a small étale site, whose objects live one
universe above its sections.

This is `DCAG.SheafOfModules.SitePointStalkSheafify.LocallySmall.stalkSheafTensorIso`. -/
@[ega "0 4.1.5" "partial", sga "4 IV 13.5" "special case", sga "4 V 1.6.2" "special case"]
noncomputable def tensorSheafModuleFiberIso
    (M N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf O)) :
    (sheafModuleFiberOfCommRing Φ O).obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor O).obj M).obj N) ≅
      ((curriedTensor (ModuleCat.{w} (ringFiber Φ O.obj))).obj
          ((sheafModuleFiberOfCommRing Φ O).obj M)).obj
        ((sheafModuleFiberOfCommRing Φ O).obj N) :=
  SheafOfModules.SitePointStalkSheafify.LocallySmall.stalkSheafTensorIso Φ O M N

end DCAG

end
