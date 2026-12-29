/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/Tensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
import Preliminaries.Tags.StacksAttribute

/-!
# Tensor products of sheaves of modules on a site

Let `O` be a presheaf of commutative rings on a site `(C, J)`, let `Osharp` be an associated
sheaf of commutative rings, and let `F` and `G` be presheaves of `O`-modules. The tensor
product of two sheaves of modules is obtained by sheafifying the tensor product of the
underlying presheaves of modules, and this construction is compatible with sheafification:
the tensor product of the sheaves associated with `F` and `G` is canonically isomorphic to
the sheaf associated with the presheaf tensor product `F ⊗ G`.

## Main definitions

* `DCAG.SheafOfModules.Tensor.sheafTensor` is the canonical tensor product of sheaves
  of modules, defined by sheafifying the tensor product of their underlying presheaves.

## Main results

* `PresheafOfModules.sheafificationTensorIso` expresses compatibility of sheafification with
  tensor products in independent module universes.
* `PresheafOfModules.sheafificationTensorIso_hom_unit_tmul` characterizes that isomorphism
  on the images of pure tensors under the generic sheafification units.

## Implementation notes

An associated sheaf of rings is represented by a locally bijective map from the original
presheaf of rings, rather than by a choice of sheafification functor. The compatibility
result is stated as an isomorphism of bifunctors, so naturality in both presheaves of
modules is part of the statement. Its canonicality is pinned down by requiring that its
components carry the sheafification-unit image of the tensor of the two unit images to the
sheafification-unit image of the original pure tensor.

The descent machinery `descent_fiber`, `descent_exists`, `descentFun`,
`descentFun_naturality` and `descentFun_comp` for type-valued presheaves is proved by hand
rather than obtained from `CategoryTheory.MorphismProperty.isLocal.homEquiv`, because the
latter needs `J.WEqualsLocallyBijective (Type w)`, which is available only when the universe
`w` of sections is `max u v`; here it is independent of the universes of the site. The target
sheaf is allowed to take its sections in a universe of its own, so the descended datum is a
family of maps together with its compatibility with restriction rather than a morphism of
presheaves; `descent` and `descent_comp` are the bundled form, available when the source and
target presheaves take sections in the same universe.

Instance search cannot see through `PresheafOfModules.sheafification`, so the local
injectivity and surjectivity of `unitTypes` are supplied as the bridging instances
`isLocallyInjective_unitTypes` and `isLocallySurjective_unitTypes`.

## References

* [Stacks, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v u w w'

namespace AlgebraicGeometry.SheafOfModules

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The underlying map of presheaves of rings of a map to an associated sheaf of commutative
rings. -/
abbrev associatedRingMap {O : Cᵒᵖ ⥤ CommRingCat.{w}}
    {Osharp : Sheaf J CommRingCat.{w}} (a : O ⟶ Osharp.obj) :
    O ⋙ forget₂ CommRingCat.{w} RingCat.{w} ⟶ (DCAG.SheafOfModules.Tensor.ringSheaf Osharp).obj :=
  Functor.whiskerRight a (forget₂ CommRingCat.{w} RingCat.{w})

/-- The objectwise tensor product gives a monoidal structure on presheaves of modules over
the underlying presheaf of rings of `Osharp`. -/
noncomputable instance monoidalCategoryAssociatedRing
    (Osharp : Sheaf J CommRingCat.{w}) :
    MonoidalCategory (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Osharp).obj) :=
  PresheafOfModulesOfCommRing.monoidalCategory (R := Osharp.obj)

end AlgebraicGeometry.SheafOfModules
