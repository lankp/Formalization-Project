/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulesMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.SheavesOfModules.GradedSectionRing.Preadditive

/-!
# The tensor product of `𝒪_F`-modules on an algebraic space

Let `F` be an algebraic space.  Its small étale ringed site carries a structure sheaf of
commutative rings, and `AlgebraicGeometry.Space.Modules` is the category of sheaves of modules
over that structure sheaf with its commutativity forgotten.  This file equips that category with
the tensor product of Stacks 01CA: the sheafification of the objectwise tensor product
`U ↦ G(U) ⊗_{𝒪_F(U)} G'(U)`, as a symmetric monoidal structure whose unit is `𝒪_F` itself.

The construction is `DCAG.SheafOfModules.monoidalCategory` of
`Preliminaries.ModulesOnSites.Sheaf.Monoidal`, applied to the structure sheaf of the
small étale site.  Nothing is restated and no new mathematics is proved; what this file does is
check that the construction *applies*, which is a question about universes and nothing else, and
record the two identifications that pin the resulting tensor product down.

## Main definitions

* `AlgebraicGeometry.Space.modulesMonoidalCategory`: **the tensor product of `𝒪_F`-modules.**
* `AlgebraicGeometry.Space.modulesBraidedCategory` and
  `AlgebraicGeometry.Space.modulesSymmetricCategory`: its braiding and the symmetry of that
  braiding.

## Main results

* `AlgebraicGeometry.Space.structureRingPresheaf_isSheaf`: the underlying presheaf of rings of
  the structure sheaf of the small étale site is a sheaf, in the spelling that the tensor product
  of Stacks 05NA is indexed by.
* `AlgebraicGeometry.Space.modulesTensorObjIso`: the tensor product of two `𝒪_F`-modules is the
  sheafification of their objectwise tensor product, which is what identifies it with the tensor
  product of Stacks 01CA rather than with some other bifunctor.

## Implementation notes

The module universe is pinned to the universe of the schemes.  This is forced and is the whole
content of the file.  Mathlib's monoidal structure on presheaves of modules exists only when the
module sections and the coefficient rings share a universe, so the tensor product of
`𝒪_F`-modules can only live at the universe of `𝒪_F`, which is the universe `u` of the schemes;
the objects of the small étale site, by contrast, live in `Type (u + 1)`.  Sheafification of
`AddCommGrpCat.{u}`-valued presheaves on a site whose objects live in `Type (u + 1)` is not
available in general, and it is available here only because the small étale site is
`CategoryTheory.EssentiallySmall.{u}`
(`AlgebraicGeometry.Space.SmallEtale.instEssentiallySmall`), which is what
`AlgebraicGeometry.Space.SmallEtale.instHasSheafify` exploits.  Without that smallness there
would be no tensor product of `𝒪_F`-modules at all.

No `@[stacks 03M1]` attribute is claimed and no clause of Stacks 03M1 is proved here.  Clause (5)
of Stacks 03M1 asserts that a tensor product of quasi-coherent modules is quasi-coherent; this
file supplies the tensor product that that clause is about, and nothing else.  For the same
reason no `@[stacks 01CA]` attribute is claimed either: the tensor product being registered
against that tag is `DCAG.SheafOfModules.Tensor.sheafTensor`, and
`AlgebraicGeometry.Space.modulesTensorObjIso` is the identification with it.

The structure sheaf appears in two spellings, `AlgebraicGeometry.RingedSite.ringSheaf` of the
small étale ringed site and `DCAG.SheafOfModules.TensorSheafification.structureSheaf` of the
  underlying presheaf of commutative
rings.  They are equal by `rfl`, since both are the composition with
`CategoryTheory.forget₂ CommRingCat RingCat` and the sheaf conditions are propositions, which is
`AlgebraicGeometry.Space.ringSheaf_eq_structureSheaf`; the monoidal structure is therefore stated
directly for `AlgebraicGeometry.Space.Modules` and not for a second category.

The monoidal, braided and symmetric structures are `instance_reducible` definitions activated by
`attribute [local instance]`, not global instances, exactly as
`DCAG.SheafOfModules.monoidalCategory` is: a global monoidal instance on a category of sheaves
of modules is found by instance search in every statement about such sheaves, including the ones
whose intended tensor product is a different one.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The presheaf of rings underlying the structure sheaf of the small étale site of an algebraic
space is a sheaf.

This is the sheaf condition in the spelling
  `DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf` that the tensor
product of sheaves of modules is indexed by; it is the sheaf condition already carried by
`AlgebraicGeometry.RingedSite.ringSheaf` of the small étale ringed site. -/
theorem structureRingPresheaf_isSheaf :
    Presheaf.IsSheaf (SmallEtale.topology B S hS F)
      (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf (structureSheaf B S hS F
        hF).obj) :=
  ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).property

/-- **The tensor product of `𝒪_F`-modules on an algebraic space `F`.**  The symmetric monoidal
structure on `AlgebraicGeometry.Space.Modules` whose tensor product is the sheafification of the
objectwise tensor product and whose unit is `𝒪_F`.

This is `DCAG.SheafOfModules.monoidalCategory` for the structure sheaf of the small étale site.
The module universe is the universe of the schemes; see the implementation notes for why it
cannot be anything else. -/
@[instance_reducible]
noncomputable def modulesMonoidalCategory :
    MonoidalCategory (Modules.{u, u} B S hS F hF) :=
  DCAG.SheafOfModules.monoidalCategory (structureSheaf B S hS F hF).obj
    (structureRingPresheaf_isSheaf B S hS F hF)

attribute [local instance] modulesMonoidalCategory

/-- The tensor product of two `𝒪_F`-modules is the sheafification of their objectwise tensor
product, the tensor product sheaf of Stacks 01CA.

The monoidal structure is produced by localizing the monoidal structure of presheaves of modules
along sheafification, so its associators and unitors are not given by formulas; this isomorphism
is what pins the tensor product itself down. -/
noncomputable def modulesTensorObjIso (G G' : Modules.{u, u} B S hS F hF) :
    G ⊗ G' ≅ ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      (structureSheaf B S hS F hF)).obj G).obj G' :=
  DCAG.SheafOfModules.tensorObjIso (structureSheaf B S hS F hF).obj
    (structureRingPresheaf_isSheaf B S hS F hF) G G'

/-- The braiding of the tensor product of `𝒪_F`-modules, transported from the braiding of
presheaves of modules. -/
@[instance_reducible]
noncomputable def modulesBraidedCategory :
    BraidedCategory (Modules.{u, u} B S hS F hF) :=
  DCAG.SheafOfModules.braidedCategory (structureSheaf B S hS F hF).obj
    (structureRingPresheaf_isSheaf B S hS F hF)

end AlgebraicGeometry.Space

end
