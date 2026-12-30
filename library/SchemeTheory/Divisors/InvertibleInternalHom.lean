/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/InvertibleInternalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Preliminaries.SheavesOfModules.Divisors.TensorPower

/-!
# An invertible tensor factor identifies the other factor with an internal Hom

Let `𝒪` be a presheaf of commutative rings on a site `(C, J)` whose underlying presheaf of
rings is a sheaf, let `G` be an invertible sheaf of `𝒪`-modules and let `M`, `H` be sheaves of
`𝒪`-modules together with an isomorphism `M ⊗_𝒪 G ≅ H`.  Then `M` is the internal Hom
`Hom_𝒪(G, H)`: a section of `M` over an object `U` of the site is the same thing as a morphism
`G|_U ⟶ H|_U` on the slice site over `U`.

The comparison is the usual currying.  A section `s` of `M` over `U` goes to the morphism which
takes a section `t` of `G` over an object of `C/U` to the value of the pairing `M ⊗_𝒪 G ⟶ H` on
`s ⊗ t`.

## Main definitions

* `DCAG.PresheafOfModules.TensorInternalHom.freeRepresentable` is the free presheaf of
  modules on a representable presheaf of sets, and
  `DCAG.PresheafOfModules.TensorInternalHom.tensorFreeHomEquiv` identifies the morphisms
  `free(U) ⊗ G ⟶ H` with the sections of `Hom_𝒪(G, H)` over `U`.
* `DCAG.SheafOfModules.Invertible.tensorCurryLinearEquiv` is the comparison
  `M(U) ≃ Hom_𝒪(G, H)(U)` attached to an invertible `G` and an isomorphism `M ⊗_𝒪 G ≅ H`.

## Implementation notes

**Universes.** The module universe `w` is both the universe of the rings of sections and the
universe of the morphisms of the site: the first because the monoidal structure on presheaves
of modules requires it, the second because the free module on a representable presheaf of sets
is only defined then.  The universe of the objects of the site is free, and this matters:
`Hom_𝒪(G, H)` has its sections in `max u w`, one universe above the sections of `G` and `H`
when the objects of the site live above its morphisms, as they do on the small étale site of an
algebraic space.  So the comparison cannot be an isomorphism of sheaves of modules, and is
instead a family of linear equivalences on sections, natural for restriction.  For the same
reason the currying isomorphism
`DCAG.PresheafOfModules.InternalHom.presheafInternalHomTensorIso` does not apply here: it is an
isomorphism of presheaves of modules, so it needs the sections of the internal Hom to lie in the
module universe, which forces `w = max u w`.

**Retyping.** A section of `M|_U` over an object `V` of `C/U`, a section of `M` over the object
underlying `V`, and the value of a semilinear restriction map all have the same carrier but
carry different `ModuleCat` indices, and instance search cannot connect the spellings.  Rather
than relax the ambient transparency, each identification is named once — `restrSection`,
`sectionOfRestr` and `ofRestrHom` — and the development is phrased through those names.

## References

* [Stacks Project, Tag 0841](https://stacks.math.columbia.edu/tag/0841)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open scoped TensorProduct

universe u w

namespace DCAG.SheafOfModules.Invertible

open AlgebraicGeometry.SheafOfModules (IsInvertible)
open DCAG.SheafOfModules.TensorSheafification
variable {C : Type u} [Category.{w} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

section Pairing

/-- The monoidal structure `PresheafOfModulesOfCommRing.monoidalCategory` on presheaves of
modules over the structure sheaf of rings. -/
local instance monoidalCategoryStructureSheaf :
    MonoidalCategory (_root_.PresheafOfModules.{w} (structureSheaf O hO).obj) :=
  _root_.PresheafOfModulesOfCommRing.monoidalCategory (R := O)

/-- The underlying presheaf of modules of a sheaf of modules, read over the presheaf of rings
`DCAG.ringPresheaf O` that indexes the presheaf-level constructions. -/
def valPresheaf (M : _root_.SheafOfModules.{w} (structureSheaf O hO)) :
    _root_.PresheafOfModules.{w} (ringPresheaf O) := M.val

/-- A morphism of sheaves of modules, read as a morphism of the underlying presheaves of
modules over `DCAG.ringPresheaf O`. -/
def valPresheafMap {M N : _root_.SheafOfModules.{w} (structureSheaf O hO)} (φ : M ⟶ N) :
    valPresheaf O hO M ⟶ valPresheaf O hO N := φ.val

end Pairing

end DCAG.SheafOfModules.Invertible

end
