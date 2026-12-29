/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricAlgebraConstruction/DegreeZero/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Unit
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Sectionwise

/-!
# Degree zero of the symmetric algebra is the structure sheaf

`PresheafOfModules.symmetricAlgebraSheafify α F` is the symmetric algebra of the sheafification
of a presheaf of modules `F`, as a sheaf of graded algebras, and
`AlgebraicGeometry.Scheme.Modules.symmetricAlgebra X F` is its instantiation at a module sheaf on
a scheme. This file identifies the degree-zero piece of either with the free rank-one sheaf of
modules on the base, compatibly with the units, and reads off the consequence that multiplying
the algebra unit by a function on the base is a bijection onto the degree-zero local sections.

The identification is the composite of two steps: `PresheafOfModules.symPowIntZeroIso`
identifies `Sym⁰ F` with the free rank-one presheaf of modules at the sectionwise level, and
`PresheafOfModules.sheafificationObjUnitIso` carries the free rank-one presheaf of modules across
the sheafification.

## Main definitions

* `PresheafOfModules.symmetricAlgebraSheafifyPieceZeroIso`: **degree zero of `Sym(F)` is the free
  rank-one sheaf of modules**, `(symmetricAlgebraSheafify α F).piece 0 ≅ SheafOfModules.unit R`.
* `AlgebraicGeometry.Scheme.Modules.symmetricAlgebraPieceZeroIso`: the same for the symmetric
  algebra of a module sheaf on a scheme.

## Implementation notes

The module universe is the ring universe: `PresheafOfModules.unit` forces it, so the site-level
results are stated for a presheaf of modules in the ring universe `w`. A scheme fixes every
universe to `u`, so the scheme-level results are unaffected.

The scheme-level results pass their instance arguments positionally, with the universes pinned:
supplying `α := 𝟙 X.ringCatSheaf.obj` asks the elaborator to solve `?R.obj ≟ X.ringCatSheaf.obj`,
a projection it cannot invert, and the four instance arguments are then synthesized against goals
still carrying `?R`.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 02TX](https://stacks.math.columbia.edu/tag/02TX)
-/

@[expose] public section

open CategoryTheory Opposite PresheafOfModules TopologicalSpace

universe v u w

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {R : Sheaf J RingCat.{w}}
  (α : (O ⋙ forget₂ CommRingCat RingCat) ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (F : PresheafOfModules.{w} (O ⋙ forget₂ CommRingCat RingCat))

/-- **Degree zero of `Sym(F)` is the free rank-one sheaf of modules.** The degree-zero piece of
the sheafified symmetric algebra is the sheafification of `Sym⁰ F`, which is the free rank-one
presheaf of modules by `PresheafOfModules.symPowIntZeroIso`, and
`PresheafOfModules.sheafificationObjUnitIso` carries that across the sheafification. -/
noncomputable def symmetricAlgebraSheafifyPieceZeroIso :
    (symmetricAlgebraSheafify α F).piece 0 ≅ SheafOfModules.unit R :=
  ((sheafification α).mapIso (symPowIntZeroIso F)).symm ≪≫ sheafificationObjUnitIso α

end PresheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) (F : SheafOfModules.{u} X.ringCatSheaf)

/-- **Degree zero of the symmetric algebra of a module sheaf on a scheme is the structure
sheaf.** -/
noncomputable def symmetricAlgebraPieceZeroIso :
    (symmetricAlgebra X F).piece 0 ≅ SheafOfModules.unit X.ringCatSheaf :=
  @PresheafOfModules.symmetricAlgebraSheafifyPieceZeroIso.{u, u, u} _ _ _ X.sheaf.obj
    X.ringCatSheaf (𝟙 X.ringCatSheaf.obj) (isLocallyInjective_id_ringCatSheaf X)
    (isLocallySurjective_id_ringCatSheaf X) inferInstance inferInstance F.val

end AlgebraicGeometry.Scheme.Modules

end
