/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricAlgebraConstruction/DegreeZero/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Unit
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme

/-!
# The part of degree zero of the symmetric algebra

## Main definitions

* `PresheafOfModules.symmetricAlgebraSheafifyPieceZeroIso`: the part of degree zero of the symmetric
  algebra of a sheaf of modules is the structure sheaf.
* `AlgebraicGeometry.Scheme.Modules.symmetricAlgebraPieceZeroIso`: the same for a sheaf of modules
  on a scheme.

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

/-- Degree zero of `Sym(F)` is the free rank-one sheaf of modules. -/
noncomputable def symmetricAlgebraSheafifyPieceZeroIso :
    (symmetricAlgebraSheafify α F).piece 0 ≅ SheafOfModules.unit R :=
  ((sheafification α).mapIso (symPowIntZeroIso F)).symm ≪≫ sheafificationObjUnitIso α

end PresheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) (F : SheafOfModules.{u} X.ringCatSheaf)

/-- Degree zero of the symmetric algebra of a module sheaf on a scheme is the structure sheaf. -/
noncomputable def symmetricAlgebraPieceZeroIso :
    (symmetricAlgebra X F).piece 0 ≅ SheafOfModules.unit X.ringCatSheaf :=
  @PresheafOfModules.symmetricAlgebraSheafifyPieceZeroIso.{u, u, u} _ _ _ X.sheaf.obj
    X.ringCatSheaf (𝟙 X.ringCatSheaf.obj) (isLocallyInjective_id_ringCatSheaf X)
    (isLocallySurjective_id_ringCatSheaf X) inferInstance inferInstance F.val

end AlgebraicGeometry.Scheme.Modules

end
