/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricSituation/DegreeOnePiece.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import Preliminaries.SheavesOfModules.SymmetricSituation.Quasicoherence

/-!
# The part of degree one of the symmetric algebra

## Main definitions

* `PresheafOfModules.symmetricAlgebraSheafifyPieceOneIso`: the sheafification of `F` is the part of
  degree one of its symmetric algebra.
* `AlgebraicGeometry.Scheme.Modules.symmetricAlgebraGenIso`: a sheaf of modules on a scheme is the
  part of degree one of its symmetric algebra.

## References

* [Stacks Project, Tag 01CF](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite PresheafOfModules TopologicalSpace

universe v u w a

namespace PresheafOfModules

/-! ### The identification after sheafification -/

section Sheafify

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{w}} {R : Sheaf J RingCat.{w}}
  (α : (O ⋙ forget₂ CommRingCat RingCat) ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max w a}]
  [HasWeakSheafify J AddCommGrpCat.{max w a}]
  (F : PresheafOfModules.{max w a} (O ⋙ forget₂ CommRingCat RingCat))

/-- The sheafification of `F` is the part of degree one of its symmetric algebra. -/
noncomputable def symmetricAlgebraSheafifyPieceOneIso :
    (sheafification α).obj F ≅ (symmetricAlgebraSheafify α F).piece 1 :=
  (sheafification α).mapIso (symmetricAlgebraGenIso F)

/-- The isomorphism `symmetricAlgebraSheafifyPieceOneIso` is the canonical morphism into degree one.
-/
@[simp]
theorem symmetricAlgebraSheafifyPieceOneIso_hom :
    (symmetricAlgebraSheafifyPieceOneIso α F).hom = symmetricAlgebraSheafifyGen α F := rfl

end Sheafify

end PresheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) (F : SheafOfModules.{u} X.ringCatSheaf)

/-- A sheaf of modules on a scheme is the part of degree one of its symmetric algebra. -/
noncomputable def symmetricAlgebraGenIso : F ≅ (symmetricAlgebra X F).piece 1 :=
  (sheafificationIso X F).symm ≪≫
    @PresheafOfModules.symmetricAlgebraSheafifyPieceOneIso.{u, u, u, u} _ _ _ X.sheaf.obj
      X.ringCatSheaf (𝟙 X.ringCatSheaf.obj) (isLocallyInjective_id_ringCatSheaf X)
      (isLocallySurjective_id_ringCatSheaf X) inferInstance inferInstance F.val

/-- The isomorphism `symmetricAlgebraGenIso` is the canonical morphism into degree one. -/
@[simp]
theorem symmetricAlgebraGenIso_hom :
    (symmetricAlgebraGenIso X F).hom = symmetricAlgebraGen X F := rfl

/-- **The degree-one generator `F ⟶ Sym¹(F)` of the symmetric algebra of a module sheaf on a
scheme is an isomorphism.** -/
theorem isIso_symmetricAlgebraGen : IsIso (symmetricAlgebraGen X F) :=
  inferInstanceAs (IsIso (symmetricAlgebraGenIso X F).hom)

end AlgebraicGeometry.Scheme.Modules

end
