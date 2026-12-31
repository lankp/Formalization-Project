/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections/ConstantSheafCorepresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.GlobalSections

/-!
# Global sections of abelian sheaves are corepresented by the constant sheaf

## Main definitions

* `ModuleSheafCohomology.globalSectionsIsoCoyonedaConstantSheaf`: global sections of abelian
  sheaves on a site are corepresented by the constant sheaf `ℤ`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits

universe v u'

namespace ModuleSheafCohomology

variable {D : Type u'} [Category.{v} D] (K : GrothendieckTopology D) [HasSheafify K Ab.{u'}]
  [HasGlobalSectionsFunctor K Ab.{u'}]

/-- Global sections of abelian sheaves on a site are corepresented by the constant sheaf `ℤ`. -/
def globalSectionsIsoCoyonedaConstantSheaf :
    Sheaf.Γ K Ab.{u'} ≅ preadditiveCoyoneda.obj
      (op ((constantSheaf K Ab.{u'}).obj (AddCommGrpCat.of (ULift.{u'} ℤ)))) := by
  refine (NatIso.ofComponents (fun F ↦
    (((constantSheafΓAdj K Ab.{u'}).homAddEquiv (AddCommGrpCat.of (ULift.{u'} ℤ)) F).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv _)).toAddCommGrpIso) ?_).symm
  intro F G f
  ext x
  change ((constantSheaf K Ab.{u'}).obj (AddCommGrpCat.of (ULift.{u'} ℤ)) ⟶ F) at x
  change ((constantSheafΓAdj K Ab.{u'}).homEquiv _ G (x ≫ f)) (ULift.up (1 : ℤ)) =
    ((Sheaf.Γ K Ab.{u'}).map f)
      (((constantSheafΓAdj K Ab.{u'}).homEquiv _ F x) (ULift.up (1 : ℤ)))
  exact ConcreteCategory.congr_hom ((constantSheafΓAdj K Ab.{u'}).homEquiv_naturality_right x f)
    (ULift.up (1 : ℤ))

end ModuleSheafCohomology
