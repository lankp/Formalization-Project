/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/StalkSemilinearComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.Categories.Functor.Bifunctor
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatStalk
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.Tags.StacksAttribute

/-!
# Zero morphisms, stalks and sheafification

## References

* [Stacks Project, Tag 04EQ](https://stacks.math.columbia.edu/tag/04EQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe z v u rr

namespace DCAG

variable {C : Type u} [Category.{v} C] [LocallySmall.{z} C]
  {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{z} RingCat.{z})]
  (Φ : J.Point.{z}) (O : Sheaf J CommRingCat.{z})

section ZeroMorphisms

universe uA vA

/-- The stalk at a point of a site preserves zero morphisms. -/
instance presheafFiber_preservesZeroMorphisms (Φ : J.Point.{z}) {A : Type uA} [Category.{vA} A]
    [HasZeroMorphisms A] [HasColimitsOfSize.{z, z} A] :
    (Φ.presheafFiber (A := A)).PreservesZeroMorphisms where
  map_zero P Q := by
    apply Φ.presheafFiber_hom_ext
    intro U x
    rw [Φ.toPresheafFiber_naturality]
    simp

variable {R₀ : Cᵒᵖ ⥤ RingCat.{z}} {R : Sheaf J RingCat.{z}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{z}] [HasWeakSheafify J AddCommGrpCat.{z}]

/-- The abelian presheaf of the sheafification of a presheaf of modules preserves zero morphisms. -/
instance sheafificationCompForgetCompToPresheaf_preservesZeroMorphisms :
    (PresheafOfModules.sheafification.{z} α ⋙ SheafOfModules.forget R ⋙
      PresheafOfModules.toPresheaf R.obj).PreservesZeroMorphisms :=
  Functor.preservesZeroMorphisms_of_iso
    (PresheafOfModules.sheafificationCompForgetCompToPresheaf α).symm

/-- Sheafification of presheaves of modules preserves zero morphisms. -/
instance sheafification_preservesZeroMorphisms :
    (PresheafOfModules.sheafification.{z} α).PreservesZeroMorphisms where
  map_zero M N :=
    (SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj).map_injective
      (((PresheafOfModules.sheafification.{z} α ⋙ SheafOfModules.forget R ⋙
          PresheafOfModules.toPresheaf R.obj).map_zero M N).trans
        ((SheafOfModules.forget R ⋙ PresheafOfModules.toPresheaf R.obj).map_zero _ _).symm)

end ZeroMorphisms

/-- The germ of a section of a sheaf of modules is natural in the sheaf. -/
lemma moduleStalkGerm_naturality
    {M M' : SheafOfModules.{z} (commRingSheafToRingSheaf O)} (g : M ⟶ M')
    (U : C) (x : Φ.fiber.obj U) (m : M.val.obj (op U)) :
    (sheafModuleFiberOfCommRing Φ O).map g (moduleStalkGerm Φ O M U x m) =
      moduleStalkGerm Φ O M' U x (g.val.app (op U) m) :=
  toPresheafModuleFiber_naturality Φ g.val U x m

end DCAG
