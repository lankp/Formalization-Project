/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafInternalHom/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.SheavesOfModules.InternalHom.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.CategoryTheory.Monoidal.Braided.Reflection
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# The internal hom for sheaves of modules

## Main definitions

* `DCAG.SheafInternalHom.localIso`: the local isomorphisms of presheaves of modules: the morphisms
  which are locally bijective, equivalently those inverted by sheafification.
* `DCAG.SheafInternalHom.monoidalCategory`: the monoidal structure on sheaves of modules.
* `DCAG.SheafInternalHom.sheafifyMonoidal`: sheafification is a monoidal functor.
* `DCAG.SheafInternalHom.braidedCategory`: the monoidal structure of `monoidalCategory` is braided.
* `DCAG.SheafInternalHom.tensorSheafifyIso`: the comparison isomorphism: tensoring commutes with
  sheafification.
* `DCAG.SheafInternalHom.sheafifyCounitIso`: sheafifying the underlying presheaf of a sheaf of
  modules returns it: the counit of the sheafification adjunction is an isomorphism, sheaves of
  modules being reflective.
* `DCAG.SheafInternalHom.tensorLeftIso`: the monoidal `tensorLeft` on sheaves of modules is the
  sheafified objectwise tensor product.
* `DCAG.SheafInternalHom.monoidalClosed`: the internal hom for sheaves of modules.
* `DCAG.SheafInternalHom.schemeMonoidalCategory`: the monoidal structure on the sheaves of modules
  over a scheme.

## Main results

* `DCAG.SheafInternalHom.W_whiskerLeft`: Local isomorphisms of presheaves of modules are stable
  under tensoring on the left.
* `DCAG.SheafInternalHom.isMonoidal_localIso`: the local isomorphisms of presheaves of modules form
  a monoidal class of morphisms.
* `DCAG.SheafInternalHom.isLocalization_sheafify`: sheafification of presheaves of modules is a
  localization functor at the local isomorphisms.
* `DCAG.SheafInternalHom.presheafMonoidalClosed`: Presheaves of modules over the structure sheaf of
  rings are monoidal closed.
* `DCAG.SheafInternalHom.isSheaf_structureRingPresheaf`: the underlying presheaf of rings of the
  structure sheaf of a scheme is a sheaf.

## References

* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public section

universe v u w

open CategoryTheory MonoidalCategory Limits DCAG.SheafOfModules.TensorSheafification
open DCAG (ringPresheaf)

namespace DCAG.SheafInternalHom

section LocalIsomorphisms

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}) [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Local isomorphisms of presheaves of modules are stable under tensoring on the left. -/
theorem W_whiskerLeft (X : PresheafOfModules.{w} (ringPresheaf 𝒪))
    {A B : PresheafOfModules.{w} (ringPresheaf 𝒪)} (f : A ⟶ B)
    (hf : J.W ((PresheafOfModules.toPresheaf (ringPresheaf 𝒪)).map f)) :
    J.W ((PresheafOfModules.toPresheaf (ringPresheaf 𝒪)).map (X ◁ f)) := by
  have h := W_whiskerRight 𝒪 f X hf
  have hnat : X ◁ f = (β_ X A).hom ≫ (f ▷ X) ≫ (β_ X B).inv := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right X f,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hnat, Functor.map_comp, Functor.map_comp]
  exact MorphismProperty.RespectsIso.precomp _ _ _
    (MorphismProperty.RespectsIso.postcomp _ _ _ h)

end LocalIsomorphisms

section MonoidalStructure

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules

/-- The local isomorphisms of presheaves of modules: the morphisms which are locally bijective,
equivalently those inverted by sheafification. -/
abbrev localIso : MorphismProperty (PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj) :=
  J.W.inverseImage (PresheafOfModules.toPresheaf (structureSheaf 𝒪 h𝒪).obj)

/-- The local isomorphisms of presheaves of modules form a monoidal class of morphisms. -/
local instance isMonoidal_localIso : (localIso 𝒪 h𝒪).IsMonoidal where
  whiskerLeft X _ _ g hg := W_whiskerLeft 𝒪 X g hg
  whiskerRight f hf Y := W_whiskerRight 𝒪 f Y hf

/-- Sheafification of presheaves of modules is a localization functor at the local isomorphisms. -/
local instance isLocalization_sheafify : (sheafify 𝒪 h𝒪).IsLocalization (localIso 𝒪 h𝒪) :=
  inferInstanceAs ((PresheafOfModules.sheafification
    (𝟙 (structureSheaf 𝒪 h𝒪).obj)).IsLocalization _)

/-- The monoidal structure on sheaves of modules. -/
@[instance_reducible]
noncomputable def monoidalCategory :
    MonoidalCategory (SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :=
  inferInstanceAs (MonoidalCategory
    (LocalizedMonoidal (sheafify 𝒪 h𝒪) (localIso 𝒪 h𝒪) (Iso.refl _)))

attribute [local instance] monoidalCategory

/-- Sheafification is a monoidal functor. -/
@[instance_reducible]
noncomputable def sheafifyMonoidal : (sheafify 𝒪 h𝒪).Monoidal :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory
    (sheafify 𝒪 h𝒪) (localIso 𝒪 h𝒪) (Iso.refl _)).Monoidal

attribute [local instance] sheafifyMonoidal

/-- The monoidal structure of `monoidalCategory` is braided. -/
@[instance_reducible]
noncomputable def braidedCategory :
    BraidedCategory (SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :=
  inferInstanceAs (BraidedCategory
    (LocalizedMonoidal (sheafify 𝒪 h𝒪) (localIso 𝒪 h𝒪) (Iso.refl _)))

/-- The comparison isomorphism: tensoring commutes with sheafification. -/
noncomputable def tensorSheafifyIso (M : PresheafOfModules.{w} (structureSheaf 𝒪 h𝒪).obj) :
    sheafify 𝒪 h𝒪 ⋙ tensorLeft ((sheafify 𝒪 h𝒪).obj M) ≅
      (PresheafOfModules.tensorBifunctor.{v, u, w, w, w} 𝒪).obj M ⋙ sheafify 𝒪 h𝒪 :=
  NatIso.ofComponents (fun N ↦ Functor.Monoidal.μIso (sheafify 𝒪 h𝒪) M N)
    (fun f ↦ Functor.LaxMonoidal.μ_natural_right (sheafify 𝒪 h𝒪) M f)

/-- Sheafifying the underlying presheaf of a sheaf of modules returns it: the counit of the
sheafification adjunction is an isomorphism, sheaves of modules being reflective. -/
noncomputable def sheafifyCounitIso :
    (SheafOfModules.forget (structureSheaf 𝒪 h𝒪) ⋙
      PresheafOfModules.restrictScalars (𝟙 (structureSheaf 𝒪 h𝒪).obj)) ⋙
        sheafify 𝒪 h𝒪 ≅ 𝟭 _ :=
  asIso (sheafifyAdjunction 𝒪 h𝒪).counit

/-- The monoidal `tensorLeft` on sheaves of modules is the sheafified objectwise tensor product. -/
noncomputable def tensorLeftIso (A : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪)) :
    tensorLeft A ≅ (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
      ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).obj A :=
  ((curriedTensor _).mapIso ((sheafifyCounitIso 𝒪 h𝒪).app A)).symm ≪≫
    (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight (sheafifyCounitIso 𝒪 h𝒪).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (tensorSheafifyIso 𝒪 h𝒪 _ ≪≫
          Functor.isoWhiskerLeft _ (eqToIso (DCAG.SheafOfModules.Tensor.sheafification_def
            ⟨𝒪, Presheaf.isSheaf_of_isSheaf_comp _ 𝒪 (forget₂ CommRingCat RingCat) h𝒪⟩).symm))

end MonoidalStructure

section MonoidalClosedStructure

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{u})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  isMonoidal_localIso isLocalization_sheafify monoidalCategory sheafifyMonoidal

/-- Presheaves of modules over the structure sheaf of rings are monoidal closed. -/
noncomputable local instance presheafMonoidalClosed :
    MonoidalClosed (PresheafOfModules.{u} (structureSheaf 𝒪 h𝒪).obj) := by
  change MonoidalClosed (PresheafOfModulesOfCommRing.{u} 𝒪)
  infer_instance

/-- The internal hom for sheaves of modules. -/
@[instance_reducible]
noncomputable def monoidalClosed :
    MonoidalClosed (SheafOfModules.{u} (structureSheaf 𝒪 h𝒪)) :=
  Monoidal.Reflective.monoidalClosed (sheafifyAdjunction 𝒪 h𝒪)

end MonoidalClosedStructure

section Scheme

open AlgebraicGeometry

/-- The underlying presheaf of rings of the structure sheaf of a scheme is a sheaf. -/
theorem isSheaf_structureRingPresheaf (X : Scheme.{u}) :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (ringPresheaf X.presheaf) :=
  Presheaf.isSheaf_comp_of_isSheaf _ _ _ X.sheaf.property

/-- The monoidal structure on the sheaves of modules over a scheme. -/
@[instance_reducible]
noncomputable def schemeMonoidalCategory (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  monoidalCategory X.presheaf (isSheaf_structureRingPresheaf X)

end Scheme

end DCAG.SheafInternalHom

end
