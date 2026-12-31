/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionTensorFormula/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.SheafInternalHom.Basic
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# The tensor product of sheaves of modules on sections

## Main definitions

* `DCAG.SectionTensorFormula.sheafifyIsoTensorObj`: the isomorphism between the sheafification
  `DCAG.SheafOfModules.TensorSheafification.sheafify` of the sectionwise tensor product `F.val ⊗
  G.val` and the monoidal product `F ⊗ G` of `DCAG.SheafInternalHom.monoidalCategory`.
* `DCAG.SectionTensorFormula.toTensorSection`: the comparison morphism from the sectionwise tensor
  product of the underlying presheaves of `F` and `G` to the underlying presheaf of `F ⊗ G`: the
  sheafification unit followed by `sheafifyIsoTensorObj`.

## Main results

* `DCAG.SectionTensorFormula.isLocallySurjective_toSheafify_tensor`: the sheafification unit of the
  sectionwise tensor product is locally surjective.
* `DCAG.SectionTensorFormula.isLocallyInjective_toSheafify_tensor`: the sheafification unit of the
  sectionwise tensor product is locally injective.

## References

* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TopologicalSpace Opposite DCAG.SheafOfModules.TensorSheafification

universe w v u

namespace DCAG.SectionTensorFormula

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-! ### The identification of the localized tensor product -/

section Identification

variable (F G : SheafOfModules.{w} (structureSheaf 𝒪 h𝒪))

/-- The isomorphism between the sheafification `DCAG.SheafOfModules.TensorSheafification.sheafify`
of the sectionwise tensor product `F.val ⊗ G.val` and the monoidal product `F ⊗ G` of
`DCAG.SheafInternalHom.monoidalCategory`. -/
def sheafifyIsoTensorObj :
    (sheafify 𝒪 h𝒪).obj (F.val ⊗ G.val) ≅
      @MonoidalCategoryStruct.tensorObj _ _
        (DCAG.SheafInternalHom.monoidalCategory 𝒪 h𝒪).toMonoidalCategoryStruct F G :=
  (Functor.Monoidal.μIso (sheafify 𝒪 h𝒪) F.val G.val).symm ≪≫
    @tensorIso _ _ (DCAG.SheafInternalHom.monoidalCategory 𝒪 h𝒪) _ _ _ _
      ((DCAG.SheafInternalHom.sheafifyCounitIso 𝒪 h𝒪).app F)
      ((DCAG.SheafInternalHom.sheafifyCounitIso 𝒪 h𝒪).app G)

/-! ### The comparison on sections -/

/-- The comparison morphism from the sectionwise tensor product of the underlying presheaves of `F`
and `G` to the underlying presheaf of `F ⊗ G`: the sheafification unit followed by
`sheafifyIsoTensorObj`. -/
def toTensorSection : F.val ⊗ G.val ⟶ (F ⊗ G).val :=
  toSheafify 𝒪 h𝒪 (F.val ⊗ G.val) ≫ (sheafifyIsoTensorObj 𝒪 h𝒪 F G).hom.val

/-! ### Local bijectivity of the sheafification unit -/

/-- The sheafification unit of the sectionwise tensor product is locally surjective. -/
instance isLocallySurjective_toSheafify_tensor :
    PresheafOfModules.IsLocallySurjective J (toSheafify 𝒪 h𝒪 (F.val ⊗ G.val)) :=
  inferInstanceAs (PresheafOfModules.IsLocallySurjective J
    (PresheafOfModules.toSheafify (𝟙 (structureSheaf 𝒪 h𝒪).obj)
      (CategoryTheory.toSheafify J (F.val ⊗ G.val).presheaf)))

/-- The sheafification unit of the sectionwise tensor product is locally injective. -/
instance isLocallyInjective_toSheafify_tensor :
    PresheafOfModules.IsLocallyInjective J (toSheafify 𝒪 h𝒪 (F.val ⊗ G.val)) :=
  inferInstanceAs (PresheafOfModules.IsLocallyInjective J
    (PresheafOfModules.toSheafify (𝟙 (structureSheaf 𝒪 h𝒪).obj)
      (CategoryTheory.toSheafify J (F.val ⊗ G.val).presheaf)))

end Identification

end DCAG.SectionTensorFormula

end
