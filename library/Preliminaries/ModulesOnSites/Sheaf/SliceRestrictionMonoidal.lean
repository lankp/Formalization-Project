/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SliceRestrictionMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrict
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import Preliminaries.SheavesOfModules.GradedSectionRing.Preadditive

/-!
# Restriction of sheaves of modules to a slice is a monoidal functor

Let `U` be an object of a ringed site.

## Main definitions

* `DCAG.SheafOfModules.SliceRestriction.sliceSheafifyIso`: sheafification commutes with restriction
  to the slice over `U`.
* `DCAG.SheafOfModules.SliceRestriction.overFunctorMonoidal`: restriction to the slice is a monoidal
  functor, for the monoidal structure whose tensor product is the tensor product sheaf.

## References

* [The Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [The Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [The Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [The Stacks Project, Tag 00XB](https://stacks.math.columbia.edu/tag/00XB) — the localized site
  `C/U`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Localization
open DCAG (ringPresheaf)

universe v u w

namespace DCAG.SheafOfModules.SliceRestriction

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})
  (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))
  (U : C)

/-- The structure presheaf restricted to the slice site over `U`. -/
abbrev sliceRingPresheaf : (Over U)ᵒᵖ ⥤ CommRingCat.{w} := (Over.forget U).op ⋙ 𝒪

/-- The restriction of presheaves of modules to the slice over `U`. -/
noncomputable abbrev sliceFunctor :
    PresheafOfModules.{w} (ringPresheaf 𝒪) ⥤
      PresheafOfModules.{w} (ringPresheaf
        (sliceRingPresheaf 𝒪 U)) :=
  PresheafOfModules.pushforward₀OfCommRingCat.{w} (Over.forget U) 𝒪

include h𝒪

/-- The restriction of the structure presheaf to the slice site is a sheaf for the induced
topology. -/
theorem isSheaf_sliceRingPresheaf :
    Presheaf.IsSheaf (J.over U)
      (ringPresheaf (sliceRingPresheaf 𝒪 U)) :=
  ((DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).over U).property

/-- The structure sheaf of the slice site. -/
noncomputable abbrev sliceStructureSheaf : Sheaf (J.over U) RingCat.{w} :=
  DCAG.SheafOfModules.TensorSheafification.structureSheaf (sliceRingPresheaf 𝒪 U)
    (isSheaf_sliceRingPresheaf 𝒪 h𝒪 U)

/-- Restriction of sheaves of modules to the slice site over `U`. -/
noncomputable abbrev overFunctor :
    SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) ⥤
      SheafOfModules.{w} (sliceStructureSheaf 𝒪 h𝒪 U) :=
  SheafOfModules.overFunctor.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) U

section Sheafify

variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]

/-- Sheafification of presheaves of modules on the slice site. -/
noncomputable abbrev sliceSheafify :
    PresheafOfModules.{w} (ringPresheaf
      (sliceRingPresheaf 𝒪 U)) ⥤
      SheafOfModules.{w} (sliceStructureSheaf 𝒪 h𝒪 U) :=
  DCAG.SheafOfModules.sheafifyFunctor (sliceRingPresheaf 𝒪 U)
    (isSheaf_sliceRingPresheaf 𝒪 h𝒪 U)

/-- The sheafification unit of `P`, restricted to the slice site over `U`, read as a morphism
into the underlying presheaf of modules of the restriction of `P^#`. -/
noncomputable def sliceUnit (P : PresheafOfModules.{w}
  (ringPresheaf 𝒪)) :
    (sliceFunctor 𝒪 U).obj P ⟶
      (SheafOfModules.forget (sliceStructureSheaf 𝒪 h𝒪 U) ⋙
          PresheafOfModules.restrictScalars (𝟙 (sliceStructureSheaf 𝒪 h𝒪 U).obj)).obj
        ((overFunctor 𝒪 h𝒪 U).obj ((sheafifyFunctor 𝒪 h𝒪).obj P)) :=
  (sliceFunctor 𝒪 U).map (DCAG.SheafOfModules.TensorSheafification.toSheafify 𝒪 h𝒪 P)

/-- `sliceUnit` is natural in `P`. -/
noncomputable def sliceUnitNatTrans :
    sliceFunctor 𝒪 U ⟶
      (sheafifyFunctor 𝒪 h𝒪 ⋙ overFunctor 𝒪 h𝒪 U) ⋙
        (SheafOfModules.forget (sliceStructureSheaf 𝒪 h𝒪 U) ⋙
          PresheafOfModules.restrictScalars (𝟙 (sliceStructureSheaf 𝒪 h𝒪 U).obj)) where
  app P := sliceUnit 𝒪 h𝒪 U P
  naturality P Q g :=
    ((sliceFunctor 𝒪 U).map_comp g (DCAG.SheafOfModules.TensorSheafification.toSheafify 𝒪 h𝒪
      Q)).symm.trans
      (((sliceFunctor 𝒪 U).congr_map
        ((DCAG.SheafOfModules.TensorSheafification.sheafifyAdjunction 𝒪 h𝒪).unit.naturality
          g)).trans
          ((sliceFunctor 𝒪 U).map_comp (DCAG.SheafOfModules.TensorSheafification.toSheafify 𝒪 h𝒪
            P) _))

/-- The comparison morphism: the sheafification on the slice site of the restriction of `P`
maps to the restriction of the sheafification of `P`. -/
noncomputable def sliceComparison :
    sliceFunctor 𝒪 U ⋙ sliceSheafify 𝒪 h𝒪 U ⟶
      sheafifyFunctor 𝒪 h𝒪 ⋙ overFunctor 𝒪 h𝒪 U :=
  Functor.whiskerRight (sliceUnitNatTrans 𝒪 h𝒪 U) (sliceSheafify 𝒪 h𝒪 U) ≫
    Functor.whiskerLeft (sheafifyFunctor 𝒪 h𝒪 ⋙ overFunctor 𝒪 h𝒪 U)
      (DCAG.SheafOfModules.TensorSheafification.sheafifyAdjunction (sliceRingPresheaf 𝒪 U)
        (isSheaf_sliceRingPresheaf 𝒪 h𝒪 U)).counit

/-- The component of `sliceComparison` at `P` is the morphism adjoint to the restricted
sheafification unit. -/
theorem sliceComparison_app (P : PresheafOfModules.{w}
  (ringPresheaf 𝒪)) :
    (sliceComparison 𝒪 h𝒪 U).app P =
      (PresheafOfModules.sheafificationHomEquiv
        (𝟙 (sliceStructureSheaf 𝒪 h𝒪 U).obj)).symm (sliceUnit 𝒪 h𝒪 U P) := by
  have key : (sliceComparison 𝒪 h𝒪 U).app P =
      ((PresheafOfModules.sheafificationAdjunction
          (𝟙 (sliceStructureSheaf 𝒪 h𝒪 U).obj)).homEquiv ((sliceFunctor 𝒪 U).obj P)
        ((overFunctor 𝒪 h𝒪 U).obj ((sheafifyFunctor 𝒪 h𝒪).obj P))).symm
          (sliceUnit 𝒪 h𝒪 U P) := rfl
  have he : (PresheafOfModules.sheafificationAdjunction
        (𝟙 (sliceStructureSheaf 𝒪 h𝒪 U).obj)).homEquiv ((sliceFunctor 𝒪 U).obj P)
      ((overFunctor 𝒪 h𝒪 U).obj ((sheafifyFunctor 𝒪 h𝒪).obj P)) =
      PresheafOfModules.sheafificationHomEquiv (𝟙 (sliceStructureSheaf 𝒪 h𝒪 U).obj) :=
    Equiv.coe_fn_injective rfl
  rw [key, he]

omit [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] in
/-- The restricted sheafification unit is locally injective: `Over.forget U` is cocontinuous,
so local injectivity restricts to the slice site. -/
theorem isLocallyInjective_sliceUnit
    (P : PresheafOfModules.{w} (ringPresheaf 𝒪))
      :
    Presheaf.IsLocallyInjective (J.over U)
      ((PresheafOfModules.toPresheaf
        (ringPresheaf (sliceRingPresheaf 𝒪
          U))).map
          (sliceUnit 𝒪 h𝒪 U P)) :=
  have : Presheaf.IsLocallyInjective J ((PresheafOfModules.toPresheaf _).map
      (DCAG.SheafOfModules.TensorSheafification.toSheafify 𝒪 h𝒪 P)) :=
    PresheafOfModules.isLocallyInjective_sheafificationAdjunction_unit_app
    (𝟙 (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj) P
  Presheaf.isLocallyInjective_whisker (J.over U) J (Over.forget U)
    ((PresheafOfModules.toPresheaf _).map
      (DCAG.SheafOfModules.TensorSheafification.toSheafify 𝒪 h𝒪 P))

omit [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] in
/-- The restricted sheafification unit is locally surjective. -/
theorem isLocallySurjective_sliceUnit
    (P : PresheafOfModules.{w} (ringPresheaf 𝒪))
      :
    Presheaf.IsLocallySurjective (J.over U)
      ((PresheafOfModules.toPresheaf
        (ringPresheaf (sliceRingPresheaf 𝒪
          U))).map
          (sliceUnit 𝒪 h𝒪 U P)) :=
  have : Presheaf.IsLocallySurjective J ((PresheafOfModules.toPresheaf _).map
      (DCAG.SheafOfModules.TensorSheafification.toSheafify 𝒪 h𝒪 P)) :=
    PresheafOfModules.isLocallySurjective_sheafificationAdjunction_unit_app
    (𝟙 (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪).obj) P
  Presheaf.isLocallySurjective_whisker (J.over U) J (Over.forget U)
    ((PresheafOfModules.toPresheaf _).map
      (DCAG.SheafOfModules.TensorSheafification.toSheafify 𝒪 h𝒪 P))

/-- The component of `sliceComparison` at each presheaf of modules is an isomorphism. -/
instance isIso_sliceComparison_app
    (P : PresheafOfModules.{w} (ringPresheaf 𝒪))
      :
    IsIso ((sliceComparison 𝒪 h𝒪 U).app P) := by
  rw [sliceComparison_app]
  exact DCAG.TensorCoherence.isIso_sheafificationHomEquiv_symm
    (𝟙 (sliceStructureSheaf 𝒪 h𝒪 U).obj) _
    (isLocallyInjective_sliceUnit 𝒪 h𝒪 U P) (isLocallySurjective_sliceUnit 𝒪 h𝒪 U P)

/-- The comparison morphism `sliceComparison` is a natural isomorphism. -/
instance isIso_sliceComparison : IsIso (sliceComparison 𝒪 h𝒪 U) :=
  NatIso.isIso_of_isIso_app _

/-- Sheafification commutes with restriction to a slice. -/
noncomputable def sliceSheafifyIso :
    sheafifyFunctor 𝒪 h𝒪 ⋙ overFunctor 𝒪 h𝒪 U ≅
      sliceFunctor 𝒪 U ⋙ sliceSheafify 𝒪 h𝒪 U :=
  (asIso (sliceComparison 𝒪 h𝒪 U)).symm

section Monoidal

attribute [local instance] DCAG.SheafOfModules.monoidalCategory

/-- The restriction of presheaves of modules to the slice followed by sheafification is a monoidal
functor. -/
@[instance_reducible]
noncomputable def sliceCompSheafifyMonoidal :
    (sliceFunctor 𝒪 U ⋙ sliceSheafify 𝒪 h𝒪 U).Monoidal :=
  letI := DCAG.SheafOfModules.instMonoidalSheafifyFunctor (sliceRingPresheaf 𝒪 U)
    (isSheaf_sliceRingPresheaf 𝒪 h𝒪 U)
  inferInstance

/-- Restriction of sheaves of modules to the slice site lifts the presheaf-level restriction
followed by sheafification, along sheafification. -/
noncomputable instance lifting :
    Localization.Lifting (sheafifyFunctor 𝒪 h𝒪) (localIso (J := J) 𝒪)
      (sliceFunctor 𝒪 U ⋙ sliceSheafify 𝒪 h𝒪 U) (overFunctor 𝒪 h𝒪 U) :=
  ⟨sliceSheafifyIso 𝒪 h𝒪 U⟩

/-- Restriction of sheaves of modules to a slice site is a monoidal functor, for the localized
monoidal structure on each side. -/
@[instance_reducible]
noncomputable def overFunctorMonoidalLocalized : (overFunctor 𝒪 h𝒪 U).Monoidal :=
  letI := DCAG.SheafOfModules.instMonoidalSheafifyFunctor 𝒪 h𝒪
  letI := sliceCompSheafifyMonoidal 𝒪 h𝒪 U
  Localization.Monoidal.functorMonoidalOfComp (sheafifyFunctor 𝒪 h𝒪) (localIso (J := J) 𝒪)
    (overFunctor 𝒪 h𝒪 U) (sliceFunctor 𝒪 U ⋙ sliceSheafify 𝒪 h𝒪 U)

/-- The localized monoidal structure lives on this type synonym for sheaves of modules. -/
abbrev localizedSrc : Type _ :=
  LocalizedMonoidal (L := sheafifyFunctor 𝒪 h𝒪) (W := localIso (J := J) 𝒪)
    (sheafifyUnitIso 𝒪 h𝒪)

/-- The localized monoidal structure on sheaves of modules on the slice site. -/
abbrev localizedTgt : Type _ :=
  LocalizedMonoidal (L := sliceSheafify 𝒪 h𝒪 U)
    (W := localIso (J := J.over U) (sliceRingPresheaf 𝒪 U))
    (sheafifyUnitIso (sliceRingPresheaf 𝒪 U) (isSheaf_sliceRingPresheaf 𝒪 h𝒪 U))

/-- The restriction functor between the localized monoidal categories. -/
noncomputable abbrev overFunctorLocalized :
    localizedSrc 𝒪 h𝒪 ⥤ localizedTgt 𝒪 h𝒪 U :=
  overFunctor 𝒪 h𝒪 U

/-- The restriction to the slice is a monoidal functor between the localized monoidal categories. -/
@[instance_reducible]
noncomputable def overFunctorLocalizedMonoidal :
    (overFunctorLocalized 𝒪 h𝒪 U).Monoidal :=
  overFunctorMonoidalLocalized 𝒪 h𝒪 U

end Monoidal

section Strict

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalCategory

/-- The identity functor from the localized monoidal category to sheaves of modules. -/
noncomputable def fromLocalizedMonoidal :
    localizedSrc 𝒪 h𝒪 ⥤ SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) :=
  𝟭 _

/-- `Strict.toLocalizedMonoidal` and `fromLocalizedMonoidal` are an equivalence: both are the
identity functor. -/
noncomputable def localizedEquivalence :
    SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪) ≌
      localizedSrc 𝒪 h𝒪 where
  functor := DCAG.SheafOfModules.Strict.toLocalizedMonoidal 𝒪 h𝒪
  inverse := fromLocalizedMonoidal 𝒪 h𝒪
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The identity functor to the localized monoidal category is monoidal. -/
@[instance_reducible]
noncomputable def toLocalizedMonoidalMonoidal :
    (DCAG.SheafOfModules.Strict.toLocalizedMonoidal 𝒪 h𝒪).Monoidal :=
  letI := DCAG.SheafOfModules.Strict.monoidalCategoryStruct 𝒪 h𝒪
  (CategoryTheory.Monoidal.fromInducedCoreMonoidal
    (DCAG.SheafOfModules.Strict.toLocalizedMonoidal 𝒪 h𝒪)
    (DCAG.SheafOfModules.Strict.inducingFunctorData 𝒪 h𝒪)).toMonoidal

/-- The identity functor from the localized monoidal category is monoidal. -/
@[instance_reducible]
noncomputable def fromLocalizedMonoidalMonoidal :
    (fromLocalizedMonoidal 𝒪 h𝒪).Monoidal :=
  @CategoryTheory.Equivalence.inverseMonoidal _ _ _ _ _ _ (localizedEquivalence 𝒪 h𝒪)
    (toLocalizedMonoidalMonoidal 𝒪 h𝒪)

/-- The restriction of sheaves of modules to a slice is a monoidal functor, for the monoidal
structure whose tensor product is the tensor product sheaf. -/
@[instance_reducible]
noncomputable def overFunctorMonoidal : (overFunctor 𝒪 h𝒪 U).Monoidal :=
  letI := overFunctorLocalizedMonoidal 𝒪 h𝒪 U
  letI := toLocalizedMonoidalMonoidal 𝒪 h𝒪
  letI := fromLocalizedMonoidalMonoidal (sliceRingPresheaf 𝒪 U)
    (isSheaf_sliceRingPresheaf 𝒪 h𝒪 U)
  inferInstanceAs ((DCAG.SheafOfModules.Strict.toLocalizedMonoidal 𝒪 h𝒪 ⋙
    overFunctorLocalized 𝒪 h𝒪 U ⋙
      fromLocalizedMonoidal (sliceRingPresheaf 𝒪 U)
        (isSheaf_sliceRingPresheaf 𝒪 h𝒪 U)).Monoidal)

end Strict

/-- The monoidal functor `overFunctorMonoidal` between the strict monoidal structures. -/
@[instance_reducible]
noncomputable def overFunctorStrictMonoidal :
    letI := DCAG.SheafOfModules.Strict.monoidalCategory 𝒪 h𝒪
    letI := DCAG.SheafOfModules.Strict.monoidalCategory (sliceRingPresheaf 𝒪 U)
      (isSheaf_sliceRingPresheaf 𝒪 h𝒪 U)
    (overFunctor 𝒪 h𝒪 U).Monoidal :=
  overFunctorMonoidal 𝒪 h𝒪 U

end Sheafify

end DCAG.SheafOfModules.SliceRestriction

end
