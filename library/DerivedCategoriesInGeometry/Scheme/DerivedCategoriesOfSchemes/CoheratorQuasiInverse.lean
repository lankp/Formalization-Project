/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/CoheratorQuasiInverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FlatPushforward
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# The derived adjunction of the coherator

Let `X` be a scheme and `Q_X` the coherator, the right adjoint of the inclusion
`QCoh(𝒪_X) ⥤ Mod(𝒪_X)` ([Stacks, Tag 077P]).  A total right derived functor `RQ_X` of `Q_X` is right
adjoint to the functor `D(QCoh(𝒪_X)) ⥤ D(𝒪_X)` induced by the inclusion ([Stacks, Tag 09T5]).

`RQ_X` is quasi-inverse to `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` if `X` is quasi-compact and quasi-separated
and the right derived functors of pushforward from an affine open, on quasi-coherent and on all
modules, agree ([Stacks, Tag 09T6]).  This condition on `X` is defined here.

## Main definitions

* `DCAG.DerivedQCoh.modulesPushforward` and `DCAG.DerivedQCoh.modulesCoherator`: pushforward and
  coherator on the category `SheafOfModules X.ringCatSheaf`.
* `DCAG.DerivedQCoh.derivedFunctorOfExactIsoMapDerivedCategory`: the two constructions of the
  functor of derived categories of an exact functor agree.
* `DCAG.DerivedQCoh.IsPushforwardCompatible`: the condition that the two right derived functors of
  `j_*` agree, for a morphism `j`.
* `DCAG.DerivedQCoh.IsAffineOpenPushforwardCompatible`: the same for the inclusions of the affine
  opens of a scheme.
* `DCAG.DerivedQCoh.derivedCoheratorAdjunction`: the adjunction of `D(QCoh(𝒪_X)) ⥤ D(𝒪_X)` and
  `RQ_X`.

## Implementation notes

The categories `X.Modules` and `SheafOfModules X.ringCatSheaf` are definitionally equal, but
instances are found for each separately.  The derived categories are instance arguments, so that the
results hold in every model.

## References

* [Stacks Project, Tag 09T6](https://stacks.math.columbia.edu/tag/09T6)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
* [Stacks Project, Tag 077P](https://stacks.math.columbia.edu/tag/077P)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] SheafOfModules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe w v u

namespace DCAG.DerivedQCoh

/-! ### Pushforward and coherator -/

/-- Pushforward of modules along a morphism of schemes, on the categories
`SheafOfModules X.ringCatSheaf`. -/
def modulesPushforward {X Y : Scheme.{u}} (f : X ⟶ Y) :
    SheafOfModules.{u} X.ringCatSheaf ⥤ SheafOfModules.{u} Y.ringCatSheaf :=
  Scheme.Modules.pushforward f

/-- Pushforward of modules is additive. -/
instance modulesPushforward_additive {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (modulesPushforward f).Additive :=
  inferInstanceAs ((Scheme.Modules.pushforward f).Additive)

/-- The coherator `Mod(𝒪_X) ⥤ QCoh(𝒪_X)`, the right adjoint of the inclusion ([Stacks, Tag 077P]),
on the category `SheafOfModules X.ringCatSheaf`. -/
def modulesCoherator (X : Scheme.{u}) :
    SheafOfModules.{u} X.ringCatSheaf ⥤
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  coherator X

/-- The coherator is additive. -/
instance modulesCoherator_additive (X : Scheme.{u}) : (modulesCoherator X).Additive :=
  inferInstanceAs ((coherator X).Additive)

/-- **The coherator is right adjoint to the inclusion `QCoh(𝒪_X) ⥤ Mod(𝒪_X)`** ([Stacks, Tag
077P]). -/
def modulesCoheratorAdjunction (X : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι ⊣ modulesCoherator X :=
  coheratorAdjunction X

/-! ### The functor of derived categories of an exact functor -/

section Bridge

variable (A : Type u) [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  [CategoryWithHomology A]

/-- For the localization `DerivedCategory.Q` of the cochain complexes, the induced functor on the
homotopy category is isomorphic to `DerivedCategory.Qh`. -/
def homotopyLocalizationQIso :
    DCAG.DerivedModel.homotopyLocalization (DerivedCategory.Q (C := A)) ≅
      DerivedCategory.Qh (C := A) := by
  letI : Localization.Lifting (DerivedCategory.Q (C := A))
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) (DerivedCategory.Q (C := A))
      (Localization.uniq (DerivedCategory.Q (C := A)) (DerivedCategory.Q (C := A))
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor :=
    ⟨Localization.compUniqFunctor _ _ _⟩
  letI : Localization.Lifting (DerivedCategory.Q (C := A))
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) (DerivedCategory.Q (C := A))
      (𝟭 (DerivedCategory A)) := ⟨Functor.rightUnitor _⟩
  have hU : (Localization.uniq (DerivedCategory.Q (C := A)) (DerivedCategory.Q (C := A))
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor ≅ 𝟭 _ :=
    Localization.liftNatIso (DerivedCategory.Q (C := A))
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) (DerivedCategory.Q (C := A))
      (DerivedCategory.Q (C := A)) _ _ (Iso.refl _)
  exact Functor.isoWhiskerLeft (DerivedCategory.Qh (C := A)) hU ≪≫ Functor.rightUnitor _

variable {A} {B : Type u} [Category.{v} B] [Abelian B] [HasDerivedCategory.{w} B]
  [CategoryWithHomology B] (G : B ⥤ A) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]

/-- For an exact functor `G` and the localizations `DerivedCategory.Q`, the functor
`derivedFunctorOfExact G` is isomorphic to `G.mapDerivedCategory`. -/
def derivedFunctorOfExactIsoMapDerivedCategory :
    DCAG.DerivedModel.derivedFunctorOfExact G (DerivedCategory.Q (C := A))
      (DerivedCategory.Q (C := B)) ≅ G.mapDerivedCategory := by
  letI : Localization.Lifting (DerivedCategory.Qh (C := B))
      (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))
      (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh (C := A))
      (DCAG.DerivedModel.derivedFunctorOfExact G (DerivedCategory.Q (C := A))
        (DerivedCategory.Q (C := B))) :=
    ⟨Functor.isoWhiskerRight (homotopyLocalizationQIso B).symm _ ≪≫
      DCAG.DerivedModel.derivedFunctorOfExactFac G _ _ ≪≫
      Functor.isoWhiskerLeft _ (homotopyLocalizationQIso A)⟩
  letI : Localization.Lifting (DerivedCategory.Qh (C := B))
      (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))
      (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh (C := A))
      G.mapDerivedCategory := ⟨G.mapDerivedCategoryFactorsh⟩
  exact Localization.liftNatIso (DerivedCategory.Qh (C := B))
    (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))
    (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh (C := A))
    (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh (C := A))
    (DCAG.DerivedModel.derivedFunctorOfExact G (DerivedCategory.Q (C := A))
      (DerivedCategory.Q (C := B))) G.mapDerivedCategory (Iso.refl _)

end Bridge

/-! ### Compatibility of the derived pushforwards -/

/-- **Compatibility of the two derived direct images of `j : U ⟶ X`** ([Stacks, Tag 09T6]): the
functors `j_*` on quasi-coherent modules and on all modules have right derived functors `Φ` and
`Rj_*` for which the square

```
D(QCoh(𝒪_U)) ----> D(𝒪_U)
     | Φ              | Rj_*
     v                v
D(QCoh(𝒪_X)) ----> D(𝒪_X)
```

commutes.  Its horizontal functors are the comparison functors `D(QCoh) ⥤ D_QCoh` followed by the
inclusions of `D_QCoh`. -/
def IsPushforwardCompatible {U X : Scheme.{u}} (j : U ⟶ X) [QuasiCompact j] [QuasiSeparated j]
    [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
    [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory]
    [HasDerivedCategory.{w} (SheafOfModules.{u} U.ringCatSheaf)]
    [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent U.ringCatSheaf).FullSubcategory] :
    Prop :=
  ∃ (Rj : DerivedCategory (SheafOfModules.{u} U.ringCatSheaf) ⥤
      DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (ηj : (modulesPushforward j).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := SheafOfModules.{u} X.ringCatSheaf) ⟶
      DerivedCategory.Q (C := SheafOfModules.{u} U.ringCatSheaf) ⋙ Rj)
    (Φ : DerivedCategory (SheafOfModules.isQuasicoherent U.ringCatSheaf).FullSubcategory ⥤
      DerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory)
    (ηΦ : (quasicoherentPushforward j).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q
          (C := (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory) ⟶
      DerivedCategory.Q
          (C := (SheafOfModules.isQuasicoherent U.ringCatSheaf).FullSubcategory) ⋙ Φ),
    Rj.IsRightDerivedFunctor ηj
        (HomologicalComplex.quasiIso (SheafOfModules.{u} U.ringCatSheaf) (ComplexShape.up ℤ)) ∧
      Φ.IsRightDerivedFunctor ηΦ
        (HomologicalComplex.quasiIso
          (SheafOfModules.isQuasicoherent U.ringCatSheaf).FullSubcategory (ComplexShape.up ℤ)) ∧
      Nonempty (Φ ⋙ derivedQuasicoherentComparison.{w} X ⋙
          (DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ≅
        derivedQuasicoherentComparison.{w} U ⋙
          (DerivedCategoryB.derivedCategoryB
            (SheafOfModules.isQuasicoherent U.ringCatSheaf)).ι ⋙ Rj)

/-- **Compatibility of derived direct images from the affine opens of `X`** ([Stacks, Tag 09T6]):
pushforward from every affine open of `X` satisfies `IsPushforwardCompatible`. -/
def IsAffineOpenPushforwardCompatible (X : Scheme.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
    [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory] :
    Prop :=
  ∀ (U : X.Opens), IsAffineOpen U →
    ∀ [QuasiCompact U.ι] [QuasiSeparated U.ι]
      [HasDerivedCategory.{w} (SheafOfModules.{u} U.toScheme.ringCatSheaf)]
      [HasDerivedCategory.{w}
        (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).FullSubcategory],
      IsPushforwardCompatible.{w} U.ι

/-! ### The derived adjunction -/

section Adjunction

variable (X : Scheme.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory]
  (RQ : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf) ⥤
    DerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory)
  (RQUnit : (modulesCoherator X).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q
        (C := (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory) ⟶
    DerivedCategory.Q (C := SheafOfModules.{u} X.ringCatSheaf) ⋙ RQ)
  [RQ.IsRightDerivedFunctor RQUnit
    (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))]

/-- **A total right derived functor of the coherator is right adjoint to the functor
`D(QCoh(𝒪_X)) ⥤ D(𝒪_X)` induced by the inclusion** ([Stacks, Tag 09T5]). -/
def derivedCoheratorAdjunction :
    DCAG.DerivedModel.derivedFunctorOfExact
        (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι
        (DerivedCategory.Q (C := SheafOfModules.{u} X.ringCatSheaf))
        (DerivedCategory.Q
          (C := (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory)) ⊣ RQ :=
  DCAG.DerivedModel.adjunctionOfExact
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι
    (DerivedCategory.Q (C := SheafOfModules.{u} X.ringCatSheaf))
    (DerivedCategory.Q
      (C := (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory))
    (modulesCoheratorAdjunction X) RQ RQUnit

end Adjunction

end DCAG.DerivedQCoh

end
