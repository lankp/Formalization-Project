/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/CoheratorQuasiInverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.FlatPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherent.WeakSerre.DerivedComparison
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived coherator as quasi-inverse of the comparison functor

Let `X` be a scheme. The inclusion `ι : QCoh(𝒪_X) ⥤ Mod(𝒪_X)` of the quasi-coherent modules is
exact and has a right adjoint, the coherator `Q_X` ([Stacks, Tag 077P]); write `RQ_X` for a total
right derived functor of `Q_X`. [Stacks, Tag 06VT] provides the comparison functor
`i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)`. This file proves the *second* clause of
[Stacks, Tag 09T6]: **once `i_X` is known to be an equivalence, its quasi-inverse is `RQ_X`**,
restricted to the complexes with quasi-coherent cohomology — and this for an arbitrary scheme and
an arbitrary right-derived model of `Q_X`.

The argument is the formal one. The adjunction `ι ⊣ Q_X` derives to an adjunction between the
functor of derived categories induced by the exact `ι` and the derived functor `RQ_X`
([Stacks, Tag 09T5], available at arbitrary chosen models as
`DCAG.DerivedModel.adjunctionOfExact`). Composing `i_X` with the inclusion
`J : D_QCoh(𝒪_X) ⥤ D(𝒪_X)` recovers that induced functor, so restricting the derived adjunction
along the fully faithful `J` exhibits `J ⋙ RQ_X` as a right adjoint of `i_X`. A right adjoint is
unique up to a unique natural isomorphism, and the inverse of an equivalence is one of its right
adjoints.

## Main definitions

* `DCAG.DerivedQCoh.AffineOpenPushforwardCompatible` — the *hypothesis* of
  [Stacks, Tag 09T6]: for every affine open `U ⊆ X` the right derived functor `Φ` of
  `j_* : QCoh(𝒪_U) ⥤ QCoh(𝒪_X)` fits into the source's commutative square
  `i_X ∘ Φ ≅ Rj_* ∘ i_U`.

## Main results

* `DCAG.DerivedQCoh.derivedFunctorOfExactIsoMapDerivedCategory` — the functor of derived
  categories induced by an exact functor at the chosen models of
  `DCAG.DerivedModel.derivedFunctorOfExact` agrees with Mathlib's
  `CategoryTheory.Functor.mapDerivedCategory` when the chosen localizations are
  `CategoryTheory.DerivedCategory.Q`.

## Implementation notes

**What is proved and what is not.** [Stacks, Tag 09T6] asserts, under
`DCAG.DerivedQCoh.AffineOpenPushforwardCompatible`, that `i_X` *is an equivalence* and that its
quasi-inverse *is* `RQ_X`. Only the second clause is established here, and it is established from
the equivalence rather than from the affine-open hypothesis: the first clause is the source's
induction on the number of affine opens needed to cover the support, and it is not carried out in
this file. Accordingly the tag on `DCAG.DerivedQCoh.derivedCoherator_isoInv` carries the
qualifier `"quasi-inverse clause, given the equivalence"`, and
`DCAG.DerivedQCoh.AffineOpenPushforwardCompatible` is recorded but **not** consumed: it is the
input of the clause that is missing, written out so that the missing clause has a statement.

The derived categories are instance arguments, as in
`Scheme/DerivedCategoriesOfSchemes/QuasiCoherent/WeakSerre/DerivedComparison.lean` and
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/FlatPushforward.lean`: the
standard model
puts the morphisms of `D(𝒪_X)` a universe above its objects, so no statement about `D(𝒪_X)` may
pin it. The chosen localization of the cochain complexes is `CategoryTheory.DerivedCategory.Q` at
those free instances, which is what `CategoryTheory.Functor.mapDerivedCategory` — and hence the
comparison functor of [Stacks, Tag 06VT] — is built from; the bridge
`DCAG.DerivedQCoh.derivedFunctorOfExactIsoMapDerivedCategory` is what connects that choice to
the arbitrary-model machinery of
`library/Preliminaries/Injectives/DerivedCategory/ArbitraryModel.lean`.

The commutative square of the hypothesis is stated after composing with the fully faithful
inclusions `J : D_QCoh ⥤ D`, i.e. as `Φ ⋙ i_X ⋙ J_X ≅ i_U ⋙ J_U ⋙ Rj_*` with
`Rj_* : D(𝒪_U) ⥤ D(𝒪_X)` on the ambient derived categories. This is the source's square: `J` is
fully faithful and `Rj_*` carries quasi-coherent cohomology to quasi-coherent cohomology for a
quasi-compact quasi-separated `j`, so a square over the ambient categories is the same datum as
one over the subcategories, and this spelling avoids having to choose the factorisation of `Rj_*`
through `D_QCoh(𝒪_X)` as part of the hypothesis.

`DCAG.DerivedQCoh.AffineOpenPushforwardCompatible` quantifies over the affine opens of `X` and
asserts the *existence* of the two derived functors together with their derivation units, rather
than naming a particular model: the source says "the right derived functor", and a right derived
functor is unique only up to canonical isomorphism. The derivation units are stated at the
cochain-complex level, matching [Stacks, Tag 08D8] in
`library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/FlatPushforward.lean`.

## References

* [Stacks Project, Tag 09T6](https://stacks.math.columbia.edu/tag/09T6)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 077P](https://stacks.math.columbia.edu/tag/077P)
* [Stacks Project, Tag 08D8](https://stacks.math.columbia.edu/tag/08D8)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
attribute [local instance] SheafOfModules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe w v u

namespace DCAG.DerivedQCoh

/-! ### Pushforward of modules in the `SheafOfModules` spelling -/

/-- Pushforward of all modules along a morphism of schemes, with domain and codomain spelled
`SheafOfModules.{u} X.ringCatSheaf` rather than `AlgebraicGeometry.Scheme.Modules X`.

The two spellings of the module category are definitionally equal but carry separately declared
`Category` instances, hence separately declared `HasDerivedCategory` instances; this ascription
moves pushforward to the spelling in which the comparison functor of [Stacks, Tag 06VT] is
stated, so that one derived category of modules serves both. This is the same device as
`AlgebraicGeometry.quasicoherentModulesι`. -/
def modulesPushforward {X Y : Scheme.{u}} (f : X ⟶ Y) :
    SheafOfModules.{u} X.ringCatSheaf ⥤ SheafOfModules.{u} Y.ringCatSheaf :=
  Scheme.Modules.pushforward f

/-- `DCAG.DerivedQCoh.modulesPushforward` is additive, being pushforward of all modules. -/
instance modulesPushforward_additive {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (modulesPushforward f).Additive :=
  inferInstanceAs ((Scheme.Modules.pushforward f).Additive)

/-- The coherator `Q_X : Mod(𝒪_X) ⥤ QCoh(𝒪_X)` of [Stacks, Tag 077P], with domain spelled
`SheafOfModules.{u} X.ringCatSheaf`, for the reason recorded at
`DCAG.DerivedQCoh.modulesPushforward`. -/
def modulesCoherator (X : Scheme.{u}) :
    SheafOfModules.{u} X.ringCatSheaf ⥤
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory :=
  coherator X

/-- `DCAG.DerivedQCoh.modulesCoherator` is additive, being a right adjoint of an additive
functor. -/
instance modulesCoherator_additive (X : Scheme.{u}) : (modulesCoherator X).Additive :=
  inferInstanceAs ((coherator X).Additive)

/-- **The coherator adjunction** of [Stacks, Tag 077P] in the `SheafOfModules` spelling: the
inclusion of the quasi-coherent modules is left adjoint to the coherator. -/
def modulesCoheratorAdjunction (X : Scheme.{u}) :
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι ⊣ modulesCoherator X :=
  coheratorAdjunction X

/-! ### The induced functor of chosen derived categories at the standard localization -/

section Bridge

variable (A : Type u) [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  [CategoryWithHomology A]

/-- At the chosen localization `CategoryTheory.DerivedCategory.Q`, the factorisation
`DCAG.DerivedModel.homotopyLocalization` of the cochain complexes through the homotopy category
is `CategoryTheory.DerivedCategory.Qh`.

By construction the factorisation is `Qh` followed by the comparison equivalence between the
standard model and the chosen one, and for the chosen model *equal* to the standard one that
comparison lifts the identity: both it and `𝟭` lift `Q` along `Q`, and a lift is unique up to a
unique natural isomorphism. -/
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

/-- **The arbitrary-model induced functor of an exact functor agrees with Mathlib's.** At the
chosen localizations `CategoryTheory.DerivedCategory.Q`, the functor
`DCAG.DerivedModel.derivedFunctorOfExact G` coincides with
`CategoryTheory.Functor.mapDerivedCategory`.

Both lift the degreewise functor followed by `Qh` along the localization `Qh` of the homotopy
category, the first by `DCAG.DerivedModel.derivedFunctorOfExactFac` composed with
`DCAG.DerivedQCoh.homotopyLocalizationQIso`, the second by
`CategoryTheory.Functor.mapDerivedCategoryFactorsh`, and a lift is unique up to a unique natural
isomorphism. -/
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

/-! ### The hypothesis of Stacks 09T6 -/

/-- **The hypothesis of [Stacks, Tag 09T6].** For every affine open `U ⊆ X` the right derived
functor `Φ : D(QCoh(𝒪_U)) ⥤ D(QCoh(𝒪_X))` of the left exact
`j_* : QCoh(𝒪_U) ⥤ QCoh(𝒪_X)` fits into the commutative diagram

```
D(QCoh(𝒪_U)) --i_U--> D_QCoh(𝒪_U)
     | Φ                  | Rj_*
     v                     v
D(QCoh(𝒪_X)) --i_X--> D_QCoh(𝒪_X)
```

where `i_U`, `i_X` are the comparison functors of [Stacks, Tag 06VT] and `Rj_*` is a total right
derived functor of pushforward of all modules along `j : U ⟶ X`.

Both derived functors are asserted to *exist*, each together with its derivation unit relative to
`CategoryTheory.DerivedCategory.Q`, rather than fixed: the source says "the right derived
functor", which is determined only up to canonical isomorphism. The square is stated after
composing with the fully faithful inclusions of `D_QCoh` into the ambient derived categories, so
that no factorisation of `Rj_*` through `D_QCoh(𝒪_X)` has to be chosen as part of the
hypothesis. -/
def AffineOpenPushforwardCompatible (X : Scheme.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
    [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory] :
    Prop :=
  ∀ (U : X.Opens), IsAffineOpen U →
    ∀ [QuasiCompact U.ι] [QuasiSeparated U.ι]
      [HasDerivedCategory.{w} (SheafOfModules.{u} U.toScheme.ringCatSheaf)]
      [HasDerivedCategory.{w}
        (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).FullSubcategory],
      ∃ (Rj : DerivedCategory (SheafOfModules.{u} U.toScheme.ringCatSheaf) ⥤
          DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
        (ηj : (modulesPushforward U.ι).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q (C := SheafOfModules.{u} X.ringCatSheaf) ⟶
          DerivedCategory.Q (C := SheafOfModules.{u} U.toScheme.ringCatSheaf) ⋙ Rj)
        (Φ : DerivedCategory
            (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).FullSubcategory ⥤
          DerivedCategory (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory)
        (ηΦ : (quasicoherentPushforward U.ι).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q
              (C := (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory) ⟶
          DerivedCategory.Q
              (C := (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).FullSubcategory) ⋙
            Φ),
        Rj.IsRightDerivedFunctor ηj
            (HomologicalComplex.quasiIso (SheafOfModules.{u} U.toScheme.ringCatSheaf)
              (ComplexShape.up ℤ)) ∧
          Φ.IsRightDerivedFunctor ηΦ
            (HomologicalComplex.quasiIso
              (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf).FullSubcategory
              (ComplexShape.up ℤ)) ∧
          Nonempty (Φ ⋙ derivedQuasicoherentComparison.{w} X ⋙
              (DerivedCategoryB.derivedCategoryB
                (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ≅
            derivedQuasicoherentComparison.{w} U.toScheme ⋙
              (DerivedCategoryB.derivedCategoryB
                (SheafOfModules.isQuasicoherent U.toScheme.ringCatSheaf)).ι ⋙ Rj)

/-! ### The quasi-inverse clause -/

section QuasiInverse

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

/-- The derived form of the coherator adjunction: the functor of chosen derived categories induced
by the exact inclusion `ι : QCoh(𝒪_X) ⥤ Mod(𝒪_X)` is left adjoint to any total right derived
functor of the coherator. This is [Stacks, Tag 09T5] for `ι ⊣ Q_X`. -/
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

end QuasiInverse

end DCAG.DerivedQCoh

end
