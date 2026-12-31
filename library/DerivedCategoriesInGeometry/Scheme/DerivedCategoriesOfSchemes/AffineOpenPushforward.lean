/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineOpenPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoheratorQuasiInverse
public import SchemeTheory.CohomologyOfSchemes.RelativeCechComplex.Affine

/-!
# Derived direct images of quasi-coherent modules along affine opens

Let `f : X ⟶ Y` be an affine morphism of schemes.  The functor induced by the exact functor
`f_* : QCoh(𝒪_X) ⥤ QCoh(𝒪_Y)` on derived categories agrees with `Rf_*` after the comparison functors
`D(QCoh) ⥤ D_QCoh` of [Stacks, Tag 06VT]; see [Stacks, Tag 08D7].  If `X` has affine diagonal, then
the inclusion `j` of every affine open is an affine morphism, so `X` satisfies the hypothesis of the
criterion for `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` to be an equivalence ([Stacks, Tag 09T6]): the right
derived functors of `j_*` on quasi-coherent and on all modules agree.  All statements are for
arbitrary models of the derived categories.

## Main definitions

* `DCAG.DerivedQCoh.derivedPushforwardCochainUnit`: the natural transformation
  `f_* ⋙ Q ⟶ Q ⋙ Rf_*` on cochain complexes.
* `DCAG.DerivedQCoh.comparisonPushforwardSquare`: the commuting square of `f_*` on `D(QCoh)` and
  `Rf_*`, after the inclusions `D_QCoh ⥤ D`.

## Main results

* `DCAG.DerivedQCoh.derivedPushforward_isRightDerivedFunctor`: `Rf_*` is a total right derived
  functor of `f_*` for the quasi-isomorphisms of cochain complexes.
* `DCAG.DerivedQCoh.isAffineOpenPushforwardCompatible_of_isAffineHom_diagonal`: this hypothesis
  holds for every scheme with affine diagonal.

## References

* [Stacks Project, Tag 09T6](https://stacks.math.columbia.edu/tag/09T6)
* [Stacks Project, Tag 08D7](https://stacks.math.columbia.edu/tag/08D7)
* [Stacks Project, Tag 08DB](https://stacks.math.columbia.edu/tag/08DB)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentDerived
open AlgebraicGeometry.AnyModel (derivedPushforward derivedPushforwardUnit)

universe w u

namespace DCAG.DerivedQCoh

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  [HasDerivedCategory.{w} (SheafOfModules.{u} Y.ringCatSheaf)]

/-! ### The derived direct image as a derived functor on cochain complexes -/

/-- The degreewise direct image followed by the localization `Q` inverts the quasi-isomorphisms
between K-injective complexes. -/
theorem invertsQuasiIsoOfIsKInjective_pushforward :
    DCAG.Injectives.KInjectiveResolution.InvertsQuasiIsoOfIsKInjective
      ((pushforwardSheafOfModules f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := SheafOfModules.{u} Y.ringCatSheaf)) :=
  fun s hK hL hs ↦
    Localization.inverts (DerivedCategory.Q (C := SheafOfModules.{u} Y.ringCatSheaf))
      (HomologicalComplex.quasiIso (SheafOfModules.{u} Y.ringCatSheaf) (ComplexShape.up ℤ)) _
      ((HomologicalComplex.mem_quasiIso_iff _).2
        (DCAG.Injectives.KInjectiveResolution.quasiIso_mapHomologicalComplex_map_of_isKInjective
          (pushforwardSheafOfModules f) s hK hL hs))

variable [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]

/-- The degreewise direct image `K(𝒪_X) ⥤ D(𝒪_Y)` restricted to cochain complexes is the degreewise
direct image of cochain complexes followed by `Q`. -/
def pushforwardQuotientIsoLeft :
    HomotopyCategory.quotient (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ) ⋙
        AnyModel.pushforwardToDerivedCategory.{w} f ≅
      (pushforwardSheafOfModules f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := SheafOfModules.{u} Y.ringCatSheaf) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      ((pushforwardSheafOfModules f).mapHomotopyCategoryFactors (ComplexShape.up ℤ))
      DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} Y.ringCatSheaf))

/-- The functor `Qh ⋙ Rf_*` restricted to cochain complexes is `Q ⋙ Rf_*`. -/
def pushforwardQuotientIsoRight :
    HomotopyCategory.quotient (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⋙ derivedPushforward.{w} f ≅
      DerivedCategory.Q (C := SheafOfModules.{u} X.ringCatSheaf) ⋙ derivedPushforward.{w} f :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} X.ringCatSheaf))
      (derivedPushforward.{w} f)

/-- **The comparison `f_*K ⟶ Rf_*K` on cochain complexes**, as a natural transformation
`f_* ⋙ Q ⟶ Q ⋙ Rf_*`. -/
def derivedPushforwardCochainUnit :
    (pushforwardSheafOfModules f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := SheafOfModules.{u} Y.ringCatSheaf) ⟶
      DerivedCategory.Q (C := SheafOfModules.{u} X.ringCatSheaf) ⋙ derivedPushforward.{w} f :=
  (pushforwardQuotientIsoLeft.{w} f).inv ≫
    Functor.whiskerLeft
      (HomotopyCategory.quotient (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ))
      (derivedPushforwardUnit.{w} f) ≫
    (pushforwardQuotientIsoRight.{w} f).hom

/-- The comparison `f_*K ⟶ Rf_*K` is invertible for every K-injective complex `K`. -/
theorem isIso_derivedPushforwardCochainUnit_app_of_isKInjective
    (K : CochainComplex (SheafOfModules.{u} X.ringCatSheaf) ℤ) (hK : K.IsKInjective) :
    IsIso ((derivedPushforwardCochainUnit.{w} f).app K) := by
  have := AnyModel.isIso_derivedPushforwardUnit_app_of_isKInjective.{w} f K hK
  dsimp only [derivedPushforwardCochainUnit, NatTrans.comp_app, Functor.whiskerLeft_app]
  infer_instance

/-- **The derived direct image is a total right derived functor of `f_*` on cochain complexes.** -/
instance derivedPushforward_isRightDerivedFunctor :
    (derivedPushforward.{w} f).IsRightDerivedFunctor (derivedPushforwardCochainUnit.{w} f)
      (HomologicalComplex.quasiIso (SheafOfModules.{u} X.ringCatSheaf) (ComplexShape.up ℤ)) :=
  (DCAG.Injectives.KInjectiveResolution.isRightDerivedFunctor_iff_isIso_app_of_isKInjective
      (DerivedCategory.Q (C := SheafOfModules.{u} X.ringCatSheaf)) _ _
      (invertsQuasiIsoOfIsKInjective_pushforward f)).2
    fun K hK ↦ isIso_derivedPushforwardCochainUnit_app_of_isKInjective.{w} f K hK

/-! ### The commuting square for an affine morphism -/

section Affine

variable [IsAffineHom f]

/-- **The comparison `f_* ⟶ Rf_*` is invertible on the image of `K(QCoh(𝒪_X))`** for an affine
morphism `f`; see [Stacks, Tag 0G9N]. -/
theorem isIso_whiskerLeft_derivedPushforwardUnit :
    IsIso (Functor.whiskerLeft
      ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomotopyCategory (ComplexShape.up ℤ))
      (derivedPushforwardUnit.{w} f)) := by
  have hcomp : ∀ L, IsIso ((Functor.whiskerLeft
      ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomotopyCategory
        (ComplexShape.up ℤ)) (derivedPushforwardUnit.{w} f)).app L) := by
    intro L
    obtain ⟨M, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
    exact (NatTrans.isIso_app_iff_of_iso (derivedPushforwardUnit.{w} f)
      (((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomotopyCategoryFactors
        (ComplexShape.up ℤ)).app M)).2
      (AnyModel.isIso_derivedPushforwardUnit_app_of_isAffineHom.{w} f
        (((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj M) (fun n ↦ (M.X n).2))
  exact NatIso.isIso_of_isIso_app _

variable [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory]
  [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory]

/-- **The functor induced by `f_*` on `D(QCoh(𝒪_X))` is a total right derived functor of it** for an
affine morphism `f`.  This is the first assertion of [Stacks, Tag 08D7]. -/
instance quasicoherentPushforward_mapDerivedCategory_isRightDerivedFunctor :
    (quasicoherentPushforward f).mapDerivedCategory.IsRightDerivedFunctor
      (quasicoherentPushforward f).mapDerivedCategoryFactors.inv
      (HomologicalComplex.quasiIso
        (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ _
    (quasicoherentPushforward f).mapDerivedCategoryFactors

/-- **The functor induced by `f_*` on `D(QCoh(𝒪_X))` agrees with `Rf_*`** in `D(𝒪_Y)`, for an affine
morphism `f`; see [Stacks, Tag 0G9N]. -/
def mapDerivedCategoryQuasicoherentPushforwardCompιIso :
    (quasicoherentPushforward f).mapDerivedCategory ⋙
        (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapDerivedCategory ≅
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory ⋙
        derivedPushforward.{w} f :=
  haveI := isIso_whiskerLeft_derivedPushforwardUnit.{w} f
  Localization.liftNatIso DerivedCategory.Qh
    (HomotopyCategory.quasiIso
      (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory (ComplexShape.up ℤ))
    (((quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) ⋙
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapDerivedCategory)
    (((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙ derivedPushforward.{w} f)
    _ _
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft ((quasicoherentPushforward f).mapHomotopyCategory (ComplexShape.up ℤ))
        (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι.mapDerivedCategoryFactorsh ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomotopyCategoryCompIso
            (Iso.refl (quasicoherentPushforward f ⋙
              (SheafOfModules.isQuasicoherent Y.ringCatSheaf).ι)) (ComplexShape.up ℤ) ≪≫
          (Functor.mapHomotopyCategoryCompIso (quasicoherentPushforwardCompιIso f).symm
            (ComplexShape.up ℤ)).symm)
        DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      asIso (Functor.whiskerLeft
        ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomotopyCategory
          (ComplexShape.up ℤ)) (derivedPushforwardUnit.{w} f)) ≪≫
      (Functor.associator _ _ _).symm)

/-- **The commuting square of `f_*` on `D(QCoh)` and `Rf_*`, after the inclusions `D_QCoh ⥤ D`**
([Stacks, Tag 08D7]). For an affine morphism `f : X ⟶ Y` the functor induced by `f_*` on
`D(QCoh(𝒪_X))`, followed by the comparison functor over `Y` and the inclusion into `D(𝒪_Y)`, agrees
with the comparison functor over `X`, the inclusion into `D(𝒪_X)` and `Rf_*`. -/
def comparisonPushforwardSquare :
    (quasicoherentPushforward f).mapDerivedCategory ⋙ derivedQuasicoherentComparison.{w} Y ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent Y.ringCatSheaf)).ι ≅
      derivedQuasicoherentComparison.{w} X ⋙
        (DerivedCategoryB.derivedCategoryB
          (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι ⋙ derivedPushforward.{w} f :=
  Functor.isoWhiskerLeft _ (derivedQuasicoherentComparisonCompι.{w} Y) ≪≫
    mapDerivedCategoryQuasicoherentPushforwardCompιIso.{w} f ≪≫
    Functor.isoWhiskerRight (derivedQuasicoherentComparisonCompι.{w} X).symm
      (derivedPushforward.{w} f) ≪≫
    Functor.associator _ _ _

end Affine

/-! ### Schemes with affine diagonal -/

/-- **On a scheme with affine diagonal the derived direct images along affine opens agree on
quasi-coherent and on all modules.**  For every affine open `j : U ⟶ X` there are total right
derived functors `Rj_* : D(𝒪_U) ⥤ D(𝒪_X)` and `Φ : D(QCoh(𝒪_U)) ⥤ D(QCoh(𝒪_X))` of `j_*` that
commute with the inclusions of the derived categories of quasi-coherent modules.  This is the
hypothesis of `derivedQuasicoherentComparison_isEquivalence_of_compatible`. -/
theorem isAffineOpenPushforwardCompatible_of_isAffineHom_diagonal (X : Scheme.{u})
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]
    [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
    [HasDerivedCategory.{w} (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory] :
    IsAffineOpenPushforwardCompatible X := by
  intro U hU _ _ _ _
  have : IsAffine U.toScheme := hU
  have : IsAffineHom U.ι :=
    DCAG.AlgebraicGeometry.RelativeCechComplex.isAffineHom_of_isAffine_source U.ι
  exact ⟨derivedPushforward.{w} U.ι, derivedPushforwardCochainUnit.{w} U.ι,
    (quasicoherentPushforward U.ι).mapDerivedCategory,
    (quasicoherentPushforward U.ι).mapDerivedCategoryFactors.inv,
    derivedPushforward_isRightDerivedFunctor.{w} U.ι,
    quasicoherentPushforward_mapDerivedCategory_isRightDerivedFunctor.{w} U.ι,
    ⟨comparisonPushforwardSquare.{w} U.ι⟩⟩

end DCAG.DerivedQCoh

end
