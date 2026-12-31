/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineHigherDirectImage/Natural.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.CohomologyOfSheaves.LeraySectionsCollapse.Leray
public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohomology and direct images along affine morphisms

Let `f : X ⟶ S` be an affine morphism of schemes.  For quasi-coherent modules `F` on `X` there are
isomorphisms `H ⁱ(X, F) ≅ H ⁱ(S, f_* F)`, natural in `F`.

## Main definitions

* `DCAG.AffineCohomologyPushforward.singlePushforwardUnit`: the natural transformation `(f_* F)[0] ⟶
  R f_*(F[0])`.
* `DCAG.AffineCohomologyPushforward.derivedPlusPushforwardNatTrans`: the natural transformation `H
  ᵖ(S, f_* F) ⟶ H ᵖ(X, F)`.
* `DCAG.AffineCohomologyPushforward.cohomologyPushforwardIso`,
  `DCAG.AffineCohomologyPushforward.cohomologyPushforwardIsoApp`: the natural isomorphism and its
  component at a module.

## Main results

* `DCAG.AffineCohomologyPushforward.isIso_derivedPlusPushforwardNatTrans_app`: the transformation is
  an isomorphism at a module acyclic for `f_*`.

## References

* [Stacks Project, Tag 01F4](https://stacks.math.columbia.edu/tag/01F4)
* [Stacks Project, Tag 089W](https://stacks.math.columbia.edu/tag/089W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.AffineCohomologyPushforward

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- The unit of `RG` is an isomorphism at `K` if and only if the unit of the total right derived
functor is. -/
private lemma isIso_rightDerivedFunctorPlusUnith_app_iff {D : Type*} {E : Type*}
    [Category* D] [Category* E] [Abelian D] [Abelian E] [HasDerivedCategory D]
    [HasDerivedCategory E] (G : D ⥤ E) [G.Additive]
    [EnoughInjectives D] (K : HomotopyCategory.Plus D) :
    IsIso (G.rightDerivedFunctorPlusUnith.app K) ↔
      IsIso (((G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
        DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso D)).app K) := by
  have : IsIso (G.rightDerivedFunctorPlus.rightDerivedDesc G.rightDerivedFunctorPlusUnith
      (HomotopyCategory.Plus.quasiIso D) _
      ((G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
        DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso D))) :=
    (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _ _ _ _ _).1 inferInstance
  rw [← Functor.rightDerived_fac_app G.rightDerivedFunctorPlus G.rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso D) _
    ((G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso D)) K]
  exact (isIso_comp_right_iff _ _).symm

/-! ### The comparison, over a morphism of ringed spaces -/

section RingedSpaces

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The natural transformation `(f_* F)[0] ⟶ R f_*(F[0])`. -/
def singlePushforwardUnit :
    modulePushforward f ⋙
        DerivedCategory.Plus.singleFunctor (SheafOfModules.{u} (structureSheafRing Y)) 0 ⟶
      DerivedCategory.Plus.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0 ⋙
        (modulePushforward f).rightDerivedFunctorPlus :=
  (Functor.mapSingleFunctorCompQhIso (modulePushforward f)).inv ≫
    Functor.whiskerLeft
      (HomotopyCategory.Plus.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0)
      (modulePushforward f).rightDerivedFunctorPlusUnith ≫
    Functor.whiskerRight (Functor.singleFunctorPlusIsoCompQh (A := SheafOfModules.{u}
      (structureSheafRing X)) 0).inv (modulePushforward f).rightDerivedFunctorPlus

/-- The morphism `(f_* F)[0] ⟶ R f_*(F[0])` is an isomorphism if `F` is acyclic for `f_*`. -/
theorem isIso_singlePushforwardUnit_app {F : SheafOfModules.{u} (structureSheafRing X)}
    (hF : (modulePushforward f).rightAcyclic F) :
    IsIso ((singlePushforwardUnit f).app F) := by
  have hu : IsIso ((modulePushforward f).rightDerivedFunctorPlusUnith.app
    ((HomotopyCategory.Plus.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).obj
      F)) :=
    (Functor.isIso_rightDerivedFunctorPlusUnith_app_iff _ _).2 hF
  dsimp only [singlePushforwardUnit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  infer_instance

/-- The natural transformation `H ᵖ(Y, f_* F) ⟶ H ᵖ(X, F)`. -/
def derivedPlusPushforwardNatTrans (p : ℤ) :
    modulePushforward f ⋙ (secF (structureSheafRing Y) ⊤).rightDerivedPlus p ⟶
      (secF (structureSheafRing X) ⊤).rightDerivedPlus p :=
  Functor.whiskerRight (singlePushforwardUnit f)
      ((secF (structureSheafRing Y) (⊤ : Opens Y.carrier)).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} p) ≫
    Functor.whiskerLeft
        (DerivedCategory.Plus.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0)
      (Functor.whiskerRight (DCAG.LeraySections.rightDerivedFunctorPlusCompIso f).inv
        (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} p))

/-- The morphism `H ᵖ(Y, f_* F) ⟶ H ᵖ(X, F)` is an isomorphism if `F` is acyclic for `f_*`. -/
theorem isIso_derivedPlusPushforwardNatTrans_app (p : ℤ)
    {F : SheafOfModules.{u} (structureSheafRing X)} (hF : (modulePushforward f).rightAcyclic F) :
    IsIso ((derivedPlusPushforwardNatTrans f p).app F) := by
  have hσ : IsIso ((singlePushforwardUnit f).app F) := isIso_singlePushforwardUnit_app f hF
  change IsIso
    (((secF (structureSheafRing Y) (⊤ : Opens Y.carrier)).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} p).map
          ((singlePushforwardUnit f).app F) ≫
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} p).map
        ((DCAG.LeraySections.rightDerivedFunctorPlusCompIso f).inv.app
          ((DerivedCategory.Plus.singleFunctor (SheafOfModules.{u} (structureSheafRing X)) 0).obj
            F)))
  infer_instance

end RingedSpaces

/-! ### The natural isomorphism on quasi-coherent modules over a morphism of schemes -/

section Schemes

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The natural transformation `H ᵖ(S, f_* F) ⟶ H ᵖ(X, F)` for a morphism of schemes. -/
def schemeDerivedPlusNatTrans (p : ℤ) :
    Scheme.Modules.pushforward f ⋙ (secF S.ringCatSheaf ⊤).rightDerivedPlus p ⟶
      (secF X.ringCatSheaf ⊤).rightDerivedPlus p :=
  derivedPlusPushforwardNatTrans (DCAG.SchemeCohomology.hom f) p

/-- For an affine morphism of schemes and a quasi-coherent module `F`, `H ᵖ(S, f_* F) ⟶ H ᵖ(X, F)`
is an isomorphism. -/
theorem isIso_schemeDerivedPlusNatTrans_app [IsAffineHom f] (p : ℤ) (F : X.Modules)
    [F.IsQuasicoherent] : IsIso ((schemeDerivedPlusNatTrans f p).app F) :=
  isIso_derivedPlusPushforwardNatTrans_app (DCAG.SchemeCohomology.hom f) p
    (DCAG.AffineHigherDirectImage.rightAcyclic_pushforward f F)

/-- The natural transformation `H ᵖ(S, f_* F) ⟶ H ᵖ(X, F)` on the category of quasi-coherent
modules. -/
def quasicoherentDerivedPlusNatTrans (p : ℤ) :
    ObjectProperty.ι (SheafOfModules.isQuasicoherent (R := X.ringCatSheaf)) ⋙
        Scheme.Modules.pushforward f ⋙ (secF S.ringCatSheaf ⊤).rightDerivedPlus p ⟶
      ObjectProperty.ι (SheafOfModules.isQuasicoherent (R := X.ringCatSheaf)) ⋙
        (secF X.ringCatSheaf ⊤).rightDerivedPlus p :=
  Functor.whiskerLeft _ (schemeDerivedPlusNatTrans f p)

/-- For an affine morphism, the components of `quasicoherentDerivedPlusNatTrans` are isomorphisms.
-/
instance isIso_quasicoherentDerivedPlusNatTrans_app [IsAffineHom f] (p : ℤ)
    (G : (SheafOfModules.isQuasicoherent (R := X.ringCatSheaf)).FullSubcategory) :
    IsIso ((quasicoherentDerivedPlusNatTrans f p).app G) :=
  isIso_schemeDerivedPlusNatTrans_app f p G.obj

/-- For an affine morphism, the natural isomorphism `H ᵖ(S, f_* F) ≅ H ᵖ(X, F)` on the category of
quasi-coherent modules. -/
def quasicoherentDerivedPlusNatIso [IsAffineHom f] (p : ℤ) :
    ObjectProperty.ι (SheafOfModules.isQuasicoherent (R := X.ringCatSheaf)) ⋙
        Scheme.Modules.pushforward f ⋙ (secF S.ringCatSheaf ⊤).rightDerivedPlus p ≅
      ObjectProperty.ι (SheafOfModules.isQuasicoherent (R := X.ringCatSheaf)) ⋙
        (secF X.ringCatSheaf ⊤).rightDerivedPlus p := by
  haveI := NatIso.isIso_of_isIso_app (quasicoherentDerivedPlusNatTrans f p)
  exact asIso (quasicoherentDerivedPlusNatTrans f p)

/-- **Stacks 089W.** Let `f : X ⟶ S` be an affine morphism of schemes.  For quasi-coherent modules
`F` on `X`, `H ⁱ(X, F) ≅ H ⁱ(S, f_* F)`, naturally in `F`. -/
@[stacks 089W "the natural isomorphism",
  ega "II 5.2.3",
  ega "III 1.3.4" "g to a point",
  ega "III 1.3.3"]
def cohomologyPushforwardIso [IsAffineHom f] (i : ℕ) :
    ObjectProperty.ι (SheafOfModules.isQuasicoherent (R := X.ringCatSheaf)) ⋙
        Hfunctor X.ringCatSheaf ⊤ i ≅
      ObjectProperty.ι (SheafOfModules.isQuasicoherent (R := X.ringCatSheaf)) ⋙
        Scheme.Modules.pushforward f ⋙ Hfunctor S.ringCatSheaf ⊤ i :=
  Functor.isoWhiskerLeft (ObjectProperty.ι (SheafOfModules.isQuasicoherent
      (R := X.ringCatSheaf)))
      (DCAG.DerivedIndexing.rightDerivedIso (secF X.ringCatSheaf (⊤ : Opens X.carrier)) i) ≪≫
    (quasicoherentDerivedPlusNatIso f (i : ℤ)).symm ≪≫
    Functor.isoWhiskerLeft (ObjectProperty.ι (SheafOfModules.isQuasicoherent
        (R := X.ringCatSheaf)))
      (Functor.isoWhiskerLeft (Scheme.Modules.pushforward f)
        (DCAG.DerivedIndexing.rightDerivedIso
          (secF S.ringCatSheaf (⊤ : Opens S.carrier)) i).symm)

/-- For an affine morphism `f : X ⟶ S` and a quasi-coherent module `F`, the isomorphism `H ⁱ(X, F) ≅
H ⁱ(S, f_* F)`. -/
def cohomologyPushforwardIsoApp [IsAffineHom f] (i : ℕ) (F : X.Modules)
    [F.IsQuasicoherent] :
    Hgroup X.ringCatSheaf ⊤ i F ≅
      Hgroup S.ringCatSheaf ⊤ i ((Scheme.Modules.pushforward f).obj F) :=
  (cohomologyPushforwardIso f i).app ⟨F, inferInstance⟩

end Schemes

end DCAG.AffineCohomologyPushforward

end
