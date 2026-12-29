/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/ExtensionByZeroDerivedBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ExtensionByZeroHomotopyBaseChange
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ExtensionByZeroKFlatResolution
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisTag
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitComp
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenSubobjects
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QuasiSeparated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.SchemeCase
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactQuasiSeparatedOverAffine
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfectHomDescentLocalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas

/-!
# Derived extension by zero commutes with derived base change

Let

```
T' --u'--> T
|t'        |t
v          v
U  --u-->  Z
```

be a cartesian square of algebraic spaces with `u` étale. For the canonical pseudofunctoriality
datum of derived pullback, the base change map `u'_!(Lt'^*A) ⟶ Lt^*(u_!A)` is an isomorphism for
every object `A` of `D(𝒪_U)`.

Represent `A` by a K-flat complex `K` with flat terms whose extension by zero is again K-flat with
flat terms (`AlgebraicGeometry.Space.exists_quasiIso_isKFlat_extensionByZero`). The derived
pullbacks are then computed degreewise at `K` and at `u_!K` (Stacks 06YY), and read through these
computations the base change map is the degreewise one
(`AlgebraicGeometry.Space.isIso_extensionByZeroBaseChange_canonical_app`), which is invertible
(`AlgebraicGeometry.Space.isIso_extensionByZeroBaseChangeHomotopy_app`).

## Main results

* `isIso_extensionByZeroBaseChange_canonical_app_of_isPullback`: for a cartesian square with `u`
  étale, the base change map `u'_!(Lt'^*A) ⟶ Lt^*(u_!A)` is an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 2000] SheafOfModules.instAbelian
attribute [local instance 3000] Abelian.toPreadditive

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for `HasPullbacks` of presheaves on the big fppf site needs the higher limit
/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance hasPullbacks_presheaf_ExtensionByZeroDerivedBaseChange :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

local instance (priority := high) hasPullback_presheaf_ExtensionByZeroDerivedBaseChange
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-- **Derived extension by zero commutes with derived base change**: for a cartesian square of
algebraic spaces with `u` étale, the base change map `u'_!(Lt'^*A) ⟶ Lt^*(u_!A)` of the canonical
pseudofunctoriality datum is an isomorphism at every object `A` of `D(𝒪_U)`. -/
theorem isIso_extensionByZeroBaseChange_canonical_app_of_isPullback
    {T T' U W : AlgebraicSpaces B S hS} (u' : T' ⟶ T) (t : T ⟶ W) (t' : T' ⟶ U) (u : U ⟶ W)
    (sq : IsPullback u' t' t u) (hu : IsEtale B S hS u.hom) (hu' : IsEtale B S hS u'.hom)
    (A : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS U))) :
    IsIso (((DerivedPullbackComposition.canonical B S hS).extensionByZeroBaseChange u' t t' u hu
      hu' sq.w).app A) := by
  obtain ⟨N, hN⟩ := HomotopyCategory.quotient_obj_surjective (DerivedCategory.Qh.objPreimage A)
  obtain ⟨K, g, hg, hK, hEK⟩ := exists_quasiIso_isKFlat_extensionByZero u hu N
  let M := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K
  have : IsIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map g)) :=
    Localization.inverts DerivedCategory.Qh (HomotopyCategory.quasiIso _ _) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff g).mpr hg)
  let e : DerivedCategory.Qh.obj M ≅ A :=
    asIso (DerivedCategory.Qh.map ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map g)) ≪≫
      eqToIso (congrArg DerivedCategory.Qh.obj hN) ≪≫ DerivedCategory.Qh.objObjPreimageIso A
  rw [← NatTrans.isIso_app_iff_of_iso _ e]
  have : IsIso ((smallEtaleDerivedModulePullbackComparison' t').app M) :=
    open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom in
    isIso_derivedPullbackComparison_app_isKFlat (smallEtaleRingedToposHom B S hS t') M hK
  have : IsIso ((smallEtaleDerivedModulePullbackComparison' t).app
      (((etaleExtensionByZero B S hS u hu).mapHomotopyCategory (ComplexShape.up ℤ)).obj M)) :=
    open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom in
    isIso_derivedPullbackComparison_app_isKFlat (smallEtaleRingedToposHom B S hS t) _ hEK
  have := isIso_extensionByZeroBaseChangeHomotopy_app u' t t' u sq hu hu' M
  exact isIso_extensionByZeroBaseChange_canonical_app u' t t' u hu hu' sq.w M

end AlgebraicGeometry.Space
