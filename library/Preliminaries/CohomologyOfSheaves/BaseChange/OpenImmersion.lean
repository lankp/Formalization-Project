/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedBaseChangeGlobal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.CechAndResolutions.KInjectiveRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
import Preliminaries.Categories.Adjunction.MateOfInvertibleCounit
import Preliminaries.Categories.Localization.AbsoluteLeftDerivedAdjunction
import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity

/-!
# Derived base change along an open immersion

For a Cartesian square with $f' : X' \to S'$ over $f : X \to S$ along an open immersion $g : S' \to
S$, the base change map $Lg^*Rf_*K \to Rf'_*Lg'^*K$ is an isomorphism for every $K$.  It is the mate
of the comparison of the two iterated derived pullbacks, and the counit of $Lg^* \dashv Rg_*$ is
invertible.

## Main definitions

* `DCAG.Cohomology.DerivedBaseChange.derivedPushforwardRestrictIsoCanonical`: derived direct image
  commutes with restriction to an open subspace.
* `DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeNatTrans`: the base change map as a natural
  transformation.

## Main results

* `DCAG.Cohomology.DerivedBaseChange.isIso_derivedAdjunction_counit_of_isOpenImmersion`: the counit
  of $Lf^* \dashv Rf_*$ is an isomorphism for an open immersion $f$.
* `DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_of_isOpenImmersions`: base change
  for ringed spaces.
* `DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_of_isOpenImmersion`: base change for
  schemes.

## References

* [Stacks Project, Tag 08FE](https://stacks.math.columbia.edu/tag/08FE)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedPushforwardAssociativity (derivedPushforwardIdIso
  derivedPullbackIdIso)

universe u

/-- A Cartesian square of schemes along an open immersion is Cartesian in ringed spaces. -/
theorem AlgebraicGeometry.isPullback_toShHom_of_isOpenImmersion {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    [IsOpenImmersion g] (sq : IsPullback g' f' f g) :
    IsPullback g'.toLRSHom.toShHom f'.toLRSHom.toShHom
      f.toLRSHom.toShHom g.toLRSHom.toShHom := by
  have hL : IsPullback g'.toLRSHom f'.toLRSHom f.toLRSHom g.toLRSHom :=
    have : PreservesLimit (cospan f g) Scheme.forgetToLocallyRingedSpace := inferInstance
    sq.map Scheme.forgetToLocallyRingedSpace
  have : PreservesLimit (cospan f.toLRSHom g.toLRSHom) LocallyRingedSpace.forgetToSheafedSpace :=
    LocallyRingedSpace.IsOpenImmersion.forget_preservesPullback_of_right g.toLRSHom f.toLRSHom
  exact hL.map LocallyRingedSpace.forgetToSheafedSpace

namespace DCAG.Cohomology.DerivedBaseChange

attribute [local instance] HasDerivedCategory.standard

section OpenImmersion

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- For an open immersion $f$, the comparison of $Lf^*$ with $f^*$ is an isomorphism. -/
theorem isIso_derivedPullbackComparison_of_isOpenImmersion [SheafedSpace.IsOpenImmersion f] :
    IsIso (derivedPullbackComparison f) := by
  let W := HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (.up ℤ)
  have := DCAG.Cohomology.openImmersionModulePullback_preservesHomology f
  have : PreservesFiniteLimits (modulePullback f) :=
    Functor.preservesFiniteLimits_of_preservesHomology _
  have : PreservesFiniteColimits (modulePullback f) :=
    Functor.preservesFiniteColimits_of_preservesHomology _
  have : (derivedPullback f).IsLeftDerivedFunctor
      (L := DerivedCategory.Qh) (derivedPullbackComparison f) W := by
    dsimp only [derivedPullback, derivedPullbackComparison]
    infer_instance
  exact Functor.isIso_of_isLeftDerivedFunctor_of_inverts
    (L := DerivedCategory.Qh) (W := W) (derivedPullback f) (derivedPullbackComparison f)
    (Functor.isInvertedBy_mapHomotopyCategory_comp_Qh_of_exact (modulePullback f))

/-- For an open immersion $f$, the map $f^* \to Lf^*$ that makes $Lf^*$ a right derived functor of
$f^*$. -/
def openImmersionDerivedPullbackUnit [SheafedSpace.IsOpenImmersion f] :
    pullbackOnHomotopy f ⟶ DerivedCategory.Qh ⋙ derivedPullback f :=
  have := isIso_derivedPullbackComparison_of_isOpenImmersion f
  inv (derivedPullbackComparison f)

/-- For an open immersion $f$, the functor $Lf^*$ is a right derived functor of $f^*$. -/
theorem openImmersionDerivedPullback_isRightDerivedFunctor [SheafedSpace.IsOpenImmersion f] :
    (derivedPullback f).IsRightDerivedFunctor (openImmersionDerivedPullbackUnit f)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (.up ℤ)) :=
  have := isIso_derivedPullbackComparison_of_isOpenImmersion f
  Functor.isRightDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (.up ℤ))
    (derivedPullback f) (asIso (derivedPullbackComparison f))

end OpenImmersion

attribute [local instance] openImmersionDerivedPullback_isRightDerivedFunctor

/-- On a Cartesian square of ringed spaces with open immersions $i$ and $j$, the restriction of
$Rf_*K$ along $j$ is $Rg_*$ of the restriction of $K$ along $i$. -/
def derivedPushforwardRestrictIsoCanonical {X Y U V : RingedSpace.{u, u}}
    (f : X ⟶ Y) (i : U ⟶ X) (j : V ⟶ Y) (g : U ⟶ V)
    [SheafedSpace.IsOpenImmersion i] [SheafedSpace.IsOpenImmersion j]
    (sq : IsPullback i g f j) :
    derivedPushforward f ⋙ derivedPullback j ≅ derivedPullback i ⋙ derivedPushforward g :=
  DCAG.Cohomology.derivedPushforwardRestrictIso f i j g sq
    (derivedPushforward f) (derivedPushforward g) (derivedPullback i) (derivedPullback j)
    (derivedPushforwardUnit f) (derivedPushforwardUnit g)
    (openImmersionDerivedPullbackUnit i) (openImmersionDerivedPullbackUnit j)

/-- For an open immersion $f$, the counit $Lf^*Rf_*K \to K$ is an isomorphism. -/
theorem isIso_derivedAdjunction_counit_of_isOpenImmersion {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    [SheafedSpace.IsOpenImmersion f] : IsIso (derivedAdjunction f).counit :=
  have sq : IsPullback (𝟙 X) (𝟙 X) f f := IsPullback.of_vert_isIso_mono ⟨by simp⟩
  (derivedAdjunction f).isIso_counit_of_iso
    (derivedPushforwardRestrictIsoCanonical f (𝟙 X) f (𝟙 X) sq ≪≫
      Functor.isoWhiskerLeft _ (derivedPushforwardIdIso X) ≪≫
      (derivedPullback (𝟙 X)).rightUnitor ≪≫ derivedPullbackIdIso X)

section Mates

variable {X' X S' S : RingedSpace.{u, u}}
  (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S) (sq : g' ≫ f = f' ≫ g)

/-- For arbitrary adjunctions, the base change map is the mate of the comparison.  This is a
statement of its own because the kernel does not check it by `rfl` for the total derived functors.
-/
private theorem mate_derivedBaseChangeMap_eq
    {Lf : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    {Lg : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing S'))}
    {Lf' : DerivedCategory (SheafOfModules.{u} (structureSheafRing S')) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
    {Lg' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
    {Lc : DerivedCategory (SheafOfModules.{u} (structureSheafRing S)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X'))}
    {Rf : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing S))}
    {Rf' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X')) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing S'))}
    (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    Mate.derivedBaseChangeMap adjf adjf' eg ef K =
      (mateEquiv adjf adjf' (DCAG.CategoryTheory.BaseChange.pullbackComparison eg ef)).app K :=
  rfl

/-- The base change map is the mate of the comparison of the two iterated derived pullbacks. -/
theorem derivedBaseChangeMap_eq_mateEquiv_app
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    derivedBaseChangeMap g' f' f g sq K =
      (mateEquiv (derivedAdjunction f) (derivedAdjunction f')
        (DCAG.CategoryTheory.BaseChange.pullbackComparison (derivedPullbackCompIsoLeft g' f' f g sq)
          (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical g' f))).app K :=
  (rfl : _ = Mate.derivedBaseChangeMap (derivedAdjunction f) (derivedAdjunction f')
    (derivedPullbackCompIsoLeft g' f' f g sq)
    (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical g' f) K).trans
    (mate_derivedBaseChangeMap_eq _ _ _ _ K)

/-- The base change map, as a natural transformation of functors on the derived category. -/
def derivedBaseChangeNatTrans :
    (derivedPushforward f ⋙ derivedPullback g) ⟶
      (derivedPullback g' ⋙ derivedPushforward f') :=
  derivedBaseChangeSquare g' f' f g sq

end Mates

/-- On a Cartesian square of ringed spaces with open immersions $g$ and $g'$, the base change map
$Lg^*Rf_*K \to Rf'_*Lg'^*K$ is an isomorphism. -/
theorem isIso_derivedBaseChangeMap_of_isOpenImmersions {X' X S' S : RingedSpace.{u, u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    [SheafedSpace.IsOpenImmersion g'] [SheafedSpace.IsOpenImmersion g]
    (sq : IsPullback g' f' f g)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    IsIso (derivedBaseChangeMap g' f' f g sq.w K) := by
  have := isIso_derivedAdjunction_counit_of_isOpenImmersion g
  have := isIso_derivedAdjunction_counit_of_isOpenImmersion g'
  have : IsIso (DCAG.CategoryTheory.BaseChange.pullbackComparison
      (derivedPullbackCompIsoLeft g' f' f g sq.w)
      (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical g' f)) := by
    dsimp only [DCAG.CategoryTheory.BaseChange.pullbackComparison, TwoSquare.mk]
    infer_instance
  rw [derivedBaseChangeMap_eq_mateEquiv_app g' f' f g sq.w K]
  exact isIso_mateEquiv_app_of_isIso_counit (derivedAdjunction f) (derivedAdjunction f')
    (derivedAdjunction g) (derivedAdjunction g') _
    (derivedPushforwardRestrictIsoCanonical f g' g f' sq) K

/-- On a Cartesian square of schemes with an open immersion $g$, the base change map
$Lg^*Rf_*K \to Rf'_*Lg'^*K$ is an isomorphism. -/
theorem isIso_derivedBaseChangeMap_of_isOpenImmersion {X' X S' S : Scheme.{u}}
    (g' : X' ⟶ X) (f' : X' ⟶ S') (f : X ⟶ S) (g : S' ⟶ S)
    [AlgebraicGeometry.IsOpenImmersion g] (sq : IsPullback g' f' f g)
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))) :
    IsIso (derivedBaseChangeMap g'.toLRSHom.toShHom f'.toLRSHom.toShHom
      f.toLRSHom.toShHom g.toLRSHom.toShHom
      (isPullback_toShHom_of_isOpenImmersion g' f' f g sq).w K) :=
  have : AlgebraicGeometry.IsOpenImmersion g' :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsOpenImmersion) sq.flip inferInstance
  isIso_derivedBaseChangeMap_of_isOpenImmersions _ _ _ _
    (isPullback_toShHom_of_isOpenImmersion g' f' f g sq) K

end DCAG.Cohomology.DerivedBaseChange

end
