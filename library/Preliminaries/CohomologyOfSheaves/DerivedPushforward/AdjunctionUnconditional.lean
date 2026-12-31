/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/AdjunctionUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatResolvingDatum
public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkCriterion
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.MoreOnAlgebra.KFlat.AcyclicModule
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback

/-!
# The derived pullback is left adjoint to the derived pushforward

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. Degreewise pullback inverts the
quasi-isomorphisms of K-flat complexes, and every complex has a K-flat resolution. Hence the derived
pullback `Lf^*` exists and is left adjoint to the derived pushforward `Rf_*`.

## Main definitions

* `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction`: the adjunction `Lf^* ⊣ Rf_*`.

## Main results

* `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.acyclic_pullback_of_kFlat_of_acyclic`: the
  pullback of an acyclic K-flat complex is acyclic.
* `DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pullbackInvertsQuasiIso_isKFlat`: the pullback
  inverts the quasi-isomorphisms of K-flat complexes.

## References

* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace MonoidalCategory
open RingedSpaceModuleAdjunction

noncomputable section

namespace CochainComplex.KFlat

/-- Let `φ : R →+* S` be a ring homomorphism and `C` an acyclic K-flat complex of `R`-modules. Then
`S ⊗_R C` is acyclic. -/
theorem acyclic_extendScalarsLarge_of_kFlat_of_acyclic.{v, uR, uS}
    {R : Type uR} {S : Type uS} [CommRing R] [CommRing S] (φ : R →+* S)
    {C : CochainComplex (ModuleCat.{max v uR uS} R) ℤ}
    (hC : CochainComplex.KFlat.{uR, max v uS} C) (hCac : C.Acyclic) :
    ((CochainComplex.extendScalarsLarge.{v, uR, uS} φ).obj C).Acyclic := by
  let _ : MonoidalCategoryStruct (ModuleCat.{max v uR uS} S) :=
    ModuleCat.liftedModuleMonoidalStruct.{uS, max v uR}
  let _ : MonoidalCategory (ModuleCat.{max v uR uS} S) :=
    ModuleCat.liftedModuleMonoidal.{uS, max v uR}
  let _ : MonoidalPreadditive (ModuleCat.{max v uR uS} S) :=
    ModuleCat.liftedModuleMonoidalPreadditive.{uS, max v uR}
  have h := acyclic_tensorObj_extendScalars_of_kFlat_of_acyclic.{v, uR, uS} φ hC hCac
    (HomologicalComplex.tensorUnit (ModuleCat.{max v uR uS} S) (ComplexShape.up ℤ))
  exact fun i ↦ HomologicalComplex.ExactAt.of_iso (h i) (HomologicalComplex.leftUnitor _)

end CochainComplex.KFlat

namespace DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u w₁ w₂

section Site

variable {T : TopCat.{u}}
  (R : CategoryTheory.Sheaf (Opens.grothendieckTopology T) CommRingCat.{u})
  {T' : TopCat.{u}}
  (R' : CategoryTheory.Sheaf (Opens.grothendieckTopology T') CommRingCat.{u})

/-- The extension of scalars of an acyclic K-flat complex along a homomorphism of stalks is
acyclic. -/
theorem acyclic_extendStalk (t : T) (t' : T')
    (φ : DCAG.SheafOfModules.KFlatPullback.siteStalkRing R t →+*
      DCAG.SheafOfModules.KFlatPullback.siteStalkRing R' t')
    (K : CochainComplex (ModuleCat.{u} (DCAG.SheafOfModules.KFlatPullback.siteStalkRing R t)) ℤ)
    (hK : CochainComplex.KFlat.{u, u} K) (hKac : K.Acyclic) :
    ((DCAG.SheafOfModules.KFlatPullback.extendStalk R R' t t' φ).obj K).Acyclic :=
  CochainComplex.KFlat.acyclic_extendScalarsLarge_of_kFlat_of_acyclic.{u, u, u} φ hK hKac

end Site


variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]

omit [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))] in
/-- The pullback `f^* K` of an acyclic K-flat complex `K` of `O_Y`-modules is acyclic. -/
theorem acyclic_pullback_of_kFlat_of_acyclic
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u}
      Y.sheaf)) ℤ)
    (hK : DCAG.SheafOfModules.IsKFlat Y.sheaf K) (hKac : K.Acyclic) :
    (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  refine (AlgebraicGeometry.SheafOfModules.acyclic_iff_forall_stalk_acyclic
    (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} X.sheaf) _).2 fun x ↦ ?_
  obtain ⟨φ, ⟨e⟩⟩ :=
    DCAG.SheafOfModules.KFlatPullback.exists_extendStalk_iso f x K
  exact fun i ↦ HomologicalComplex.ExactAt.of_iso
    (acyclic_extendStalk Y.sheaf X.sheaf (f.hom.base x) x φ _
      ((DCAG.SheafOfModules.KFlatStalkCriterion.kFlat_iff_stalkwise Y.sheaf K).1 hK
        (f.hom.base x))
      ((AlgebraicGeometry.SheafOfModules.acyclic_iff_forall_stalk_acyclic
        (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} Y.sheaf) K).1 hKac (f.hom.base x)) i)
    e.symm

omit [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))] in
/-- Degreewise pullback carries a quasi-isomorphism of K-flat complexes of `O_Y`-modules to an
isomorphism of `D(O_X)`. -/
theorem pullbackInvertsQuasiIso_isKFlat :
    PullbackInvertsQuasiIso f (DCAG.Cohomology.KFlatDerivedPullback.IsKFlat Y) := by
  intro K M s hs hK hM
  obtain ⟨Z, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle s
  rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at hs
  have hZac : Z.as.Acyclic :=
    (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic Z.as).1
      (((HomotopyCategory.subcategoryAcyclic
        (SheafOfModules.{u} (structureSheafRing Y))).trW_iff_of_distinguished _ hT).1 hs)
  have hZflat : DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Y Z.as :=
    CochainComplex.KFlatBifunctor.kFlat_obj₃_of_distTriang
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf) s g h hT hK hM
  have hFZ : HomotopyCategory.subcategoryAcyclic (SheafOfModules.{u} (structureSheafRing X))
      (((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).obj Z) :=
    (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).2
      (acyclic_pullback_of_kFlat_of_acyclic f Z.as hZflat hZac)
  have hFs : HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X))
      (ComplexShape.up ℤ)
      (((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).map s) := by
    rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    exact ⟨_, _, _, ((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).map_distinguished
      _ hT, hFZ⟩
  exact Localization.inverts DerivedCategory.Qh
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ))
    _ hFs

/-- The derived pullback `Lf^*` exists for every morphism `f` of ringed spaces. -/
instance hasLeftDerivedFunctor_pullbackOnHomotopy :
    (pullbackOnHomotopy f).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) :=
  pullbackOnHomotopy_hasLeftDerivedFunctor f (DCAG.Cohomology.KFlatDerivedPullback.IsKFlat Y)
    (DCAG.Cohomology.KFlatDerivedPullback.hasResolutions_isKFlat Y)
    (pullbackInvertsQuasiIso_isKFlat f)

/-- The adjunction `Lf^* ⊣ Rf_*` on the unbounded derived categories of modules, for a morphism `f`
of ringed spaces. See [Stacks, Tag 079W]. -/
@[stacks 079W "derived adjunction", sga "4 XVII 2.3.7" "ringed spaces case"]
def derivedAdjunction : derivedPullback f ⊣ derivedPushforward f :=
  derivedPullbackPushforwardAdjunction f (DCAG.Cohomology.KFlatDerivedPullback.IsKFlat Y)
    (DCAG.Cohomology.KFlatDerivedPullback.hasResolutions_isKFlat Y)
    (pullbackInvertsQuasiIso_isKFlat f)

/-- The derived unit agrees with the ordinary unit after applying the canonical comparison
maps. -/
@[stacks 079W "canonical unit"]
theorem derivedAdjunction_unit_fac
    (M : HomotopyCategory (SheafOfModules.{u} (structureSheafRing Y)) (ComplexShape.up ℤ)) :
    (derivedAdjunction f).unit.app (DerivedCategory.Qh.obj M) ≫
        (derivedPushforward f).map ((derivedPullbackComparison f).app M) =
      DerivedCategory.Qh.map ((homotopyPullbackPushforwardAdjunction f).unit.app M) ≫
        (derivedPushforwardUnit f).app
          (((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).obj M) :=
  derivedPullbackPushforwardAdjunction_unit_fac f
    (DCAG.Cohomology.KFlatDerivedPullback.IsKFlat Y)
    (DCAG.Cohomology.KFlatDerivedPullback.hasResolutions_isKFlat Y)
    (pullbackInvertsQuasiIso_isKFlat f) M

/-- The derived counit agrees with the ordinary counit after applying the canonical comparison
maps. -/
@[stacks 079W "canonical counit",
  stacks 0FP1 "the counits"]
theorem derivedAdjunction_counit_fac
    (K : HomotopyCategory (SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ)) :
    (derivedPullback f).map ((derivedPushforwardUnit f).app K) ≫
        (derivedAdjunction f).counit.app (DerivedCategory.Qh.obj K) =
      (derivedPullbackComparison f).app
          (((modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map
          ((homotopyPullbackPushforwardAdjunction f).counit.app K) :=
  derivedPullbackPushforwardAdjunction_counit_fac f
    (DCAG.Cohomology.KFlatDerivedPullback.IsKFlat Y)
    (DCAG.Cohomology.KFlatDerivedPullback.hasResolutions_isKFlat Y)
    (pullbackInvertsQuasiIso_isKFlat f) K

end DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

end

end
