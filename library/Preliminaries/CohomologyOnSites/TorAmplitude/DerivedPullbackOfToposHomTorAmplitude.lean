/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TorAmplitude/
DerivedPullbackOfToposHomTorAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings; shorter proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence
public import Preliminaries.CohomologyOnSites.DerivedPullback.KFlatPullbackOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.PullbackInvertsQuasiIsoOfToposHom
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms

/-!
# Tor-amplitude of the derived pull-back

Let `f : X ⟶ Y` be a morphism of ringed topoi and `E` an object of `D(O_Y)` with tor-amplitude in
`[a, b]`. Then `Lf^* E` has tor-amplitude in `[a, b]`, because the pull-back of a complex of flat
modules is one.

## Main results

* `DCAG.SheafOfModules.DerivedTensorProduct.hasTorAmplitude_derivedPullbackOfToposHom`

## References

* [Stacks Project, Tag 08FZ](https://stacks.math.columbia.edu/tag/08FZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.Tensor (ringSheaf sheafTensor)

namespace DCAG.SheafOfModules.DerivedTensorProduct

section FlatRepresentatives

universe u v w d u' v' w' d'

-- The sections universes are free, so Mathlib's size-restricted instances do not supply the
-- sheaf-condition composition that `AlgebraicGeometry.SheafOfModules.IsFlat` is stated through.
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {X : RingedSite.{u, v, w}} {Y : RingedSite.{u', v', w'}}
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasDerivedCategory.{d} (RingedSite.Modules.{u, v, w} X)]
  [(sheafTensor.{u, v, w, w, w} X.O).Additive]
  [∀ M, ((sheafTensor.{u, v, w, w, w} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O)
      (ComplexShape.up ℤ)]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasDerivedCategory.{d'} (RingedSite.Modules.{u', v', w'} Y)]
  [(sheafTensor.{u', v', w', w', w'} Y.O).Additive]
  [∀ M, ((sheafTensor.{u', v', w', w', w'} Y.O).obj M).Additive]
  [∀ (K L : CochainComplex (RingedSite.Modules.{u', v', w'} Y) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor Y.O)
      (ComplexShape.up ℤ)]

/-- Let `L` be a functor from `D(O_Y)` to `D(O_X)` that sends a complex of flat modules with terms
in the degrees `a, …, b` to an object with such a representative. Then `L` preserves the
tor-amplitude in `[a, b]`. -/
theorem hasTorAmplitude_obj_of_preservesFlatRepresentatives
    (L : RingedSite.DerivedModules.{u', v', w', d'} Y ⥤ RingedSite.DerivedModules.{u, v, w, d} X)
    (a b : ℤ) (hL : ∀ K : CochainComplex (RingedSite.Modules.{u', v', w'} Y) ℤ,
      (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v', u', w', w'} (O := Y.O) (K.X i)) →
      (∀ i : ℤ, i ∉ Set.Icc a b → IsZero (K.X i)) →
      ∃ K' : CochainComplex (RingedSite.Modules.{u, v, w} X) ℤ,
        (∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (K'.X i)) ∧
        (∀ i : ℤ, i ∉ Set.Icc a b → IsZero (K'.X i)) ∧
        Nonempty (DerivedCategory.Q.obj K' ≅ L.obj (DerivedCategory.Q.obj K)))
    (T : DerivedTensorProduct.{u', v', w', d'} Y) (T' : DerivedTensorProduct.{u, v, w, d} X)
    (E : RingedSite.DerivedModules.{u', v', w', d'} Y)
    (hamp : HasTorAmplitude T E a b) :
    HasTorAmplitude T' (L.obj E) a b := by
  obtain ⟨K, hflat, hzero, ⟨e⟩⟩ := exists_flatRepresentative_of_hasTorAmplitude T E a b hamp
  obtain ⟨K', hflat', hzero', ⟨e'⟩⟩ := hL K hflat hzero
  exact hasTorAmplitude_of_flatRepresentative T' _ a b K' hflat' hzero' (e' ≪≫ L.mapIso e)

end FlatRepresentatives

/-! ## An arbitrary morphism of ringed topoi, -/

section ToposHom

open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Sheaves.DerivedPullback.KFlatPullbackOfToposHom (pullbackComplex
  isFlat_pullbackComplex_X)

universe v u w v' u' w'

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] hasLeftDerivedFunctor_pullbackOnHomotopy

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  [HasSheafify X.J (Type w)] [HasSheafify Y.J (Type w')]

/-- The derived pull-back along a morphism of ringed topoi preserves the tor-amplitude in `[a, b]`.
-/
@[stacks 08H5]
theorem hasTorAmplitude_derivedPullbackOfToposHom (f : RingedToposHom X Y)
    (T : DerivedTensorProduct Y.toRingedSite) (T' : DerivedTensorProduct X.toRingedSite)
    (E : RingedSite.DerivedModules Y.toRingedSite) (a b : ℤ)
    (hamp : HasTorAmplitude T E a b) :
    HasTorAmplitude T' ((derivedPullback f).obj E) a b := by
  refine hasTorAmplitude_obj_of_preservesFlatRepresentatives (derivedPullback f) a b
    (fun K hflat hzero ↦ ?_) T T' E hamp
  have := RingedToposHom.pullbackModules_additive f
  have hKLE : K.IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ hzero i (Set.notMem_Icc_of_gt hi)
  have hK := DCAG.SheafOfModules.kFlat_of_boundedAbove_of_flat Y.O K ⟨b, hKLE⟩ hflat
  have hcomp : IsIso ((derivedPullbackComparison f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) :=
    isIso_derivedPullbackComparison_app f
      (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat (Y := Y))
      (DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.hasResolutions_isKFlat (Y := Y))
      (pullbackInvertsQuasiIso_isKFlat f) _ ⟨hK, hflat⟩
  refine ⟨(pullbackComplex f).obj K, fun i ↦ isFlat_pullbackComplex_X f K hflat i,
    fun i hi ↦ Functor.map_isZero (f.toModulesHom.pullbackModules) (hzero i hi), ⟨?_⟩⟩
  exact ((derivedPullback f).mapIso ((DerivedCategory.quotientCompQhIso
      (SheafOfModules.{w'}
        ((ringSheaf (J := Y.J) Y.O)))).app K).symm ≪≫
    asIso ((derivedPullbackComparison f).app _) ≪≫
    (DerivedCategory.quotientCompQhIso
      (SheafOfModules.{w} ((ringSheaf (J := X.J) X.O)))).app
        ((pullbackComplex f).obj K)).symm

end ToposHom

end DCAG.SheafOfModules.DerivedTensorProduct

end
