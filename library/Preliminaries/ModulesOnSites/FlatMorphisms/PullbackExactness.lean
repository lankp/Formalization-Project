/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FlatMorphisms/PullbackExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a proof through the morphism of
ringed topoi; docstrings.
-/
module

public import Mathlib.CategoryTheory.Sites.Adjunction
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackFactorization
public import Preliminaries.ModulesOnSites.FlatMorphisms.PullbackPreservesFlatness
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsExactness
public import Preliminaries.ModulesOnSites.Sites.RingedLocalization.FlatPullbackExact
public import Preliminaries.MoreOnAlgebra.KFlat.AcyclicKFlat
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorBoundedAbove

/-!
# The pull-back along a flat morphism is exact

Let `f : X ⟶ Y` be a morphism of ringed sites. The inverse image is exact, and the extension of
scalars along `f⁻¹ O_Y ⟶ O_X` is exact if `f` is flat. So `f^*` is exact if `f` is flat.

## Main results

* `AlgebraicGeometry.RingedToposSiteHom.pullbackTopos_preservesFiniteLimits`
* `AlgebraicGeometry.RingedToposSiteHom.pullbackTopos_preservesFiniteColimits`

## References

* [Stacks Project, Tag 04JC](https://stacks.math.columbia.edu/tag/04JC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.PullbackFactorization DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback
  DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.RingedToposSiteHom

variable {X Y : RingedTopos.{u, u, u}} (f : RingedToposSiteHom X Y)
  (hmos : f.u.IsMorphismOfSites Y.J X.J)

attribute [local instance] SheafOfModules.isRightAdjoint_sheafPushforwardContinuous_commRingCat

/-- The structure map `f⁻¹ O_Y ⟶ f⁻¹ O_Y` of `g` is an isomorphism. -/
theorem isIso_fSharpInverseImage_auxHomG :
    IsIso ((auxHomG f).toRingedToposHom hmos).fSharpInverseImage := by
  let A := commRingImageAdjunction ((auxHomG f).toRingedToposHom hmos).toToposHom
  let p : pushforwardCommRingFunctor.{u, u, u, u, u, u}
        ((auxHomG f).toRingedToposHom hmos).toToposHom ≅
      f.u.sheafPushforwardContinuous CommRingCat.{u} Y.J X.J :=
    NatIso.ofComponents (fun O ↦ restrictionCommRingIso Y.J X.J f.u O)
      fun a ↦ restrictionCommRingIso_naturality Y.J X.J f.u a
  let B := (f.u.sheafAdjunctionContinuous CommRingCat.{u} Y.J X.J).ofNatIsoRight p.symm
  have h : ((auxHomG f).toRingedToposHom hmos).fSharpInverseImage =
      (A.leftAdjointUniq B).hom.app Y.O :=
    (A.homEquiv _ _).symm_apply_eq.2 (by
      rw [Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.ofNatIsoRight_unit]
      rfl)
  rw [h]
  infer_instance

variable [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
include hmos in
/-- The pull-back along `g`, the inverse image without a change of rings, is left exact. -/
@[sga "4 IV 13.7" "special case"]
theorem preservesFiniteLimits_pullbackTopos_auxHomG :
    PreservesFiniteLimits (auxHomG f).pullbackTopos := by
  let g := ((auxHomG f).toRingedToposHom hmos).toRingedToposModulesHom
  have := isIso_fSharpInverseImage_auxHomG f hmos
  have : IsIso g.fSharpInverseImage :=
    ((DCAG.forgetCommRingSheaf X.J).mapIso
      (asIso ((auxHomG f).toRingedToposHom hmos).fSharpInverseImage)).isIso_hom
  have := inverseImageModules_preservesFiniteLimits g.toToposHom
    (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
  have : PreservesFiniteLimits (extendScalarsFSharp g) :=
    have := g.extendScalarsFSharp_isRightAdjoint
    have : PreservesLimitsOfSize.{0, 0} (extendScalarsFSharp g) :=
      (Adjunction.ofIsRightAdjoint _).rightAdjoint_preservesLimits
    PreservesLimitsOfSize.preservesFiniteLimits _
  have : PreservesFiniteLimits g.pullbackModules := comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso ((auxHomG f).pullbackModulesIso hmos)
/-- If `f` is flat, then `h^*` is left exact. -/
theorem pullbackTopos_auxHomH_preservesFiniteLimits
    (hf : SheafOfModules.IsFlatMapULift.{u, u, u} (auxHomH f).fSharp) :
    PreservesFiniteLimits (auxHomH f).pullbackTopos :=
  @preservesFiniteLimits_of_natIso _ _ _ _ _ _
    (DCAG.SheafOfModules.ChangeOfRings.extendScalarsIsoTensor (J := X.J) (auxHomH f).fSharp.hom
      (DCAG.commRingSheafToRingSheaf (invRing f)).property
      (DCAG.commRingSheafToRingSheaf X.O).property).symm
    (extendScalars_preservesFiniteLimits X.J (auxHomH f).fSharp hf)

include hmos in
/-- **Tag 04JC, left exactness.** If `f` is flat, then `f^*` is left exact. -/
theorem pullbackTopos_preservesFiniteLimits
    (hf : SheafOfModules.IsFlatMapULift.{u, u, u} (auxHomH f).fSharp) :
    PreservesFiniteLimits f.pullbackTopos :=
  have := preservesFiniteLimits_pullbackTopos_auxHomG f hmos
  have := pullbackTopos_auxHomH_preservesFiniteLimits f hf
  have := comp_preservesFiniteLimits (auxHomG f).pullbackTopos (auxHomH f).pullbackTopos
  preservesFiniteLimits_of_natIso (pullbackFactorIso f)

/-- **Tag 04JC, right exactness.** The functor `f^*` is right exact. -/
theorem pullbackTopos_preservesFiniteColimits : PreservesFiniteColimits f.pullbackTopos :=
  have : PreservesColimitsOfSize.{0, 0} f.pullbackTopos :=
    f.pullbackPushforwardAdjunctionTopos.leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits _

end AlgebraicGeometry.RingedToposSiteHom

end
