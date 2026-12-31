/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/Limits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.AffineCreatesPullbacks
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites

/-!
# Finite limits in the étale sites

A big étale site, the small étale site of a scheme and their full subcategories of affine schemes
have fibre products, and the functors to schemes preserve them. The small étale site has a final
object. For the big étale site over a scheme, a slice category, these are results of Mathlib.

## Main definitions

* `AlgebraicGeometry.SmallEtale.final`: the object `S ⟶ S` of the small étale site.

## Main results

* The instances `hasPullbacks_…` and `preservesPullbacks_…` for each of the sites.
* `AlgebraicGeometry.SmallEtale.finalIsTerminal`: `S ⟶ S` is final.
* `AlgebraicGeometry.hasFiniteLimits_smallEtale`: the small étale site has finite limits.

## References

* [Stacks Project, Tag 021D](https://stacks.math.columbia.edu/tag/021D)
* [Stacks Project, Tag 021G](https://stacks.math.columbia.edu/tag/021G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

private noncomputable instance createsPullbacks_bigEtaleSite :
    CreatesLimitsOfShape WalkingCospan B.inclusion where
  CreatesLimit := fun {F} ↦ by
    let D := F ⋙ B.inclusion
    let t := pullback.cone (D.map WalkingCospan.Hom.inl) (D.map WalkingCospan.Hom.inr)
    exact createsLimitFullSubcategoryInclusion' F
      ((IsLimit.postcomposeInvEquiv (diagramIsoCospan D) t).symm (limit.isLimit _))
      (Scheme.size_pullback_lt _ _ (F.obj .left).property (F.obj .right).property)

/-- A big étale site has fibre products. -/
@[stacks 021D "fibre products in the big étale site"]
instance hasPullbacks_bigEtaleSite : HasPullbacks B.Scheme :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape B.inclusion

/-- The étale morphisms of a big étale site.  It is an abbreviation, so that Mathlib's instances on
inverse images apply. -/
private abbrev EtaleInBigSite (B : BigEtaleSite.{u}) :
    MorphismProperty B.Scheme := MorphismProperty.inverseImage (@Etale) B.inclusion

private instance : (EtaleInBigSite B).IsStableUnderComposition where
  comp_mem f g hf hg := by
    simpa only [EtaleInBigSite, MorphismProperty.inverseImage, Functor.map_comp] using
      (@Etale.etale_comp _ _ (B.inclusion.map f) _ (B.inclusion.map g) hf hg)

private instance : (EtaleInBigSite B).IsStableUnderBaseChange where
  of_isPullback h hg := by
    change Etale _ at hg ⊢
    exact MorphismProperty.of_isPullback (P := @Etale) (h.map B.inclusion) hg

private instance : (EtaleInBigSite B).HasOfPostcompProperty (EtaleInBigSite B) where
  of_postcomp f g hg hfg := by
    change Etale (B.inclusion.map (f ≫ g)) at hfg
    apply MorphismProperty.of_postcomp @Etale (B.inclusion.map f) (B.inclusion.map g) hg
    simpa only [Functor.map_comp] using hfg

add_to_stacks 021D "fibre products in the big étale slice"
  CategoryTheory.Over.instHasPullbacks

/-- The small étale site has fibre products. -/
@[stacks 021D "fibre products in the small étale site"]
instance hasPullbacks_smallEtale :
    HasPullbacks (SmallEtale B S hS) := by
  change HasPullbacks (((EtaleInBigSite B).overObj (X := B.obj S hS)).FullSubcategory)
  infer_instance

/-- The inclusion of the small étale site into the big one preserves fibre products. -/
instance preservesPullbacks_smallEtaleInclusion :
    PreservesLimitsOfShape WalkingCospan (SmallEtale.inclusion B S hS) := by
  change PreservesLimitsOfShape WalkingCospan
    (((EtaleInBigSite B).overObj (X := B.obj S hS)).ι)
  infer_instance

/-- The functor from the small étale site to schemes preserves fibre products. -/
@[stacks 021D "preservation by the small étale functor to schemes"]
instance preservesPullbacks_smallEtaleToScheme :
    PreservesLimitsOfShape WalkingCospan (SmallEtale.toScheme B S hS) := by
  apply comp_preservesLimitsOfShape

private noncomputable instance createsPullbacks_bigAffineEtale :
    CreatesLimitsOfShape WalkingCospan (BigAffineEtale.inclusion B S hS) :=
  affineCreatesPullbacks (BigEtaleOver.toScheme B S hS)

/-- The big affine étale site has fibre products. -/
@[stacks 021D "fibre products in the big affine étale site"]
instance hasPullbacks_bigAffineEtale :
    HasPullbacks (BigAffineEtale B S hS) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (BigAffineEtale.inclusion B S hS)

private noncomputable instance createsPullbacks_smallAffineEtale :
    CreatesLimitsOfShape WalkingCospan (SmallAffineEtale.inclusion B S hS) :=
  affineCreatesPullbacks (SmallEtale.toScheme B S hS)

/-- The small affine étale site has fibre products. -/
@[stacks 021D "fibre products in the affine small étale site"]
instance hasPullbacks_smallAffineEtale :
    HasPullbacks (SmallAffineEtale B S hS) :=
  hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (SmallAffineEtale.inclusion B S hS)

/-- The inclusion of a big étale site into schemes preserves fibre products. -/
@[stacks 021D "preservation by the big étale site inclusion"]
instance preservesPullbacks_bigEtaleSiteInclusion :
    PreservesLimitsOfShape WalkingCospan B.inclusion := by infer_instance

add_to_stacks 021D "preservation by the big étale slice forgetful functor"
  CategoryTheory.Over.preservesLimitsOfShape_forget_of_isConnected

add_to_stacks 021D "preservation under composition for the big étale slice functor"
  CategoryTheory.Limits.comp_preservesLimitsOfShape

/-- The functor from the small affine étale site to schemes preserves fibre products. -/
@[stacks 021D "preservation by the affine small étale functor to schemes"]
instance preservesPullbacks_smallAffineEtaleToScheme :
    PreservesLimitsOfShape WalkingCospan
      (SmallAffineEtale.toScheme B S hS) := by
  infer_instance

add_to_stacks 021D "the final object of the big étale slice"
  CategoryTheory.Over.mkIdTerminal

/-- The object `S ⟶ S` of the small étale site. -/
def SmallEtale.final : SmallEtale B S hS :=
  ⟨Over.mk (𝟙 (B.obj S hS)), by
    dsimp [BigEtaleOver.IsEtaleOver]
    infer_instance⟩

/-- The object `S ⟶ S` is final in the small étale site. -/
@[stacks 021D "the final object of the small étale site"]
noncomputable def SmallEtale.finalIsTerminal :
    IsTerminal (SmallEtale.final B S hS) :=
  IsTerminal.ofUniqueHom (fun X ↦ ObjectProperty.homMk (Over.homMk X.obj.hom)) fun _ _ ↦
    (SmallEtale.inclusion B S hS).map_injective
      ((Over.mkIdTerminal : IsTerminal (Over.mk (𝟙 (B.obj S hS)))).hom_ext _ _)

/-- The small étale site has a final object. -/
instance hasTerminal_smallEtale :
    HasTerminal (SmallEtale B S hS) :=
  (SmallEtale.finalIsTerminal B S hS).hasTerminal

/-- The small étale site has finite limits. -/
instance hasFiniteLimits_smallEtale :
    HasFiniteLimits (SmallEtale B S hS) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- The inclusion of the small étale site into the big one preserves the final object. -/
@[stacks 021G "preservation of the final object"]
instance smallEtaleInclusion_preservesTerminal :
    PreservesLimit (Functor.empty.{0} (SmallEtale B S hS))
      (SmallEtale.inclusion B S hS) := by
  apply preservesTerminal_of_iso (SmallEtale.inclusion B S hS)
  have ht : IsTerminal ((SmallEtale.inclusion B S hS).obj (SmallEtale.final B S hS)) := by
    simpa [SmallEtale.inclusion, SmallEtale.final] using
      (Over.mkIdTerminal : IsTerminal (Over.mk (𝟙 (B.obj S hS))))
  exact (SmallEtale.inclusion B S hS).mapIso
      ((terminalIsTerminal (C := SmallEtale B S hS)).uniqueUpToIso
        (SmallEtale.finalIsTerminal B S hS)) ≪≫
    ht.uniqueUpToIso (terminalIsTerminal (C := BigEtaleOver B S hS))

end AlgebraicGeometry
