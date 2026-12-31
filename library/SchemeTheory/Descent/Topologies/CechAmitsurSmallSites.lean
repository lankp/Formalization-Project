/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/CechAmitsurSmallSites.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.ChangeOfTopology.RestrictionAlongAFunctorOfSites
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CommutativeAlgebra.CohomologyPresheaf.SiteSectionsComparison
public import Preliminaries.ModulesOnSites.InverseImage.AbelianSheaf
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import SchemeTheory.Descent.Topologies.CechVanishingStandardCovering
public import SchemeTheory.EtaleCohomology.EtaleZariskiCohomology
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationComponentLift
public import SchemeTheory.EtaleCohomology.StrictlyHenselianVanishing
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.GeometricPointStalk
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleStandardCoverings

/-!
# Čech cohomology of quasi-coherent modules on the small étale site

## Main results

* `AlgebraicGeometry.isZero_cechCohomology_succ_quasiCoherentPresheaf_smallEtale`: the higher Čech
  cohomology of a quasi-coherent module vanishes for a standard étale covering in the small étale
  site.
* `AlgebraicGeometry.restrictFunctor_preservesLimitsOfShape_walkingCospan`: the inclusion of the
  open subsets of `S` into the schemes over `S` preserves fibre products.

## References

* [Stacks Project, Tag 00WV](https://stacks.math.columbia.edu/tag/00WV)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03FI](https://stacks.math.columbia.edu/tag/03FI)
* [Stacks Project, Tag 03FJ](https://stacks.math.columbia.edu/tag/03FJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology DCAG.CechSite DCAG.Descent
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable (S : Scheme.{u})

/-! ### The small étale site -/

/-- The forgetful functor of the small étale site preserves the fibre products of a covering. -/
theorem isIso_cechProductMapOfFunctor_etaleForget {T : S.Etale}
    (𝒱 : PreZeroHypercover.{u} T) (n : ℕ) (i : Fin (n + 1) → 𝒱.I₀) :
    IsIso (cechProductMapOfFunctor (Scheme.Etale.forget S) 𝒱 n i) :=
  let : PreservesLimit (Discrete.functor (fun a ↦ Over.mk (𝒱.f (i a))))
      (Over.post (X := T) (Scheme.Etale.forget S)) :=
    DCAG.Sites.preservesLimit_fibreProducts_overPost (Scheme.Etale.forget S) 𝒱
      (fun _ _ _ ↦ inferInstance) (fun _ _ _ ↦ inferInstance) n i
  isIso_cechProductMapOfFunctor (Scheme.Etale.forget S) 𝒱 n i

/-- A standard covering in the small étale site is a standard étale covering of schemes over `S`. -/
theorem IsSmallEtaleStandardCovering.isStandardCovering_map {T : S.Etale}
    (𝒱 : PreZeroHypercover.{u} T) (h : IsSmallEtaleStandardCovering S 𝒱) :
    letI : IsAffine ((Scheme.Etale.forget S).obj T).left :=
      (IsSmallEtaleStandardCovering.isAffine S h).1
    IsStandardCovering .etale
      (fun i ↦ ((𝒱.map (Scheme.Etale.forget S)).X i).left)
      (fun i ↦ ((𝒱.map (Scheme.Etale.forget S)).f i).left) :=
  h.2

/-- The higher Čech cohomology of a quasi-coherent module vanishes for a standard covering in the
small étale site. -/
@[stacks 03FJ "vanishing, small étale site"]
theorem isZero_cechCohomology_succ_quasiCoherentPresheaf_smallEtale (F : S.Modules)
    [F.IsQuasicoherent] {T : S.Etale} (𝒱 : PreZeroHypercover.{u} T)
    (h : IsSmallEtaleStandardCovering S 𝒱) (p : ℕ) (hp : 0 < p) :
    IsZero (cechCohomology 𝒱
      ((Scheme.Etale.forget S).op ⋙ quasiCoherentPresheafFunctor S F) p) :=
  let : IsAffine ((Scheme.Etale.forget S).obj T).left :=
    (IsSmallEtaleStandardCovering.isAffine S h).1
  cechCohomology_isZero_of_isZero_of_functor (Scheme.Etale.forget S) 𝒱
    (quasiCoherentPresheafFunctor S F) (isIso_cechProductMapOfFunctor_etaleForget S 𝒱 · ·) p
    (isZero_cechCohomology_succ_quasiCoherentPresheaf ((Scheme.Etale.forget S).obj T) .etale F
      (𝒱.map (Scheme.Etale.forget S))
      (IsSmallEtaleStandardCovering.isStandardCovering_map S 𝒱 h) p hp)

/-! ### The small Zariski site -/

variable {S}

/-- There is at most one morphism over `S` from a scheme to an open subscheme of `S`. -/
instance subsingleton_hom_restrictFunctor (Z : Over S) (V : S.Opens) :
    Subsingleton (Z ⟶ S.restrictFunctor.obj V) where
  allEq g h := Over.OverMorphism.ext
    ((cancel_mono V.ι).1 ((Over.w g).trans (Over.w h).symm))

/-- If there is a morphism over `S` from `Z` to the open subscheme `V`, then the image of `Z` lies
in `V`. -/
theorem range_subset_of_hom_restrictFunctor {Z : Over S} {V : S.Opens}
    (g : Z ⟶ S.restrictFunctor.obj V) : Set.range Z.hom.base ⊆ (V : Set S) := by
  rw [← Over.w g, ← Scheme.Opens.range_ι V]
  rintro _ ⟨y, rfl⟩
  exact ⟨g.left.base y, (Scheme.Hom.comp_apply g.left V.ι y).symm⟩

/-- The morphism over `S` from `Z` to an open subscheme that contains the image of `Z`. -/
def homToRestrictFunctor (Z : Over S) (V : S.Opens)
    (hV : Set.range Z.hom.base ⊆ (V : Set S)) : Z ⟶ S.restrictFunctor.obj V :=
  have hrange : Set.range Z.hom.base ⊆ Set.range V.ι.base := by rwa [Scheme.Opens.range_ι]
  Over.homMk (show Z.left ⟶ V.toScheme from IsOpenImmersion.lift V.ι Z.hom hrange)
    (IsOpenImmersion.lift_fac V.ι Z.hom hrange)

/-- The intersection of two open subschemes of `S` is their fibre product. -/
def isLimitMapRestrictFunctorInfPullbackCone {U V W : S.Opens} (f : U ⟶ W) (g : V ⟶ W) :
    IsLimit (S.restrictFunctor.mapCone (opensInfPullbackCone f g)) := by
  refine (PullbackCone.isLimitMapConeEquiv (opensInfPullbackCone f g) S.restrictFunctor).2 ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ homToRestrictFunctor s.pt (U ⊓ V) ?_)
    (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
    (fun _ _ _ _ ↦ Subsingleton.elim _ _)
  simpa only [TopologicalSpace.Opens.coe_inf] using Set.subset_inter
    (range_subset_of_hom_restrictFunctor s.fst) (range_subset_of_hom_restrictFunctor s.snd)

/-- The inclusion of the open subsets of `S` into the schemes over `S` preserves fibre products. -/
instance restrictFunctor_preservesLimitsOfShape_walkingCospan :
    PreservesLimitsOfShape WalkingCospan S.restrictFunctor where
  preservesLimit {K} := by
    have : PreservesLimit
        (cospan (K.map WalkingCospan.Hom.inl) (K.map WalkingCospan.Hom.inr))
        S.restrictFunctor :=
      preservesLimit_of_preserves_limit_cone (isLimitOpensInfPullbackCone _ _)
        (isLimitMapRestrictFunctorInfPullbackCone _ _)
    exact preservesLimit_of_iso_diagram _ (diagramIsoCospan K).symm

/-- The category of open subsets of `S` has fibre products. -/
instance hasPullback_opens {U V W : S.Opens} (f : U ⟶ W) (g : V ⟶ W) :
    HasPullback f g :=
  ⟨⟨⟨_, isLimitOpensInfPullbackCone f g⟩⟩⟩

end AlgebraicGeometry
