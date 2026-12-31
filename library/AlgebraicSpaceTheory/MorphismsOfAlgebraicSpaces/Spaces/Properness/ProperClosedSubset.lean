/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Properness/ProperClosedSubset.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Perfect.ProperClosedSubset
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedFactorThroughClosedSubspace
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicBaseChange
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.AffineSpaceImmersion
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Closed subsets that are proper over the base

Let `f : X ⟶ Y` be a morphism of algebraic spaces that is locally of finite type, and let `T` be a
closed subset of `|X|`. The following are equivalent: the reduced closed subspace on `T` is proper
over `Y`; some closed subspace with support `T` is; every closed subspace with support `T` is.

## References

* [Stacks Project, Tag 0CZC](https://stacks.math.columbia.edu/tag/0CZC)
* [Stacks Project, Tag 0CZE](https://stacks.math.columbia.edu/tag/0CZE)
* [Stacks Project, Tag 03IQ](https://stacks.math.columbia.edu/tag/03IQ)
* [Stacks Project, Tag 03IT](https://stacks.math.columbia.edu/tag/03IT)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The reduced closed subspace on a chart -/

section Chart

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS}
    {φ : yoneda.obj U ⟶ X}
    (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)
    (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)

include hs he in
/-- Let `U ⟶ X` be a surjective étale chart and let `Z` be the reduced closed subspace on `T`. Then
`Z ×_X U` is a scheme, and its morphism to `U` is a closed immersion. -/
theorem exists_isPullback_closedImmersion_reducedChart (T : Set (points B S hS X))
    (hT : IsClosed T) :
    ∃ (V : BigFppfOver B S hS) (i : V ⟶ U)
      (k : yoneda.obj V ⟶ (reducedClosedSubspaceOfChart B S hS φ T hT).toFunctor),
      _root_.AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map i) ∧
        IsPullback k (yoneda.map i) (reducedClosedSubspaceOfChart B S hS φ T hT).ι φ := by
  obtain ⟨V, i, e, hei⟩ := exists_presentation B S hS (atlasReducedSubscheme B S hS φ T hT)
    (isImmersion_arrow_atlasReducedSubscheme B S hS φ T hT)
  obtain ⟨k, hk⟩ := exists_isPullback_yoneda_presentation B S hS hs
    (atlasReducedSubscheme B S hS φ T hT)
    (isInvariantSubscheme_atlasReducedSubscheme B S hS hs he T hT) i e hei
  refine ⟨V, i, k, ?_, hk⟩
  have _hri : MorphismProperty.RespectsIso
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u}) :=
    _root_.AlgebraicGeometry.IsClosedImmersion.respectsIso
  rw [← hei]
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u}) e.hom
    (atlasReducedSubscheme B S hS φ T hT).arrow).2
    (isClosedImmersion_arrow_atlasReducedSubscheme B S hS φ T hT)

include hs he in
/-- The inclusion of the reduced closed subspace defined by a chart is locally of finite type. -/
theorem isLocallyOfFiniteType_ι_reducedClosedSubspaceOfChart (hX : IsAlgebraicSpace B S hS X)
    (T : Set (points B S hS X)) (hT : IsClosed T) :
    IsLocallyOfFiniteType B S hS (reducedClosedSubspaceOfChart B S hS φ T hT).ι := by
  obtain ⟨V, i, k, hci, hk⟩ :=
    exists_isPullback_closedImmersion_reducedChart B S hS hs he T hT
  have hstabs := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  have hstabe := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  refine (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS
    (@AlgebraicGeometry.LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget
    (isAlgebraicSpace_reducedClosedSubspaceOfChart B S hS hs he hX T hT) hX
    (reducedClosedSubspaceOfChart B S hS φ T hT).ι).2
    ⟨V, U, k, φ, i, MorphismProperty.of_isPullback hk.flip he, he,
      MorphismProperty.of_isPullback hk.flip hs, hk.w.symm, ?_⟩
  have _hci : _root_.AlgebraicGeometry.IsClosedImmersion
    ((BigFppfOver.toScheme B S hS).map i) := hci
  exact inferInstance

include hs he in
/-- The inclusion of the reduced closed subspace defined by a chart is universally closed. -/
theorem universallyClosed_ι_reducedClosedSubspaceOfChart (hX : IsAlgebraicSpace B S hS X)
    (T : Set (points B S hS X)) (hT : IsClosed T) :
    UniversallyClosed B S hS (reducedClosedSubspaceOfChart B S hS φ T hT).ι := by
  obtain ⟨V, i, k, hci, hk⟩ :=
    exists_isPullback_closedImmersion_reducedChart B S hS hs he T hT
  have hR : IsAlgebraicSpace B S hS (reducedClosedSubspaceOfChart B S hS φ T hT).toFunctor :=
    isAlgebraicSpace_reducedClosedSubspaceOfChart B S hS hs he hX T hT
  refine universallyClosed_of_etale_atlas B S hS hX
    (reducedClosedSubspaceOfChart B S hS φ T hT).ι U φ
    (isSurjective_of_presheafSurjective B S hS φ hs)
    ((isEtale_iff_presheaf_of_yoneda B S hS φ).2 he) ?_
  have hUCi : UniversallyClosed B S hS (yoneda.map i) :=
    universallyClosed_of_isClosedImmersion B S hS (isAlgebraicSpace_yoneda B S hS V)
      (isAlgebraicSpace_yoneda B S hS U) (yoneda.map i)
      (presheaf_yoneda_map_of_inverseImage B S hS inferInstance i hci)
  have hP : IsAlgebraicSpace B S hS
      (pullback φ (reducedClosedSubspaceOfChart B S hS φ T hT).ι) :=
    isAlgebraicSpace_pullback B S hS φ (reducedClosedSubspaceOfChart B S hS φ T hT).ι
      (isAlgebraicSpace_yoneda B S hS U) hR hX
  have heq : hk.flip.isoPullback.inv ≫ yoneda.map i =
      pullback.fst φ (reducedClosedSubspaceOfChart B S hS φ T hT).ι := by
    rw [Iso.inv_comp_eq]
    exact hk.flip.isoPullback_hom_fst.symm
  rw [← heq]
  exact universallyClosed_comp B S hS (isAlgebraicSpace_yoneda B S hS V)
    (isAlgebraicSpace_yoneda B S hS U) _ _ (universallyClosed_of_isIso B S hS _) hUCi

end Chart

/-! ### The inclusion of a reduced closed subspace is proper -/

section Inclusion

variable {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The inclusion of the reduced closed subspace on a closed subset is locally of finite type. -/
theorem isLocallyOfFiniteType_ι_reducedClosedSubspace (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) (T : Set (points B S hS X)) (hT : IsClosed T) :
    IsLocallyOfFiniteType B S hS (reducedClosedSubspace B S hS X hX T hT).ι :=
  isLocallyOfFiniteType_ι_reducedClosedSubspaceOfChart B S hS
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).1
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).2 hX T hT

/-- The inclusion of the reduced closed subspace on a closed subset is universally closed. -/
theorem universallyClosed_ι_reducedClosedSubspace (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) (T : Set (points B S hS X)) (hT : IsClosed T) :
    UniversallyClosed B S hS (reducedClosedSubspace B S hS X hX T hT).ι :=
  universallyClosed_ι_reducedClosedSubspaceOfChart B S hS
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).1
    (Classical.choose_spec (Classical.choose_spec hX.exists_atlas)).2 hX T hT

/-- Let `Z` be the reduced closed subspace of `X` on a closed subset, and let its inclusion factor
through a monomorphism `W ⟶ X`. Then `Z ⟶ W` is proper. -/
theorem isProper_of_comp_eq_ι_reducedClosedSubspace (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) (hW : IsAlgebraicSpace B S hS W)
    (T : Set (points B S hS X)) (hT : IsClosed T) (n : W ⟶ X) (hn : Mono n)
    (v : (reducedClosedSubspace B S hS X hX T hT).toFunctor ⟶ W)
    (hv : v ≫ n = (reducedClosedSubspace B S hS X hX T hT).ι) :
    IsProper B S hS v := by
  have hRalg : IsAlgebraicSpace B S hS (reducedClosedSubspace B S hS X hX T hT).toFunctor :=
    isAlgebraicSpace_reducedClosedSubspace B S hS X hX T hT
  have hmc : Mono (v ≫ n) := by rw [hv]; infer_instance
  have hUC : UniversallyClosed B S hS v :=
    universallyClosed_of_comp_of_isSeparated B S hS hRalg hW hX v n
      (by rw [hv]; exact universallyClosed_ι_reducedClosedSubspace B S hS X hX T hT)
      (isSeparated_of_mono B S hS n hn)
  exact ⟨isSeparated_of_mono B S hS v (mono_of_mono v n),
    ⟨isLocallyOfFiniteType_of_comp B S hS hRalg hW hX v n
      (by rw [hv]; exact isLocallyOfFiniteType_ι_reducedClosedSubspace B S hS X hX T hT),
      isQuasiCompact_of_universallyClosed B S hS hRalg hW v hUC⟩, hUC⟩

/-- The inclusion of the reduced closed subspace on a closed subset is proper. -/
theorem isProper_ι_reducedClosedSubspace (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) (T : Set (points B S hS X)) (hT : IsClosed T) :
    IsProper B S hS (reducedClosedSubspace B S hS X hX T hT).ι :=
  isProper_of_comp_eq_ι_reducedClosedSubspace B S hS X hX hX T hT (𝟙 X) inferInstance _
    (Category.comp_id _)

end Inclusion

/-! ### Closed subspaces with the same support -/

section Support

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `W` be a subspace of `X` that is proper over `Y` and contains the reduced closed subspace on
`T`. Then `T` is proper over `Y`. -/
theorem isProperOver_of_isProper_ι_comp (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (T : Set (points B S hS X)) (hT : IsClosed T) (W : Subfunctor X)
    (hW : IsAlgebraicSpace B S hS W.toFunctor) (hWproper : IsProper B S hS (W.ι ≫ f))
    (v : (reducedClosedSubspace B S hS X hX T hT).toFunctor ⟶ W.toFunctor)
    (hv : v ≫ W.ι = (reducedClosedSubspace B S hS X hX T hT).ι) :
    IsProperOver B S hS hX hY f hf T hT := by
  have h := isProper_comp B S hS
    (isAlgebraicSpace_reducedClosedSubspace B S hS X hX T hT) hW hY v (W.ι ≫ f)
    (isProper_of_comp_eq_ι_reducedClosedSubspace B S hS X hX hW T hT W.ι inferInstance v hv)
    hWproper
  rwa [← Category.assoc, hv] at h

/-- The reduced closed subspace on `T` is contained in every closed subspace with support `T`. -/
theorem exists_lift_reducedClosedSubspace_of_range_pointsMap_eq (hX : IsAlgebraicSpace B S hS X)
    (T : Set (points B S hS X)) (hT : IsClosed T) (Z : Subfunctor X)
    (hZ : IsClosedSubspace B S hS Z)
    (hZT : Set.range (pointsMap B S hS Z.toFunctor Z.ι) = T) :
    ∃ g : (reducedClosedSubspace B S hS X hX T hT).toFunctor ⟶ Z.toFunctor,
      g ≫ Z.ι = (reducedClosedSubspace B S hS X hX T hT).ι := by
  refine (exists_lift_closedSubspace_iff_pointsMap_range_subset B S hS hX
    (isAlgebraicSpace_reducedClosedSubspace B S hS X hX T hT) Z hZ
    (hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS X hX T hT) _).2 ?_
  rw [range_pointsMap_ι_reducedClosedSubspace, hZT]

/-- A morphism `Z ⟶ W` of subsheaves of `X` is surjective if every point of `W` is one of `Z`. -/
private theorem isSurjective_of_comp_ι_eq {Z W : Subfunctor X} (g : Z.toFunctor ⟶ W.toFunctor)
    (hg : g ≫ W.ι = Z.ι) (h : Set.range (pointsMap B S hS _ W.ι) ⊆
      Set.range (pointsMap B S hS _ Z.ι)) : IsSurjective B S hS g := by
  intro p
  obtain ⟨r, hr⟩ := h ⟨p, rfl⟩
  exact ⟨r, pointsMap_injective_of_mono B S hS W.ι (by rw [← pointsMap_comp_apply, hg, hr])⟩

/-- If one closed subspace with support `T` is proper over `Y`, then so is every other. -/
theorem isProper_ι_comp_of_isProper_ι_comp (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (T : Set (points B S hS X)) (hT : IsClosed T)
    (Z : Subfunctor X) (hZ : IsClosedSubspace B S hS Z)
    (hZT : Set.range (pointsMap B S hS Z.toFunctor Z.ι) = T)
    (hZproper : IsProper B S hS (Z.ι ≫ f))
    (W : Subfunctor X) (hW : IsClosedSubspace B S hS W)
    (hWT : Set.range (pointsMap B S hS W.toFunctor W.ι) = T) :
    IsProper B S hS (W.ι ≫ f) := by
  set R := reducedClosedSubspace B S hS X hX T hT with hRdef
  have hRalg : IsAlgebraicSpace B S hS R.toFunctor :=
    isAlgebraicSpace_reducedClosedSubspace B S hS X hX T hT
  obtain ⟨gZ, hgZ⟩ :=
    exists_lift_reducedClosedSubspace_of_range_pointsMap_eq B S hS hX T hT Z hZ hZT
  obtain ⟨gW, hgW⟩ :=
    exists_lift_reducedClosedSubspace_of_range_pointsMap_eq B S hS hX T hT W hW hWT
  have hRproper : IsProper B S hS (R.ι ≫ f) :=
    isProperOver_of_isProper_ι_comp B S hS hX hY f hf T hT Z hZ.1 hZproper gZ hgZ
  have hcomp : gW ≫ (W.ι ≫ f) = R.ι ≫ f := by rw [← Category.assoc, hgW]
  have hsurj : IsSurjective B S hS gW := isSurjective_of_comp_ι_eq B S hS gW hgW
    (by rw [hWT, range_pointsMap_ι_reducedClosedSubspace])
  have hgWproper : IsProper B S hS gW :=
    isProper_of_comp_eq_ι_reducedClosedSubspace B S hS X hX hW.1 T hT W.ι inferInstance gW hgW
  have hsep : IsSeparated B S hS (W.ι ≫ f) :=
    isSeparated_of_isSurjective_of_universallyClosed B S hS hRalg hW.1 hY gW (W.ι ≫ f)
      hsurj hgWproper.2.2 (by rw [hcomp]; exact hRproper.1)
  have hloc : IsLocallyOfFiniteType B S hS (W.ι ≫ f) :=
    isLocallyOfFiniteType_comp B S hS hW.1 hX hY W.ι f
      (isLocallyOfFiniteType_of_isClosedImmersion B S hS W.ι hW.2) hf
  have hqc : IsQuasiCompact B S hS (W.ι ≫ f) :=
    isQuasiCompact_of_comp_surjective B S hS hRalg hW.1 hY gW (R.ι ≫ f) (W.ι ≫ f)
      hcomp.symm hsurj hRproper.2.1.2
  exact isProper_of_isSurjective_comp B S hS gW (W.ι ≫ f)
    (by rw [hcomp]; exact hRproper.2.2) hsurj hsep ⟨hloc, hqc⟩

end Support

/-! ### The equivalences -/

section Equivalences

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f : X ⟶ Y` be locally of finite type and let `T` be a closed subset of `|X|`. Then `T` is
proper over `Y` if and only if some closed subspace with support `T` is proper over `Y`. -/
@[stacks 0CZC "conditions (1) and (2)", ega "II 5.4.10" "indep. of subscheme"]
theorem isProper_reducedClosedSubspace_iff_exists (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (T : Set (points B S hS X)) (hT : IsClosed T) :
    IsProperOver B S hS hX hY f hf T hT ↔
      ∃ (Z : Subfunctor X) (_ : IsClosedSubspace B S hS Z),
        Set.range (pointsMap B S hS Z.toFunctor Z.ι) = T ∧ IsProper B S hS (Z.ι ≫ f) := by
  have hclT := isClosedSubspace_reducedClosedSubspace B S hS X hX T hT
  exact ⟨fun hR ↦ ⟨reducedClosedSubspace B S hS X hX T hT, hclT,
      range_pointsMap_ι_reducedClosedSubspace B S hS X hX T hT, hR⟩,
    fun ⟨Z, hZ, hZT, hZproper⟩ ↦
      isProper_ι_comp_of_isProper_ι_comp B S hS hX hY f hf T hT Z hZ hZT hZproper
        (reducedClosedSubspace B S hS X hX T hT) hclT
        (range_pointsMap_ι_reducedClosedSubspace B S hS X hX T hT)⟩

/-- Let `f : X ⟶ Y` be locally of finite type and let `T` be a closed subset of `|X|`. Some closed
subspace with support `T` is proper over `Y` if and only if every one is. -/
@[stacks 0CZC "conditions (2) and (3)", ega "II 5.4.10" "indep. of subscheme"]
theorem exists_isProper_closedSubspace_iff_forall (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f)
    (T : Set (points B S hS X)) (hT : IsClosed T) :
    (∃ (Z : Subfunctor X) (_ : IsClosedSubspace B S hS Z),
        Set.range (pointsMap B S hS Z.toFunctor Z.ι) = T ∧ IsProper B S hS (Z.ι ≫ f)) ↔
      ∀ (Z : Subfunctor X) (_ : IsClosedSubspace B S hS Z),
        Set.range (pointsMap B S hS Z.toFunctor Z.ι) = T → IsProper B S hS (Z.ι ≫ f) := by
  have hclT := isClosedSubspace_reducedClosedSubspace B S hS X hX T hT
  exact ⟨fun ⟨Z, hZ, hZT, hZproper⟩ W hW hWT ↦
      isProper_ι_comp_of_isProper_ι_comp B S hS hX hY f hf T hT Z hZ hZT hZproper W hW hWT,
    fun hall ↦ ⟨reducedClosedSubspace B S hS X hX T hT, hclT,
      range_pointsMap_ι_reducedClosedSubspace B S hS X hX T hT,
      hall _ hclT (range_pointsMap_ι_reducedClosedSubspace B S hS X hX T hT)⟩⟩

end Equivalences

end AlgebraicGeometry.Space

end
