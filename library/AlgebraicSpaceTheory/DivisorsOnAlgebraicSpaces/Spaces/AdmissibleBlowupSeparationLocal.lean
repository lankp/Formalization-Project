/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AdmissibleBlowupSeparationLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.WeilDivisor
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.PreimagePointSet
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupSeparation
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAffineChartRees
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAnyCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ReesProjBaseChangeComposition
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartIdealSheafPreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Chow.IntegralClosedSubspaceMaps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.TensorProduct.LocalAlgebra
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.Descent.AssociatedModule.OpenRestriction
public import SchemeTheory.Descent.AssociatedModule.Quasicoherence
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.AdmissibleSeparation
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.BaseChange

/-!
# The intersection of two closed subspaces, on a chart

On a scheme chart of an algebraic space the intersection of two closed subspaces is cut out by the
sum of their ideals, and the support of the ideal of a closed subspace is the inverse image of its
points.

## Main results

* `AlgebraicGeometry.Space.ker_rep_snd_inf`: the ideal of an intersection on a chart is the sum of
  the ideals.
* `AlgebraicGeometry.Space.mem_support_ker_rep_snd_iff`: the support of the ideal of a closed
  subspace on a chart.
* `AlgebraicGeometry.Space.subspacePointSet_inf`: the points of an intersection are the common
  points.
* `AlgebraicGeometry.Space.isFinitePresentation_inf`: the intersection of two closed subspaces of
  finite presentation is of finite presentation.

## References

* [Stacks Project, Tag 086F](https://stacks.math.columbia.edu/tag/086F)
* [Stacks Project, Tag 0CYZ](https://stacks.math.columbia.edu/tag/0CYZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- A morphism factors through the closed subscheme of `I` exactly when `I` lies in its kernel. -/
theorem factors_mk_subschemeι_iff (I : X.IdealSheafData) {T : Scheme.{u}} (f : T ⟶ X) :
    (Subobject.mk I.subschemeι).Factors f ↔ I ≤ f.ker := by
  constructor
  · intro h
    have hf : (Subobject.mk I.subschemeι).factorThru f h ≫
        (Subobject.mk I.subschemeι).arrow = f := Subobject.factorThru_arrow _ _ _
    have hk : (Subobject.mk I.subschemeι).arrow.ker = I := by
      rw [← Subobject.underlyingIso_hom_comp_eq_mk, Hom.ker_comp_of_isIso, I.ker_subschemeι]
    calc I = (Subobject.mk I.subschemeι).arrow.ker := hk.symm
      _ ≤ f.ker := hf ▸ Hom.le_ker_comp _ _
  · intro h
    have hI : I.subschemeι.ker ≤ f.ker := I.ker_subschemeι.le.trans h
    rw [← _root_.AlgebraicGeometry.IsClosedImmersion.lift_fac I.subschemeι f hI]
    exact Subobject.factors_of_factors_right _ (Subobject.mk_factors_self _)

/-- Two ideal sheaves with the same closed subscheme are equal. -/
theorem eq_of_mk_subschemeι_eq {I J : X.IdealSheafData}
    (h : Subobject.mk I.subschemeι = Subobject.mk J.subschemeι) : I = J := by
  refine le_antisymm ?_ ?_
  · rw [← J.ker_subschemeι, ← factors_mk_subschemeι_iff, h]
    exact Subobject.mk_factors_self _
  · rw [← I.ker_subschemeι, ← factors_mk_subschemeι_iff, ← h]
    exact Subobject.mk_factors_self _

/-- A closed immersion and the closed subscheme of its kernel are the same subobject. -/
theorem mk_ker_subschemeι {Y : Scheme.{u}} (f : Y ⟶ X)
    [_root_.AlgebraicGeometry.IsClosedImmersion f] :
    Subobject.mk f.ker.subschemeι = Subobject.mk f :=
  Subobject.mk_eq_mk_of_comm _ _ (asIso f.toImage).symm (by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq]
    exact (Scheme.Hom.toImage_imageι f).symm)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The functor of points of the closed subscheme of a sum of two ideal sheaves is the intersection
of their functors of points. -/
theorem subschemePoints_mk_sup_subschemeι {U : BigFppfOver B S hS}
    (I J : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData) :
    subschemePoints B S hS (Subobject.mk (I ⊔ J).subschemeι) =
      subschemePoints B S hS (Subobject.mk I.subschemeι) ⊓
        subschemePoints B S hS (Subobject.mk J.subschemeι) := by
  refine le_antisymm (fun T f hf ↦ ?_) (fun T f hf ↦ ?_)
  · rw [mem_subschemePoints_iff, Scheme.IdealSheafData.factors_mk_subschemeι_iff,
      sup_le_iff] at hf
    exact ⟨(mem_subschemePoints_iff B S hS f).2
        ((Scheme.IdealSheafData.factors_mk_subschemeι_iff _ _).2 hf.1),
      (mem_subschemePoints_iff B S hS f).2
        ((Scheme.IdealSheafData.factors_mk_subschemeι_iff _ _).2 hf.2)⟩
  · obtain ⟨h₁, h₂⟩ := hf
    rw [mem_subschemePoints_iff, Scheme.IdealSheafData.factors_mk_subschemeι_iff] at h₁ h₂ ⊢
    exact sup_le h₁ h₂

/-- Let `Z ⟶ X` be a closed immersion and `b : V ⟶ X` a morphism from a scheme.  The functor of
points of the closed subscheme of `V` cut out by the kernel of `Z ×_X V ⟶ V` is the inverse image of
`Z`. -/
theorem subschemePoints_mk_ker_rep_snd {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (Z : Subfunctor X)
    (hZ : IsClosedImmersion B S hS Z.ι) {V : BigFppfOver B S hS} (b : yoneda.obj V ⟶ X) :
    subschemePoints B S hS (Subobject.mk
        ((BigFppfOver.toScheme B S hS).map (hZ.rep.snd b)).ker.subschemeι) = Z.preimage b := by
  have : AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hZ.rep.snd b)) := hZ.property_snd b
  rw [Scheme.IdealSheafData.mk_ker_subschemeι,
    subschemePoints_eq_range B S hS (hZ.rep.snd b) (Subobject.underlyingIso _).symm
      (Subobject.underlyingIso_arrow _),
    range_yoneda_snd_eq_preimage]

/-- The arrow of the subobject of an ideal sheaf is an immersion. -/
private theorem isImmersion_arrow_mk_subschemeι {Y : Scheme.{u}} (K : Y.IdealSheafData) :
    AlgebraicGeometry.IsImmersion (Subobject.mk K.subschemeι).arrow := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk]
  infer_instance

/-- Let `Z₁` and `Z₂` be closed subspaces of `X` and `b : V ⟶ X` a morphism from a scheme.  The
ideal of `Z₁ ∩ Z₂` on `V` is the sum of the ideals of `Z₁` and `Z₂`. -/
theorem ker_rep_snd_inf {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (Z₁ Z₂ : Subfunctor X)
    (h₁ : IsClosedImmersion B S hS Z₁.ι) (h₂ : IsClosedImmersion B S hS Z₂.ι)
    (h : IsClosedImmersion B S hS (Z₁ ⊓ Z₂).ι) {V : BigFppfOver B S hS}
    (b : yoneda.obj V ⟶ X) :
    ((BigFppfOver.toScheme B S hS).map (h.rep.snd b)).ker =
      ((BigFppfOver.toScheme B S hS).map (h₁.rep.snd b)).ker ⊔
        ((BigFppfOver.toScheme B S hS).map (h₂.rep.snd b)).ker := by
  refine Scheme.IdealSheafData.eq_of_mk_subschemeι_eq (subschemePoints_injective B S hS
    (isImmersion_arrow_mk_subschemeι _) (isImmersion_arrow_mk_subschemeι _) ?_)
  rw [subschemePoints_mk_ker_rep_snd B S hS (Z₁ ⊓ Z₂) h b, subschemePoints_mk_sup_subschemeι,
    subschemePoints_mk_ker_rep_snd B S hS Z₁ h₁ b, subschemePoints_mk_ker_rep_snd B S hS Z₂ h₂ b]
  rfl

/-- Let `Z` be a closed subspace of `X` and `b : V ⟶ X` a morphism from a scheme.  A point of `V`
lies in the support of the ideal of `Z` on `V` exactly when its image is a point of `Z`. -/
theorem mem_support_ker_rep_snd_iff {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (Z : Subfunctor X)
    (hZ : IsClosedImmersion B S hS Z.ι) {V : BigFppfOver B S hS} (b : yoneda.obj V ⟶ X)
    (v : points B S hS (yoneda.obj V)) :
    pointsToScheme B S hS V v ∈
        ((BigFppfOver.toScheme B S hS).map (hZ.rep.snd b)).ker.support ↔
      pointsMap B S hS _ b v ∈ subspacePointSet B S hS X Z := by
  have : AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (hZ.rep.snd b)) := hZ.property_snd b
  have hsupp : (((BigFppfOver.toScheme B S hS).map (hZ.rep.snd b)).ker.support : Set _) =
      Set.range ((BigFppfOver.toScheme B S hS).map (hZ.rep.snd b)) := by
    rw [Scheme.Hom.support_ker]
    exact (Scheme.Hom.isClosedEmbedding _).isClosed_range.closure_eq
  have hsq := hZ.rep.isPullback b
  rw [← SetLike.mem_coe, hsupp]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := (bijective_pointsToScheme B S hS _).2 y
    rw [← pointsToScheme_pointsMap_yoneda] at hy
    rw [← (bijective_pointsToScheme B S hS V).1 hy, ← pointsMap_comp_apply, ← hsq.w,
      pointsMap_comp_apply]
    exact Set.mem_range_self _
  · rintro ⟨c, hc⟩
    obtain ⟨w, hw₁, hw₂⟩ := exists_points_of_isPullback B S hS hsq c v hc
    refine ⟨pointsToScheme B S hS _ w, ?_⟩
    rw [← pointsToScheme_pointsMap_yoneda, hw₂]

/-- The points of the intersection of two subfunctors are the common points. -/
theorem subspacePointSet_inf {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (Z₁ Z₂ : Subfunctor X) :
    subspacePointSet B S hS X (Z₁ ⊓ Z₂) =
      subspacePointSet B S hS X Z₁ ∩ subspacePointSet B S hS X Z₂ := by
  refine Set.Subset.antisymm (fun x hx ↦ ⟨range_pointsMap_ι_subset_of_le B S hS inf_le_left hx,
    range_pointsMap_ι_subset_of_le B S hS inf_le_right hx⟩) ?_
  rintro x ⟨⟨p₁, rfl⟩, ⟨p₂, hp₂⟩⟩
  have hsq := Subfunctor.isPullback_inf Z₁ Z₂
  obtain ⟨w, -, hw₁⟩ := exists_points_of_isPullback B S hS hsq p₂ p₁ hp₂
  refine ⟨w, ?_⟩
  rw [← Subfunctor.homOfLe_ι (inf_le_left : Z₁ ⊓ Z₂ ≤ Z₁), pointsMap_comp_apply, hw₁]

/-- If the closed subspace `Z₂` is of finite presentation, then `Z₁ ∩ Z₂` is of finite presentation
over `Z₁`. -/
theorem isFinitePresentation_homOfLe_inf_left {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (Z₁ Z₂ : Subfunctor X) (h₁ : IsClosedSubspace B S hS Z₁)
    (h₂ : IsClosedSubspace B S hS Z₂) (h : IsClosedSubspace B S hS (Z₁ ⊓ Z₂))
    (hf₂ : IsFinitePresentation B S hS Z₂.ι) :
    IsFinitePresentation B S hS (Subfunctor.homOfLe (inf_le_left : Z₁ ⊓ Z₂ ≤ Z₁)) :=
  isFinitePresentation_of_isPullback B S hS h.1 h₂.1 h₁.1 hX (Subfunctor.isPullback_inf Z₁ Z₂)
    hf₂

/-- The intersection of two closed subspaces of finite presentation is of finite presentation. -/
theorem isFinitePresentation_inf {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (Z₁ Z₂ : Subfunctor X) (h₁ : IsClosedSubspace B S hS Z₁)
    (h₂ : IsClosedSubspace B S hS Z₂) (h : IsClosedSubspace B S hS (Z₁ ⊓ Z₂))
    (hf₁ : IsFinitePresentation B S hS Z₁.ι) (hf₂ : IsFinitePresentation B S hS Z₂.ι) :
    IsFinitePresentation B S hS (Z₁ ⊓ Z₂).ι := by
  rw [← Subfunctor.homOfLe_ι (inf_le_left : Z₁ ⊓ Z₂ ≤ Z₁)]
  exact isFinitePresentation_comp B S hS h.1 h₁.1 hX _ _
    (isFinitePresentation_homOfLe_inf_left B S hS hX Z₁ Z₂ h₁ h₂ h hf₂) hf₁

end AlgebraicGeometry.Space

end
