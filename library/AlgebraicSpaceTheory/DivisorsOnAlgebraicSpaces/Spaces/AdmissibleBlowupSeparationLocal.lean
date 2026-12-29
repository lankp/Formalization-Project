/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AdmissibleBlowupSeparationLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.EtalePullbackComponents
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupSeparation
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAffineChartRees
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupExistence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartIdealSheafPreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ZeroScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOpenOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvariantSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SurjectivePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.Divisors.AdmissibleSeparation
public import SchemeTheory.Divisors.ReesComparison
public import SchemeTheory.Divisors.ReesSituationComparison

/-!
# The blowup in a sum of two ideals with nilpotent product splits, étale locally

Let `X` be an algebraic space over a scheme `S`, let `Z₁, Z₂ ⊆ X` be closed subspaces whose sets
of points cover `|X|`, and let `b : X' ⟶ X` be the blowup of `X` in their scheme-theoretic
intersection `Z₁ ∩ Z₂`.  On an étale scheme chart `V ⟶ X` the two closed subspaces are cut out
by sheaves of ideals `ℐ₁`, `ℐ₂` whose product is locally nilpotent, the intersection by
`ℐ₁ + ℐ₂`, and the base change `V ×_X X'` is the scheme blowup of `V` in `ℐ₁ + ℐ₂`, which splits
into two disjoint open pieces by the scheme case of Stacks 080P.

## Main results

* `AlgebraicGeometry.Space.ker_rep_snd_inf`: on a scheme chart the sheaf of ideals cut out by
  the intersection of two closed subspaces is the sum of the two sheaves of ideals.
* `AlgebraicGeometry.Space.subspacePointSet_inf`: the points of the intersection of two closed
  subspaces are the common points.
* `AlgebraicGeometry.Space.isFinitePresentation_inf`: the intersection of two finitely
  presented closed subspaces is finitely presented.

## References

* [Stacks Project, Tag 086F](https://stacks.math.columbia.edu/tag/086F)
* [Stacks Project, Tag 080P](https://stacks.math.columbia.edu/tag/080P)
* [Stacks Project, Tag 085R](https://stacks.math.columbia.edu/tag/085R)
* [Stacks Project, Tag 0CYZ](https://stacks.math.columbia.edu/tag/0CYZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

/-! ### Closed subschemes cut out by ideal sheaves -/

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- A morphism factors through the closed subscheme cut out by `I` exactly when `I` lies in its
kernel. -/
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

/-- Two ideal sheaves cutting out the same subobject are equal. -/
theorem eq_of_mk_subschemeι_eq {I J : X.IdealSheafData}
    (h : Subobject.mk I.subschemeι = Subobject.mk J.subschemeι) : I = J := by
  refine le_antisymm ?_ ?_
  · rw [← J.ker_subschemeι, ← factors_mk_subschemeι_iff, h]
    exact Subobject.mk_factors_self _
  · rw [← I.ker_subschemeι, ← factors_mk_subschemeι_iff, ← h]
    exact Subobject.mk_factors_self _

/-- A closed immersion and the closed subscheme cut out by its kernel are the same subobject. -/
theorem mk_ker_subschemeι {Y : Scheme.{u}} (f : Y ⟶ X)
    [_root_.AlgebraicGeometry.IsClosedImmersion f] :
    Subobject.mk f.ker.subschemeι = Subobject.mk f :=
  Subobject.mk_eq_mk_of_comm _ _ (asIso f.toImage).symm (by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq]
    exact (Scheme.Hom.toImage_imageι f).symm)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### The blowup in a sum splits, read on the relative `Proj` -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Closed subspaces read on a scheme chart -/

/-- The functor of points of a subscheme cut out by the sum of two ideal sheaves is the
intersection of the two functors of points. -/
theorem subschemePoints_mk_sup_subschemeι {U : BigFppfOver B S hS}
    (I J : ((BigFppfOver.toScheme B S hS).obj U).IdealSheafData) :
    subschemePoints B S hS (Subobject.mk (I ⊔ J).subschemeι) =
      subschemePoints B S hS (Subobject.mk I.subschemeι) ⊓
        subschemePoints B S hS (Subobject.mk J.subschemeι) := by
  refine le_antisymm (fun T f hf => ?_) (fun T f hf => ?_)
  · rw [mem_subschemePoints_iff, Scheme.IdealSheafData.factors_mk_subschemeι_iff,
      sup_le_iff] at hf
    exact ⟨(mem_subschemePoints_iff B S hS f).2
        ((Scheme.IdealSheafData.factors_mk_subschemeι_iff _ _).2 hf.1),
      (mem_subschemePoints_iff B S hS f).2
        ((Scheme.IdealSheafData.factors_mk_subschemeι_iff _ _).2 hf.2)⟩
  · obtain ⟨h₁, h₂⟩ := hf
    rw [mem_subschemePoints_iff, Scheme.IdealSheafData.factors_mk_subschemeι_iff] at h₁ h₂ ⊢
    exact sup_le h₁ h₂

/-- The functor of points of the closed subscheme of a scheme chart `b : V ⟶ X` cut out by the
kernel of the base change of a closed immersion `Z ⟶ X` is the inverse image of `Z`. -/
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

/-- The arrow of the subobject cut out by an ideal sheaf is an immersion. -/
private theorem isImmersion_arrow_mk_subschemeι {Y : Scheme.{u}} (K : Y.IdealSheafData) :
    AlgebraicGeometry.IsImmersion (Subobject.mk K.subschemeι).arrow := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk]
  infer_instance

/-- **On a scheme chart, the intersection of two closed subspaces is cut out by the sum of the
two sheaves of ideals.**  For closed subspaces `Z₁, Z₂ ⊆ X` and a morphism `b : V ⟶ X` from a
scheme of the site, the kernel of the base change of `Z₁ ∩ Z₂ ⟶ X` along `b` is the sum of the
kernels of the base changes of `Z₁ ⟶ X` and `Z₂ ⟶ X`. -/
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

/-- **The support of the kernel of a closed subspace on a scheme chart is the inverse image of
its points.**  For a closed immersion `Z ⟶ X` and a morphism `b : V ⟶ X` from a scheme of the
site, a point of `V` lies in the support of the kernel of the base change of `Z ⟶ X` exactly
when its image in `|X|` is a point of `Z`. -/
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

/-! ### The intersection of two closed subspaces -/

/-- **The points of the intersection of two subfunctors are the common points.** -/
theorem subspacePointSet_inf {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (Z₁ Z₂ : Subfunctor X) :
    subspacePointSet B S hS X (Z₁ ⊓ Z₂) =
      subspacePointSet B S hS X Z₁ ∩ subspacePointSet B S hS X Z₂ := by
  refine Set.Subset.antisymm (fun x hx => ⟨range_pointsMap_ι_le B S hS inf_le_left hx,
    range_pointsMap_ι_le B S hS inf_le_right hx⟩) ?_
  rintro x ⟨⟨p₁, rfl⟩, ⟨p₂, hp₂⟩⟩
  have hsq := Subfunctor.isPullback_inf Z₁ Z₂
  obtain ⟨w, -, hw₁⟩ := exists_points_of_isPullback B S hS hsq p₂ p₁ hp₂
  refine ⟨w, ?_⟩
  rw [← Subfunctor.homOfLe_ι (inf_le_left : Z₁ ⊓ Z₂ ≤ Z₁), pointsMap_comp_apply, hw₁]

/-- **The intersection of two closed subspaces, the second of which is finitely presented, is
finitely presented over the first.**  Its inclusion into the first is a base change of the
inclusion of the second. -/
theorem isFinitePresentation_homOfLe_inf_left {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (Z₁ Z₂ : Subfunctor X) (h₁ : IsClosedSubspace B S hS Z₁)
    (h₂ : IsClosedSubspace B S hS Z₂) (h : IsClosedSubspace B S hS (Z₁ ⊓ Z₂))
    (hf₂ : IsFinitePresentation B S hS Z₂.ι) :
    IsFinitePresentation B S hS (Subfunctor.homOfLe (inf_le_left : Z₁ ⊓ Z₂ ≤ Z₁)) :=
  isFinitePresentation_of_isPullback B S hS h.1 h₂.1 h₁.1 hX (Subfunctor.isPullback_inf Z₁ Z₂)
    hf₂

/-- **The intersection of two finitely presented closed subspaces is finitely presented.** -/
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
