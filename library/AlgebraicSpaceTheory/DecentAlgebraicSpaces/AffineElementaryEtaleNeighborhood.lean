/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/AffineElementaryEtaleNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionSurjectiveOnPointsIso
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnectedFiniteSeparable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.BoundedPointFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.DecentOpenSubspace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartNeighborhood
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.Strata
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidueField
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImageRepresentableInduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartFinitePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientSeparated
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.Proper.QuasiSeparated
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.TopologiesOnSchemes.ResidueFieldInBigSite

/-!
# Affine elementary étale neighborhoods in a decent algebraic space

Every point `x` of a decent algebraic space `X` has an étale neighborhood `(U, u)` with `U` affine,
such that `u` is the only point over `x` and has the same residue field.

## Main results

* `AlgebraicGeometry.Space.exists_affine_elementaryEtaleNeighborhood`: the statement above
  (Stacks 0BBP).

## Implementation notes

By `AlgebraicGeometry.Space.exists_schemeStratification_quasiCompactPoint_mem_stratum`
([Stacks, Tag 0BBN]) a quasi-compact open subspace of `X` has a chain of open subspaces with an
étale morphism `f : V ⟶ U'` from a scheme to each member `U'` that is an isomorphism over the closed
stratum `T ⊆ U'`.  If `x` lies in `T`, then `V` has exactly one point `v` over `x`, and `U` is an
affine open neighborhood of `v`.

## References

* [Stacks Project, Tag 0BBN](https://stacks.math.columbia.edu/tag/0BBN)
* [Stacks Project, Tag 0BBP](https://stacks.math.columbia.edu/tag/0BBP)
* [Stacks Project, Tag 0BGU](https://stacks.math.columbia.edu/tag/0BGU)
* [Stacks Project, Tag 0EMW](https://stacks.math.columbia.edu/tag/0EMW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An isomorphism between the spectra of two fields is given by an isomorphism of the fields. -/
private theorem exists_bijective_ringHom_of_iso {k K : Type u} [Field k] [Field K]
    (i : Spec (.of K) ≅ Spec (.of k)) :
    ∃ φ : k →+* K, Function.Bijective φ ∧ i.hom = Spec.map (CommRingCat.ofHom φ) :=
  ⟨(Spec.preimage i.hom).hom, isIso_SpecMap_iff.1 (by rw [Spec.map_preimage]; infer_instance),
    (Spec.map_preimage i.hom).symm⟩

/-- **Stacks 0EMW** for an elementary étale neighborhood `(U, u)` of a point `x` of a decent
algebraic space `X`: the residue field of `X` at `x` is isomorphic to `κ(u)`, over `X`. -/
private theorem exists_bijective_residueFieldHom_of_elementaryEtaleNeighborhood
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hDecent : IsDecentSpace B S hS X) (x : points B S hS X)
    (E : ElementaryEtaleNeighborhood B S hS X hX x) :
    ∃ φ : residueField B S hS X hDecent x →+* E.scheme.left.1.residueField E.point,
      Function.Bijective φ ∧
        ∃ g : residueFieldObject B S hS E.scheme E.point E.residueField_contained ⟶
            (residueFieldRepresentative B S hS X hDecent x).1.siteObject B S hS X,
          B.inclusion.map g.left = Spec.map (CommRingCat.ofHom φ) ∧
            yoneda.map g ≫ residueFieldMorphism B S hS X hDecent x =
              yoneda.map (residueFieldMap B S hS E.scheme E.point
                E.residueField_contained) ≫ E.toSpace := by
  let q : FieldValuedPoint B S hS (yoneda.obj E.scheme) :=
    ⟨E.scheme.left.1.residueField E.point, E.residueField_contained,
      E.scheme.left.1.fromSpecResidueField E.point ≫ E.scheme.hom.1,
      residueFieldMap B S hS E.scheme E.point E.residueField_contained⟩
  have hq : fieldMorphism B S hS X (q.map B S hS _ E.toSpace) =
      yoneda.map (residueFieldMap B S hS E.scheme E.point E.residueField_contained) ≫ E.toSpace :=
    fieldMorphism_map B S hS _ E.toSpace q
  obtain ⟨e, he, -⟩ := residueFieldRepresentative_unique B S hS X hX hDecent x
    (q.map B S hS _ E.toSpace) ((pointsMap_class B S hS _ _ q).symm.trans E.map_point)
    (hq ▸ E.mono_residueField)
  let i := Yoneda.fullyFaithful.preimageIso e
  obtain ⟨φ, hφ, h⟩ := exists_bijective_ringHom_of_iso
    ((BigFppfOver.toScheme B S hS).mapIso i).symm
  have hi : yoneda.map i.inv = e.inv := Yoneda.fullyFaithful.map_preimage e.inv
  exact ⟨φ, hφ, i.inv, h, (congrArg (· ≫ residueFieldMorphism B S hS X hDecent x) hi).trans
    (((Iso.inv_comp_eq e).2 he.symm).trans hq)⟩

/-- Every point `x` of a decent algebraic space `X` lies in a closed subspace `T` of an algebraic
space `U` étale over `X` by a monomorphism `k : U ⟶ X`, and there is an étale morphism `f : V ⟶ U`
from a scheme that is an isomorphism over `T` (Stacks 0BBN). -/
private theorem exists_etale_isIso_over_closedSubspace {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hDecent : IsDecentSpace B S hS X) (x : points B S hS X) :
    ∃ (U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (k : U ⟶ X) (T : Subfunctor U) (V : BigFppfOver B S hS)
      (f : yoneda.obj V ⟶ U) (z : points B S hS T.toFunctor), IsAlgebraicSpace B S hS U ∧ Mono k ∧
      IsEtale B S hS k ∧ IsClosedSubspace B S hS T ∧ IsEtale B S hS f ∧ IsIso (pullback.fst T.ι f) ∧
      pointsMap B S hS _ k (pointsMap B S hS _ T.ι z) = x := by
  obtain ⟨G, hG, hGqc, ⟨y, rfl⟩, -⟩ := exists_isQuasiCompactSpace_isOpenSubspace_range_subset
    B S hS hX Set.univ isOpen_univ x (Set.mem_univ x)
  obtain ⟨q, hq, -, hqc⟩ := isDecentSpace_of_isOpenSubspace B S hS hX hDecent hG y
  obtain ⟨strat, h⟩ := exists_schemeStratification_quasiCompactPoint_mem_stratum B S hS _ hG.1 hGqc
  obtain ⟨n, z, rfl⟩ := h y q hq hqc
  have hU := strat.isOpenSubspace_openPart n
  refine ⟨_, (strat.openPart n).ι ≫ G.ι, strat.stratum n, strat.chart n, strat.chartHom n, z, hU.1,
    mono_comp' (mono_of_isOpenImmersion B S hS _ hU.2) (mono_of_isOpenImmersion B S hS _ hG.2),
    isEtale_comp B S hS (isEtale_of_isOpenImmersion B S hS hU.2)
      (isEtale_of_isOpenImmersion B S hS hG.2),
    strat.isClosedSubspace_stratum n, strat.isEtale_chartHom n, strat.isIso_pullback_stratum n, ?_⟩
  simp only [pointsMap_comp_apply]

section ClosedSubspace

variable {U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (T : Subfunctor U) {V : BigFppfOver B S hS}
  (f : yoneda.obj V ⟶ U) [IsIso (pullback.fst T.ι f)]

/-- If `f : V ⟶ U` is an isomorphism over a subspace `T`, then every point of `T` is the image of
exactly one point of `V`. -/
private theorem existsUnique_pointsMap_eq_of_isIso_pullback_fst (z : points B S hS T.toFunctor) :
    ∃! v, pointsMap B S hS _ f v = pointsMap B S hS _ T.ι z := by
  have h := IsPullback.of_hasPullback T.ι f
  refine ⟨pointsMap B S hS _ (inv (pullback.fst T.ι f) ≫ pullback.snd T.ι f) z, ?_, fun v hv ↦ ?_⟩
  · change pointsMap B S hS _ f _ = _
    rw [← pointsMap_comp_apply, Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  · obtain ⟨w, rfl, rfl⟩ := exists_points_of_isPullback B S hS h z v hv.symm
    rw [← pointsMap_comp_apply, IsIso.hom_inv_id_assoc]

/-- Let `f : V ⟶ U` be an isomorphism over a closed subspace `T`, and `c : D ⟶ V` a monomorphism
from a reduced scheme whose points lie over `T`.  Then `c ≫ f` is a monomorphism. -/
private theorem mono_comp_of_isIso_pullback_fst (hU : IsAlgebraicSpace B S hS U)
    (hT : IsClosedSubspace B S hS T) {D : BigFppfOver B S hS}
    [IsReduced ((BigFppfOver.toScheme B S hS).obj D)] (c : yoneda.obj D ⟶ yoneda.obj V) [Mono c]
    (hc : Set.range (pointsMap B S hS _ (c ≫ f)) ⊆ Set.range (pointsMap B S hS _ T.ι)) :
    Mono (c ≫ f) := by
  obtain ⟨d, hd⟩ := (exists_lift_closedSubspace_iff_pointsMap_range_subset B S hS hU
    (isAlgebraicSpace_yoneda B S hS D) T hT
    (hasEtaleLocalProperty_of_representable B S hS _ _ D (Iso.refl _) inferInstance) _).2 hc
  have hl : Mono (pullback.lift d c hd) := by
    have : Mono (pullback.lift d c hd ≫ pullback.snd T.ι f) := by rwa [pullback.lift_snd]
    exact mono_of_mono _ (pullback.snd T.ι f)
  rw [← hd, ← pullback.lift_fst d c hd]
  exact mono_comp' (mono_comp' hl (IsIso.mono_of_iso _))
    (mono_of_isClosedImmersion B S hS (f := T.ι) hT.2)

end ClosedSubspace

/-- Every point of a scheme `V` of the site is the image of a point of an affine open subscheme. -/
private theorem exists_affineOpen_presheafPoint_eq {V : BigFppfOver B S hS}
    (v : points B S hS (yoneda.obj V)) :
    ∃ (W : BigFppfOver B S hS) (j : W ⟶ V) (w : W.left.1)
      (hw : B.Contains (Spec (.of (W.left.1.residueField w)))), IsAffine W.left.1 ∧
      IsOpenImmersion B S hS (yoneda.map j) ∧
      pointsMap B S hS _ (yoneda.map j) (presheafPoint B S hS W w hw) = v := by
  obtain ⟨_, ⟨A, hA, rfl⟩, hvA, -⟩ :=
    ((BigFppfOver.toScheme B S hS).obj V).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (pointsToScheme B S hS V v)) isOpen_univ
  obtain ⟨W, j, hj, hjA, hW⟩ := BigFppfOver.exists_affineOpen_restrict B S hS V ⟨A, hA⟩
  obtain ⟨w, hw⟩ := hjA.symm ▸ hvA
  refine ⟨W, j, w, B.contains_spec_residueField W.left.property w, hW,
    (AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ j).2 hj,
    injective_pointsToScheme B S hS V ?_⟩
  rw [pointsToScheme_pointsMap_yoneda, pointsToScheme_presheafPoint, hw]

/-- **Stacks 0BBP**.  Every point `x` of a decent algebraic space `X` has an elementary étale
neighborhood `(U, u)` with `U` affine such that `u` is the only point over `x` and `κ(x) → κ(u)`
is an isomorphism. -/
@[stacks 0BBP]
theorem exists_affine_elementaryEtaleNeighborhood
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hDecent : IsDecentSpace B S hS X) (x : points B S hS X) :
    ∃ E : ElementaryEtaleNeighborhood B S hS X hX x,
      IsAffine E.scheme.left.1 ∧
      (∀ y : points B S hS (yoneda.obj E.scheme),
        pointsMap B S hS (yoneda.obj E.scheme) E.toSpace y = x →
          y = presheafPoint B S hS E.scheme E.point E.residueField_contained) ∧
      ∃ φ : residueField B S hS X hDecent x →+* E.scheme.left.1.residueField E.point,
        Function.Bijective φ ∧
          ∃ g : residueFieldObject B S hS E.scheme E.point E.residueField_contained ⟶
              (residueFieldRepresentative B S hS X hDecent x).1.siteObject B S hS X,
            B.inclusion.map g.left = Spec.map (CommRingCat.ofHom φ) ∧
              yoneda.map g ≫ residueFieldMorphism B S hS X hDecent x =
                yoneda.map (residueFieldMap B S hS E.scheme E.point
                  E.residueField_contained) ≫ E.toSpace := by
  obtain ⟨U, k, T, V, f, z, hU, hk, hke, hT, hf, hiso, rfl⟩ :=
    exists_etale_isIso_over_closedSubspace B S hS hX hDecent x
  obtain ⟨v, hv, huniq⟩ := existsUnique_pointsMap_eq_of_isIso_pullback_fst B S hS T f z
  obtain ⟨W, j, w, hw, hW, hj, rfl⟩ := exists_affineOpen_presheafPoint_eq B S hS v
  have hjm : Mono (yoneda.map j) := mono_of_isOpenImmersion B S hS _ hj
  have : Mono (yoneda.map (residueFieldMap B S hS W w hw) ≫ yoneda.map j) :=
    mono_comp' (mono_yoneda_map_residueFieldMap B S hS W w hw) hjm
  have : IsReduced ((BigFppfOver.toScheme B S hS).obj (residueFieldObject B S hS W w hw)) :=
    inferInstanceAs (IsReduced (Spec (.of (W.left.1.residueField w))))
  have hm := mono_comp_of_isIso_pullback_fst B S hS T f hU hT
    (yoneda.map (residueFieldMap B S hS W w hw) ≫ yoneda.map j) <| by
      rintro _ ⟨y, rfl⟩
      rw [pointsMap_comp_apply, pointsMap_comp_apply, pointsMap_yoneda_map_residueFieldMap, hv]
      exact ⟨z, rfl⟩
  let E : ElementaryEtaleNeighborhood B S hS X hX
      (pointsMap B S hS _ k (pointsMap B S hS _ T.ι z)) :=
    { scheme := W
      point := w
      residueField_contained := hw
      toSpace := yoneda.map j ≫ f ≫ k
      etale_toSpace := isEtale_comp B S hS (isEtale_of_isOpenImmersion B S hS hj)
        (isEtale_comp B S hS hf hke)
      map_point := by rw [pointsMap_comp_apply, pointsMap_comp_apply, hv]
      mono_residueField := by simpa only [Category.assoc] using mono_comp' hm hk }
  refine ⟨E, hW, fun y hy ↦ pointsMap_injective_of_mono B S hS (yoneda.map j) (huniq _ ?_),
    exists_bijective_residueFieldHom_of_elementaryEtaleNeighborhood B S hS hX hDecent _ E⟩
  refine pointsMap_injective_of_mono B S hS k ?_
  rw [← hy, pointsMap_comp_apply, pointsMap_comp_apply]

end AlgebraicGeometry.Space

end
