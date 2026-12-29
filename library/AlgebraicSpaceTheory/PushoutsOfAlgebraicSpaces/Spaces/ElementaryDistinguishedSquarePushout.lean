/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ElementaryDistinguishedSquarePushout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FppfMorphismDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import Preliminaries.Tags.StacksAttribute

/-!
# Elementary distinguished squares are pushouts

An elementary distinguished square on an algebraic space `W` over a scheme `S` consists of an
open subspace `U` of `W` and an étale morphism `f : V ⟶ W` restricting to an isomorphism over
the reduced closed complement of `U`. Such a square is cocartesian: `W` is the pushout of
`U ← U ×_W V → V` in the category of algebraic spaces over `S`.

## Main results

* `AlgebraicGeometry.Space.isEtaleCovering_of_isElementaryDistinguishedSquare`: `{U ⟶ W, V ⟶ W}`
  is an étale covering of `W`.
* `AlgebraicGeometry.Space.isEtaleCovering_overlap_of_isElementaryDistinguishedSquare`:
  `{V ⟶ V ×_W V, U ×_W V ×_W V ⟶ V ×_W V}`, the first map the relative diagonal, is an étale
  covering of `V ×_W V`.

## References

* [Stacks Project, Tag 0DVI](https://stacks.math.columbia.edu/tag/0DVI)
* [Stacks Project, Tag 08GM](https://stacks.math.columbia.edu/tag/08GM)
* [Stacks Project, Tag 0DFC](https://stacks.math.columbia.edu/tag/0DFC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for `HasPullbacks` through the functor category on the big fppf site
/-- Presheaves of types on the big fppf site have pullbacks (supplied once, since instance search
for them through the functor category times out). -/
local instance (priority := high) hasPullbacks_presheaf_elementaryDistinguishedSquarePushout
    (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) : HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  inferInstance

local instance (priority := high) hasPullback_presheaf_elementaryDistinguishedSquarePushout
    (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-- The pullback of `i` along the first projection composed with `f`, over `V ×_W V`, maps to `W`
compatibly with both projections of `V ×_W V` followed by `f`. -/
private theorem pullback_overlap_condition {C : Type*} [Category C] [HasPullbacks C]
    {W V X : C} (i : X ⟶ W) (f : V ⟶ W) :
    pullback.fst i (pullback.fst f f ≫ f) ≫ i =
        (pullback.snd i (pullback.fst f f ≫ f) ≫ pullback.fst f f) ≫ f ∧
      pullback.fst i (pullback.fst f f ≫ f) ≫ i =
        (pullback.snd i (pullback.fst f f ≫ f) ≫ pullback.snd f f) ≫ f := by
  have h : pullback.fst i (pullback.fst f f ≫ f) ≫ i =
      (pullback.snd i (pullback.fst f f ≫ f) ≫ pullback.fst f f) ≫ f := by
    rw [Category.assoc]
    exact pullback.condition
  exact ⟨h, by rw [h]; simp only [Category.assoc, pullback.condition]⟩

/-- A point of the ambient space lying on a subspace over which a morphism restricts to an
isomorphism is in the image of that morphism on points. -/
private theorem exists_point_of_isIso_fromPreimage
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (D : Subfunctor W) (f : V ⟶ W) (x : points B S hS W)
    (hx : x ∈ Set.range (pointsMap B S hS D.toFunctor D.ι))
    (his : IsIso (D.fromPreimage f)) :
    ∃ y : points B S hS V, pointsMap B S hS V f y = x := by
  obtain ⟨z, rfl⟩ := hx
  have : IsIso (D.fromPreimage f) := his
  obtain ⟨p, hp⟩ := pointsMap_surjective_of_isIso B S hS (D.fromPreimage f) z
  refine ⟨pointsMap B S hS (D.preimage f).toFunctor (D.preimage f).ι p, ?_⟩
  rw [← pointsMap_comp_apply, ← Subfunctor.fromPreimage_ι, pointsMap_comp_apply, hp]

/-- Every point of the target of an elementary distinguished square lies either on the open
subspace or in the image of the étale morphism. -/
private theorem points_covered_by_open_or_etale
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (f : V ⟶ W)
    (h : IsElementaryDistinguishedSquare B S hS hW U f)
    (x : points B S hS W) :
    x ∈ Set.range (pointsMap B S hS U.toFunctor U.ι) ∨
      ∃ y : points B S hS V, pointsMap B S hS V f y = x := by
  classical
  by_cases hx : x ∈ Set.range (pointsMap B S hS U.toFunctor U.ι)
  · exact Or.inl hx
  · refine Or.inr (exists_point_of_isIso_fromPreimage B S hS
      (reducedClosedSubspace B S hS W hW
        (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ h.isClosedComplement)
      f x ?_ h.isIsoOverComplement)
    rwa [range_pointsMap_ι_reducedClosedSubspace]

/-- The open subspace and the étale morphism of an elementary distinguished square form an
étale covering of the target. -/
private theorem isEtaleCovering_elementaryDistinguishedSquare
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (f : V ⟶ W)
    (h : IsElementaryDistinguishedSquare B S hS hW U f) :
    IsEtaleCovering B S hS
      (fun | false => U.toFunctor | true => V)
      (fun | false => U.ι | true => f) := by
  classical
  refine ⟨hW, ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact h.isOpenSubspace.1
    · exact h.isAlgebraicSpace
  · intro i
    cases i
    · exact isEtale_of_presheaf_etale B S hS
        (presheaf_etale_of_isOpenImmersion B S hS h.isOpenSubspace.2)
    · exact h.isEtale
  · refine Set.eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨z, hz⟩ | ⟨y, hy⟩ := points_covered_by_open_or_etale B S hS hW U f h x
    · exact Set.mem_iUnion.mpr ⟨false, ⟨z, hz⟩⟩
    · exact Set.mem_iUnion.mpr ⟨true, ⟨y, hy⟩⟩

/-- The open subspace and the étale morphism of an elementary distinguished square form an
fppf covering of the target. -/
private theorem isFppfCovering_elementaryDistinguishedSquare
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (f : V ⟶ W)
    (h : IsElementaryDistinguishedSquare B S hS hW U f) :
    IsFppfCovering B S hS
      (fun | false => U.toFunctor | true => V)
      (fun | false => U.ι | true => f) :=
  isFppfCovering_of_isEtaleCovering B S hS
    (isEtaleCovering_elementaryDistinguishedSquare B S hS hW U f h)

/-- Every point of `V ×_W V` lies either on the relative diagonal of `f` or on the part of
`V ×_W V` lying over the open subspace `U`. -/
private theorem overlap_points_covered_by_diagonal_or_open
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (f : V ⟶ W)
    (h : IsElementaryDistinguishedSquare B S hS hW U f)
    (x : points B S hS (pullback f f)) :
    x ∈ Set.range (pointsMap B S hS V (pullback.diagonal f)) ∨
      x ∈ Set.range (pointsMap B S hS (pullback U.ι (pullback.fst f f ≫ f))
        (pullback.snd U.ι (pullback.fst f f ≫ f))) := by
  classical
  set q : pullback f f ⟶ W := pullback.fst f f ≫ f with hq
  by_cases hy : pointsMap B S hS (pullback f f) q x ∈
      Set.range (pointsMap B S hS U.toFunctor U.ι)
  · obtain ⟨z, hz⟩ := hy
    obtain ⟨t, -, ht⟩ :=
      exists_points_of_isPullback B S hS (IsPullback.of_hasPullback U.ι q) z x hz
    exact Or.inr ⟨t, ht⟩
  · obtain ⟨D, hD, hrange⟩ :
        ∃ (D : Subfunctor W), IsIso (D.fromPreimage f) ∧
          Set.range (pointsMap B S hS D.toFunctor D.ι) =
            (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ :=
      ⟨_, h.isIsoOverComplement,
        range_pointsMap_ι_reducedClosedSubspace B S hS W hW _ h.isClosedComplement⟩
    have hyD : pointsMap B S hS (pullback f f) q x ∈
        Set.range (pointsMap B S hS D.toFunctor D.ι) := by
      rwa [hrange]
    obtain ⟨d, hd⟩ := hyD
    obtain ⟨t, -, ht⟩ :=
      exists_points_of_isPullback B S hS (IsPullback.of_hasPullback D.ι q) d x hd
    set sD : pullback D.ι q ⟶ D.toFunctor := pullback.fst D.ι q with hsD
    set sR : pullback D.ι q ⟶ pullback f f := pullback.snd D.ι q with hsR
    set a₁ : pullback D.ι q ⟶ V := sR ≫ pullback.fst f f with ha₁
    set a₂ : pullback D.ι q ⟶ V := sR ≫ pullback.snd f f with ha₂
    obtain ⟨h₁, h₂⟩ := pullback_overlap_condition D.ι f
    have hE : IsPullback (D.fromPreimage f) (D.preimage f).ι D.ι f :=
      Subfunctor.isPullback_preimage f D
    have : IsIso (D.fromPreimage f) := hD
    have hl : hE.lift sD a₁ h₁ = hE.lift sD a₂ h₂ := by
      refine (cancel_mono (D.fromPreimage f)).1 ?_
      rw [hE.lift_fst, hE.lift_fst]
    have ha : a₁ = a₂ := by
      have h' := hl =≫ (D.preimage f).ι
      rwa [hE.lift_snd, hE.lift_snd] at h'
    have hdiag : sR = a₁ ≫ pullback.diagonal f := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, ha₁]
      · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, ha, ha₂]
    refine Or.inl ⟨pointsMap B S hS (pullback D.ι q) a₁ t, ?_⟩
    rw [← pointsMap_comp_apply, ← hdiag]
    exact ht

/-- The relative diagonal of `f` and the part of `V ×_W V` lying over the open subspace form
an étale covering of `V ×_W V`. -/
private theorem isEtaleCovering_overlap
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (f : V ⟶ W)
    (h : IsElementaryDistinguishedSquare B S hS hW U f) :
    IsEtaleCovering B S hS
      (fun | false => V | true => pullback U.ι (pullback.fst f f ≫ f))
      (fun | false => pullback.diagonal f
           | true => pullback.snd U.ι (pullback.fst f f ≫ f)) := by
  classical
  let W' : AlgebraicSpaces B S hS := ⟨W, hW⟩
  let V' : AlgebraicSpaces B S hS := ⟨V, h.isAlgebraicSpace⟩
  let U' : AlgebraicSpaces B S hS := ⟨U.toFunctor, h.isOpenSubspace.1⟩
  let v' : V' ⟶ W' := ObjectProperty.homMk f
  let i' : U' ⟶ W' := ObjectProperty.homMk U.ι
  let R' : AlgebraicSpaces B S hS := AlgebraicSpaces.fiberProduct B S hS v' v'
  let r₁ : R' ⟶ V' := ObjectProperty.homMk (pullback.fst f f)
  let T' : AlgebraicSpaces B S hS := AlgebraicSpaces.fiberProduct B S hS i' (r₁ ≫ v')
  have hsq : IsPullback
      (ObjectProperty.homMk (pullback.fst U.ι (pullback.fst f f ≫ f)) : T' ⟶ U')
      (ObjectProperty.homMk (pullback.snd U.ι (pullback.fst f f ≫ f)) : T' ⟶ R')
      i' (r₁ ≫ v') :=
    AlgebraicSpaces.isPullback_fiberProduct B S hS i' (r₁ ≫ v')
  refine ⟨isAlgebraicSpace_pullback B S hS f f h.isAlgebraicSpace h.isAlgebraicSpace hW,
    ?_, ?_, ?_⟩
  · intro i
    cases i
    · exact h.isAlgebraicSpace
    · exact T'.property
  · intro i
    cases i
    · exact isEtale_of_presheaf_etale B S hS (presheaf_etale_of_isOpenImmersion B S hS
        (isOpenImmersion_diagonal_of_isUnramified B S hS h.isAlgebraicSpace hW f
          (isUnramified_of_isEtale B S hS h.isEtale)))
    · exact isEtale_of_presheaf_etale B S hS (presheaf_etale_of_isOpenImmersion B S hS
        (isOpenImmersion_of_isPullback B S hS hsq h.isOpenSubspace.2))
  · refine Set.eq_univ_iff_forall.mpr fun x => ?_
    obtain hx | hx := overlap_points_covered_by_diagonal_or_open B S hS hW U f h x
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩

/-- The relative diagonal of `f` and the part of `V ×_W V` lying over the open subspace form
an fppf covering of `V ×_W V`. -/
private theorem isFppfCovering_overlap
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (f : V ⟶ W)
    (h : IsElementaryDistinguishedSquare B S hS hW U f) :
    IsFppfCovering B S hS
      (fun | false => V | true => pullback U.ι (pullback.fst f f ≫ f))
      (fun | false => pullback.diagonal f
           | true => pullback.snd U.ι (pullback.fst f f ≫ f)) :=
  isFppfCovering_of_isEtaleCovering B S hS (isEtaleCovering_overlap B S hS hW U f h)

/-- The fppf covering condition transports along an equality of the families of sources and
a heterogeneous equality of the families of morphisms. -/
private theorem isFppfCovering_of_heq
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {X Y : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (p : ∀ i, X i ⟶ Z) (r : ∀ i, Y i ⟶ Z) (hr : IsFppfCovering B S hS Y r)
    (hXY : X = Y) (hpr : ∀ i, HEq (p i) (r i)) :
    IsFppfCovering B S hS X p := by
  cases hXY
  exact funext (fun i => eq_of_heq (hpr i)) ▸ hr

/-- The open subspace and the étale morphism of an elementary distinguished square form an
étale covering of the target. -/
theorem isEtaleCovering_of_isElementaryDistinguishedSquare
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (f : V ⟶ W)
    (h : IsElementaryDistinguishedSquare B S hS hW U f) :
    IsEtaleCovering B S hS
      (fun | false => U.toFunctor | true => V)
      (fun | false => U.ι | true => f) :=
  isEtaleCovering_elementaryDistinguishedSquare B S hS hW U f h

/-- The relative diagonal of the étale morphism of an elementary distinguished square and the
part of `V ×_W V` lying over the open subspace form an étale covering of `V ×_W V`. -/
theorem isEtaleCovering_overlap_of_isElementaryDistinguishedSquare
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (f : V ⟶ W)
    (h : IsElementaryDistinguishedSquare B S hS hW U f) :
    IsEtaleCovering B S hS
      (fun | false => V | true => pullback U.ι (pullback.fst f f ≫ f))
      (fun | false => pullback.diagonal f
           | true => pullback.snd U.ι (pullback.fst f f ≫ f)) :=
  isEtaleCovering_overlap B S hS hW U f h

end AlgebraicGeometry.Space

end
