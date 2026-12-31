/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ElementaryDistinguishedSquarePushout.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FppfMorphismDescent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Coverings from an elementary distinguished square

Let `(U ⊆ W, f : V ⟶ W)` be an elementary distinguished square of algebraic spaces over `S`: `U` is
open, `f` is étale, and `f` is an isomorphism over the reduced closed complement of `U`.

## Main results

* `AlgebraicGeometry.Space.isEtaleCovering_of_isElementaryDistinguishedSquare`: `U` and `V` form an
  étale covering of `W`
* `AlgebraicGeometry.Space.isEtaleCovering_overlap_of_isElementaryDistinguishedSquare`: the diagonal
  `V` and the part over `U` form an étale covering of `V ×_W V`

## References

* [Stacks Project, Tag 0DVI](https://stacks.math.columbia.edu/tag/0DVI)
* [Stacks Project, Tag 08GM](https://stacks.math.columbia.edu/tag/08GM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

/-- The base change of `i` along `V ×_W V ⟶ W` maps to `W` through both projections of `V ×_W V`. -/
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

/-- A point of a subspace over which a morphism is an isomorphism is in the image of this morphism.
-/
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

/-- Every point of the target of an elementary distinguished square lies on the open subspace or in
the image of the étale morphism. -/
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

/-- The open subspace and the étale morphism of an elementary distinguished square form an étale
covering. -/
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
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨z, hz⟩ | ⟨y, hy⟩ := points_covered_by_open_or_etale B S hS hW U f h x
    · exact Set.mem_iUnion.mpr ⟨false, ⟨z, hz⟩⟩
    · exact Set.mem_iUnion.mpr ⟨true, ⟨y, hy⟩⟩

/-- The open subspace and the étale morphism of an elementary distinguished square form an fppf
covering. -/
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

/-- If `f : V ⟶ W` is an isomorphism over the subfunctor `D` of `W`, then the part of `V ×_W V` over
`D` lies on the diagonal. -/
private theorem pullback_snd_eq_comp_diagonal {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S}
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (D : Subfunctor W) (f : V ⟶ W)
    [IsIso (D.fromPreimage f)] :
    pullback.snd D.ι (pullback.fst f f ≫ f) =
      (pullback.snd D.ι (pullback.fst f f ≫ f) ≫ pullback.fst f f) ≫ pullback.diagonal f := by
  obtain ⟨h₁, h₂⟩ := pullback_overlap_condition D.ι f
  have hE : IsPullback (D.fromPreimage f) (D.preimage f).ι D.ι f :=
    Subfunctor.isPullback_preimage f D
  have hl : hE.lift _ _ h₁ = hE.lift _ _ h₂ := by
    refine (cancel_mono (D.fromPreimage f)).1 ?_
    rw [hE.lift_fst, hE.lift_fst]
  have ha := hl =≫ (D.preimage f).ι
  rw [hE.lift_snd, hE.lift_snd] at ha
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
  · rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, ha]

/-- Every point of `V ×_W V` lies on the diagonal or over the open subspace `U`. -/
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
    obtain ⟨d, hd⟩ : pointsMap B S hS (pullback f f) q x ∈
        Set.range (pointsMap B S hS D.toFunctor D.ι) := by
      rwa [hrange]
    obtain ⟨t, -, ht⟩ :=
      exists_points_of_isPullback B S hS (IsPullback.of_hasPullback D.ι q) d x hd
    refine Or.inl ⟨pointsMap B S hS _ (pullback.snd D.ι q ≫ pullback.fst f f) t, ?_⟩
    rw [← pointsMap_comp_apply, ← pullback_snd_eq_comp_diagonal D f]
    exact ht

/-- The diagonal and the part over the open subspace `U` form an étale covering of `V ×_W V`. -/
private theorem isEtaleCovering_overlap
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (f : V ⟶ W)
    (h : IsElementaryDistinguishedSquare B S hS hW U f) :
    IsEtaleCovering B S hS
      (fun | false => V | true => pullback U.ι (pullback.fst f f ≫ f))
      (fun | false => pullback.diagonal f
           | true => pullback.snd U.ι (pullback.fst f f ≫ f)) := by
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
  · refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain hx | hx := overlap_points_covered_by_diagonal_or_open B S hS hW U f h x
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩

/-- The diagonal and the part over the open subspace `U` form an fppf covering of `V ×_W V`. -/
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

/-- Being an fppf covering passes along an equality of the sources and a heterogeneous one of the
morphisms. -/
private theorem isFppfCovering_of_heq
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {I : Type v} {X Y : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (p : ∀ i, X i ⟶ Z) (r : ∀ i, Y i ⟶ Z) (hr : IsFppfCovering B S hS Y r)
    (hXY : X = Y) (hpr : ∀ i, HEq (p i) (r i)) :
    IsFppfCovering B S hS X p := by
  cases hXY
  exact funext (fun i ↦ eq_of_heq (hpr i)) ▸ hr

/-- The open subspace and the étale morphism of an elementary distinguished square form an étale
covering. -/
theorem isEtaleCovering_of_isElementaryDistinguishedSquare
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (f : V ⟶ W)
    (h : IsElementaryDistinguishedSquare B S hS hW U f) :
    IsEtaleCovering B S hS
      (fun | false => U.toFunctor | true => V)
      (fun | false => U.ι | true => f) :=
  isEtaleCovering_elementaryDistinguishedSquare B S hS hW U f h

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square.  The diagonal and the part over `U`
form an étale covering of `V ×_W V`. -/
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
