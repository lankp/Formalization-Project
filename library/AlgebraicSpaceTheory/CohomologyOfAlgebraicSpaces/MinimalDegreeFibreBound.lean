/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/MinimalDegreeFibreBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ChartFibreComplete
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.FibreRankUnique
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.MinimalFibreDegree

/-!
# A bound on the degrees of the fibres of an étale chart

## Main results

* `AlgebraicGeometry.Space.exists_minimalDegreeOpen_and_fibre_le_degree`: the largest degree `d` of
  the fibres of a separated étale affine chart is attained over a nonempty open subset.
* `AlgebraicGeometry.Space.exists_eq_of_minimalDegreeOpen`: `d` distinct lifts of a field-valued
  point to the chart are all its lifts.

## References

* [Stacks Project, Tag 07S8](https://stacks.math.columbia.edu/tag/07S8)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The point of the spectrum of a field -/

/-- The spectrum of a field has at most one point, as an algebraic space. -/
theorem subsingleton_points_yoneda_of_isoSpec_toScheme (T : BigFppfOver B S hS)
    {K : Type u} [Field K]
    (eT : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (CommRingCat.of K)) :
    Subsingleton (points B S hS (yoneda.obj T)) := by
  have h1 : Subsingleton (Spec (CommRingCat.of K)) := by
    change Subsingleton (PrimeSpectrum K); infer_instance
  have h2 : Subsingleton ((BigFppfOver.toScheme B S hS).obj T) :=
    ⟨fun x y ↦ eT.hom.injective (h1.elim _ _)⟩
  exact (pointsEquivScheme B S hS T).subsingleton

/-- The spectrum of a field has a point, as an algebraic space. -/
theorem nonempty_points_yoneda_of_isoSpec_toScheme (T : BigFppfOver B S hS)
    {K : Type u} [Field K]
    (eT : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (CommRingCat.of K)) :
    Nonempty (points B S hS (yoneda.obj T)) :=
  ⟨(pointsEquivScheme B S hS T).symm
    (eT.inv.base (Classical.arbitrary (Spec (CommRingCat.of K))))⟩

/-! ### The locus of largest degree -/

/-- Let `X` be a nonempty reasonable algebraic space and `g : W ⟶ X` a separated étale chart by an
affine scheme. There are `d` and a nonempty open subset `U` of `|X|` such that `g` is finite locally
free of rank `d` over `T ⟶ X` if and only if `T` maps into `U`, of rank less than `d` if `T` is
nonempty and maps to the complement, and of rank at most `d` over every field-valued point. -/
theorem exists_minimalDegreeOpen_and_fibre_le_degree
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (W : BigFppfOver B S hS)
    (g : yoneda.obj W ⟶ X) (hX : IsAlgebraicSpace B S hS X)
    (hR : IsReasonableSpace B S hS X)
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj W))
    (hgEt : IsEtale B S hS g) (hsep : IsSeparated B S hS g)
    (hne : Nonempty (points B S hS X)) :
    ∃ (d : ℕ) (U : Set (points B S hS X)), IsOpen U ∧ U.Nonempty ∧
      (∀ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hm : T ⟶ X), IsAlgebraicSpace B S hS T →
        ∀ (Pp : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj W) (pr₂ : Pp ⟶ T),
          IsPullback pr₁ pr₂ g hm →
          ((MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} d)
              (BigFppfOver.toScheme B S hS)).presheaf pr₂ ↔
            Set.range (pointsMap B S hS T hm) ⊆ U)) ∧
      (∀ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hm : T ⟶ X)
        (Pp : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj W) (pr₂ : Pp ⟶ T),
          IsPullback pr₁ pr₂ g hm → points B S hS T →
            Set.range (pointsMap B S hS T hm) ⊆ Uᶜ →
              ∀ r : ℕ,
                (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
                  (BigFppfOver.toScheme B S hS)).presheaf pr₂ → r < d) ∧
      ∀ (K : Type u) (_ : Field K) (T : BigFppfOver B S hS)
        (_ : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (CommRingCat.of K))
        (ξ : yoneda.obj T ⟶ X) (Vf : BigFppfOver B S hS) (q : Vf ⟶ T)
        (i : yoneda.obj Vf ⟶ yoneda.obj W),
        IsPullback i (yoneda.map q) g ξ →
          ∃ r : ℕ, r ≤ d ∧
            IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map q) r := by
  classical
  obtain ⟨d, Z, hZ0, hZcl, -, hZtop, hZd, hZchar⟩ :=
    exists_minimal_closedChain_isFiniteLocallyFreeOfRank B S hS X W g hX
      (isFlat_of_isEtale B S hS hgEt) (isLocallyOfFinitePresentation_of_isEtale B S hS hgEt)
      hsep (isLocallyQuasiFinite_of_isEtale B S hS hX hgEt)
      (hR W hW g ((isEtale_iff_presheaf_of_yoneda B S hS g).1 hgEt)) hne
  refine ⟨d, (Z d)ᶜ, (hZcl d).isOpen_compl, Set.nonempty_compl.2 hZd, ?_, ?_, ?_⟩
  · intro T hm hT Pp pr₁ pr₂ hsq
    have h := hZchar d le_rfl T hm hT Pp pr₁ pr₂ hsq
    rw [hZtop] at h
    rwa [Set.compl_eq_univ_sdiff]
  · intro T hm Pp pr₁ pr₂ hsq t hTsub r hflf
    exact lt_of_presheaf_isFiniteLocallyFreeOfRank_of_range_subset B S hS W g d Z hZ0 hZchar
      T hm Pp pr₁ pr₂ hsq t (by rwa [compl_compl] at hTsub) r hflf
  · intro K hK T eT ξ Vf q i hsq
    have hsub : Subsingleton (points B S hS (yoneda.obj T)) :=
      subsingleton_points_yoneda_of_isoSpec_toScheme B S hS T eT
    obtain ⟨t₀⟩ := nonempty_points_yoneda_of_isoSpec_toScheme B S hS T eT
    obtain ⟨r, hr, hxr⟩ := exists_lt_mem_diff hZ0 (d := d + 1)
      (hZtop ▸ Set.mem_univ (pointsMap B S hS (yoneda.obj T) ξ t₀))
    have hflf : (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
        (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map q) :=
      (hZchar r (Nat.le_of_lt_succ hr) _ ξ (isAlgebraicSpace_yoneda B S hS T) _ i _ hsq).2 <|
        Set.range_subset_iff.2 fun z ↦ hsub.elim t₀ z ▸ hxr
    have hid : IsPullback (𝟙 (yoneda.obj Vf))
        (yoneda.map q) (yoneda.map q) (𝟙 (yoneda.obj T)) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩
    exact ⟨r, Nat.le_of_lt_succ hr,
      isFiniteLocallyFreeOfRank_of_presheaf B S hS hflf (𝟙 _) (𝟙 _) q hid⟩

/-- Let `U` be the locus over which the étale chart `c : W ⟶ X` is finite locally free of rank `d`.
Every point of `U` comes from a field-valued point, over which the fibre of `c` is a scheme that is
finite locally free of rank `d`. -/
theorem exists_fibre_isFiniteLocallyFreeOfRank {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X) (hc : IsEtale B S hS c) (d : ℕ)
    (U : Set (points B S hS X))
    (hU : ∀ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hm : T ⟶ X), IsAlgebraicSpace B S hS T →
      ∀ (Pp : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj W) (pr₂ : Pp ⟶ T),
        IsPullback pr₁ pr₂ c hm →
        ((MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} d)
            (BigFppfOver.toScheme B S hS)).presheaf pr₂ ↔
          Set.range (pointsMap B S hS T hm) ⊆ U))
    {x : points B S hS X} (hx : x ∈ U) :
    ∃ (K : Type u) (_ : Field K) (hK : B.Contains (Spec (CommRingCat.of K)))
      (b : Spec (CommRingCat.of K) ⟶ S) (ξ : yoneda.obj (siteObject B S hS hK b) ⟶ X)
      (Vf : BigFppfOver B S hS) (q : Vf ⟶ siteObject B S hS hK b) (i : Vf ⟶ W),
      IsPullback (yoneda.map i) (yoneda.map q) c ξ ∧
        IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map q) d ∧
          ∀ z, pointsMap B S hS _ ξ z = x := by
  obtain ⟨p, hp⟩ := Quot.exists_rep x
  let ξ : yoneda.obj p.siteObject ⟶ X := yonedaEquiv.symm p.value
  have hξ (z) : pointsMap B S hS (yoneda.obj p.siteObject) ξ z = x :=
    (FieldValuedPoint.pointsMap_eq_class B S hS p z).trans hp
  have hcp := (isEtale_iff_presheaf_of_yoneda B S hS c).1 hc
  have hsq := hcp.rep.isPullback' ξ
  have hflf := (hU _ ξ (isAlgebraicSpace_yoneda B S hS p.siteObject) _ _ _ hsq).2
    (Set.range_subset_iff.2 fun z ↦ (hξ z).symm ▸ hx)
  exact ⟨p.carrier, p.field, p.contained, p.toBase, ξ, _, _, _, hsq,
    isFiniteLocallyFreeOfRank_of_presheaf B S hS hflf (𝟙 _) (𝟙 _) _
      (IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩), hξ⟩

/-! ### The lifts of a point -/

/-- If all fibres of the chart `W ⟶ X` over field-valued points have degree at most `d`, then `d`
distinct lifts of a field-valued point to `W` are all its lifts. -/
theorem exists_eq_of_minimalDegreeOpen
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (W : BigFppfOver B S hS) (g : yoneda.obj W ⟶ X)
    (hgEt : IsEtale B S hS g) (d : ℕ)
    (hbd : ∀ (K : Type u) (_ : Field K) (T : BigFppfOver B S hS)
      (_ : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (CommRingCat.of K))
      (ξ : yoneda.obj T ⟶ X) (Vf : BigFppfOver B S hS) (q : Vf ⟶ T)
      (i : yoneda.obj Vf ⟶ yoneda.obj W),
      IsPullback i (yoneda.map q) g ξ →
        ∃ r : ℕ, r ≤ d ∧
          IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map q) r) :
    ∀ (K : Type u) (_ : Field K) (T : BigFppfOver B S hS)
      (_ : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (CommRingCat.of K))
      (ξ : yoneda.obj T ⟶ X) (w : Fin d → (T ⟶ W)),
      (∀ k, yoneda.map (w k) ≫ g = ξ) → Function.Injective w →
        ∀ v : T ⟶ W, yoneda.map v ≫ g = ξ → ∃ k, v = w k := by
  intro K hK T eT ξ w hw hwinj v hv
  have hgp : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g :=
    (isEtale_iff_presheaf_of_yoneda B S hS g).1 hgEt
  have hsq : IsPullback (yoneda.map (hgp.rep.fst' ξ)) (yoneda.map (hgp.rep.snd ξ)) g ξ :=
    hgp.rep.isPullback' ξ
  obtain ⟨r, hrle, hrank⟩ := hbd K hK T eT ξ (hgp.rep.pullback ξ) (hgp.rep.snd ξ)
    (yoneda.map (hgp.rep.fst' ξ)) hsq
  exact exists_eq_of_isFiniteLocallyFreeOfRank_fibre B S hS W g T eT ξ (hgp.rep.pullback ξ)
    (hgp.rep.snd ξ) (yoneda.map (hgp.rep.fst' ξ)) r d hrank hsq hrle w hw hwinj v hv

end AlgebraicGeometry.Space

end
