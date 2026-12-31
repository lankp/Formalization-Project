/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/TopStratumCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ConstructionDatum
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverMinimalDegreeImage
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverQuasiProjective
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoverSideConditions

/-!
# Chow's lemma over the locus of largest degree

## Main results

* `AlgebraicGeometry.Space.exists_chowCover_minimalDegreeOpen`: a proper morphism from an
  H-quasi-projective scheme whose image contains the locus over which an étale chart has its largest
  degree.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- The locus `U` over which a surjective étale chart is finite locally free of rank `d` is empty
unless `d > 0`. -/
theorem degree_pos_of_isSurjective (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X)
    (hc : IsEtale B S hS c) (hcs : IsSurjective B S hS c) (d : ℕ) (U : Set (points B S hS X))
    (hU : ∀ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hm : T ⟶ X), IsAlgebraicSpace B S hS T →
      ∀ (Pp : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj W) (pr₂ : Pp ⟶ T),
        IsPullback pr₁ pr₂ c hm →
        ((MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} d)
            (BigFppfOver.toScheme B S hS)).presheaf pr₂ ↔
          Set.range (pointsMap B S hS T hm) ⊆ U))
    (hUne : U.Nonempty) : 0 < d := by
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨K, _, hK, b, ξ, Vf, q, i, hsq, hrank, hξ⟩ :=
    exists_fibre_isFiniteLocallyFreeOfRank B S hS W c hc d U hU hx
  obtain ⟨w, hw⟩ := hcs x
  obtain ⟨z, -, -⟩ := exists_points_of_isPullback B S hS hsq w (fieldSpecPoint B S hS hK b)
    (hw.trans (hξ _).symm)
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  subst h
  exact (isEmpty_of_isFiniteLocallyFreeOfRank_zero_of_specTarget (K := K)
    ((BigFppfOver.toScheme B S hS).map q) hrank).elim (pointsEquivScheme B S hS Vf z)

/-- Let `X` be separated and of finite type over `Spec A`, and `c : W ⟶ X` a surjective étale chart
by an affine scheme, of degree at most `n + 1` over field-valued points. There is a proper morphism
to `X` from an H-quasi-projective scheme over `Spec A` whose image contains the locus over which `c`
is finite locally free of rank `n + 1`. -/
theorem exists_chowCover_of_degree_succ (B : BigFppfSite.{u}) (A : CommRingCat.{u})
    (hA : B.Contains (Spec A)) (X : AlgebraicSpaces B (Spec A) hA)
    (hXsep : IsSeparated B (Spec A) hA ((isTerminalYonedaTerminalObj B (Spec A) hA).from X.obj))
    (hft : IsFiniteType B (Spec A) hA ((isTerminalYonedaTerminalObj B (Spec A) hA).from X.obj))
    (Wch : BigFppfOver B (Spec A) hA) (c : yoneda.obj Wch ⟶ X.obj)
    (hc : IsEtale B (Spec A) hA c) (hcs : IsSurjective B (Spec A) hA c)
    (hsep : IsSeparated B (Spec A) hA c)
    (hW : IsAffine ((BigFppfOver.toScheme B (Spec A) hA).obj Wch)) (n : ℕ)
    (U : Set (points B (Spec A) hA X.obj))
    (hU : ∀ (T : (BigFppfOver B (Spec A) hA)ᵒᵖ ⥤ Type u) (hm : T ⟶ X.obj),
      IsAlgebraicSpace B (Spec A) hA T →
      ∀ (Pp : (BigFppfOver B (Spec A) hA)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj Wch) (pr₂ : Pp ⟶ T),
        IsPullback pr₁ pr₂ c hm →
        ((MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} (n + 1))
            (BigFppfOver.toScheme B (Spec A) hA)).presheaf pr₂ ↔
          Set.range (pointsMap B (Spec A) hA T hm) ⊆ U))
    (hle : ∀ (K : Type u) (_ : Field K) (T : BigFppfOver B (Spec A) hA)
      (_ : (BigFppfOver.toScheme B (Spec A) hA).obj T ≅ Spec (CommRingCat.of K))
      (ξ : yoneda.obj T ⟶ X.obj) (Vf : BigFppfOver B (Spec A) hA) (q : Vf ⟶ T)
      (i : yoneda.obj Vf ⟶ yoneda.obj Wch), IsPullback i (yoneda.map q) c ξ →
        ∃ r : ℕ, r ≤ n + 1 ∧
          IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B (Spec A) hA).map q) r) :
    ∃ (X₁ : BigFppfOver B (Spec A) hA) (p₁ : yoneda.obj X₁ ⟶ X.obj),
      IsProper B (Spec A) hA p₁ ∧ IsHQuasiProjective (B.inclusion.map X₁.hom) ∧
        U ⊆ Set.range (pointsMap B (Spec A) hA (yoneda.obj X₁) p₁) := by
  have hWc : CompactSpace ((BigFppfOver.toScheme B (Spec A) hA).obj Wch) := inferInstance
  obtain ⟨Yo, j, hj, hYo⟩ :=
    exists_compactificationObj_of_isAffine B A hA Wch hW
      (locallyOfFiniteType_hom_of_isEtale B (Spec A) hA X.property Wch c hc hft.1)
  obtain ⟨V, ⟨e⟩⟩ :=
    SpacesEtale.exists_siteObj_iso_underlying_diagonalComplement B (Spec A) hA X
      (SpacesEtale.chartObj B (Spec A) hA X Wch c hc)
      (Functor.IsRepresentable.mk' (Iso.refl (yoneda.obj Wch))) n hsep
  have hVc : CompactSpace ((BigFppfOver.toScheme B (Spec A) hA).obj V) :=
    SpacesEtale.compactSpace_of_iso_underlying_diagonalComplement B (Spec A) hA X Wch c hc
      hsep (n + 1) V e (isQuasiCompactSpace_of_isQuasiCompact_toBase B (Spec A) hA _ hft.2)
      (isQuasiCompact_of_compactSpace_source B (Spec A) hA Wch c hWc hXsep)
  have hVqc := quasiCompact_chowToOverProd B A hA X Wch c hc hsep Yo j n V e hYo hVc
  have hqp := isHQuasiProjective_chowCoverObj_hom B A hA X Wch c hc hsep Yo j n V e hj hYo hWc
  obtain ⟨ρ, hρ, ψ, hψ, -⟩ :=
    exists_chowCoverHom B (Spec A) hA X Wch c hc hsep Yo j n V e hj
      ((isTerminalYonedaTerminalObj B (Spec A) hA).from X.obj) hXsep hVqc
  obtain ⟨hprop, -⟩ :=
    isProper_and_isHQuasiProjective_chowCoverHom B A hA X Wch c hc hsep Yo j n V e hj hcs hYo
      hWc hXsep hVc
      (exists_eq_of_minimalDegreeOpen B (Spec A) hA Wch c hc (n + 1) hle) ρ hρ ψ hψ 0
  exact ⟨_, ψ, hprop, hqp,
    subset_range_pointsMap_chowCoverHom B (Spec A) hA X Wch c hc hsep Yo j n V e hj U hU ρ hρ ψ hψ
      0⟩

/-- Let `X` be a nonempty algebraic space, separated and of finite type over `Spec A`, and `c : W ⟶
X` a surjective étale chart by an affine scheme. There are `d > 0` and a nonempty open subset `U` of
`|X|` such that `c` is finite locally free of rank `d` exactly over `U`, of rank less than `d` over
nonempty `T ⟶ X` that avoid `U`, and of rank at most `d` over field-valued points; and there is a
proper morphism to `X` from an H-quasi-projective scheme over `Spec A` whose image contains `U`. -/
theorem exists_chowCover_minimalDegreeOpen
    (B : BigFppfSite.{u}) (A : CommRingCat.{u}) (hA : B.Contains (Spec A))
    (X : AlgebraicSpaces B (Spec A) hA)
    (hXsep : IsSeparated B (Spec A) hA ((isTerminalYonedaTerminalObj B (Spec A) hA).from X.obj))
    (hft : IsFiniteType B (Spec A) hA ((isTerminalYonedaTerminalObj B (Spec A) hA).from X.obj))
    (Wch : BigFppfOver B (Spec A) hA) (c : yoneda.obj Wch ⟶ X.obj)
    (hc : IsEtale B (Spec A) hA c) (hcs : IsSurjective B (Spec A) hA c)
    (hW : IsAffine ((BigFppfOver.toScheme B (Spec A) hA).obj Wch))
    (hne : Nonempty (points B (Spec A) hA X.obj)) :
    ∃ (d : ℕ) (U : Set (points B (Spec A) hA X.obj)), IsOpen U ∧ U.Nonempty ∧ 0 < d ∧
      (∀ (T : (BigFppfOver B (Spec A) hA)ᵒᵖ ⥤ Type u) (hm : T ⟶ X.obj),
        IsAlgebraicSpace B (Spec A) hA T →
        ∀ (Pp : (BigFppfOver B (Spec A) hA)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj Wch)
          (pr₂ : Pp ⟶ T),
          IsPullback pr₁ pr₂ c hm →
          ((MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} d)
              (BigFppfOver.toScheme B (Spec A) hA)).presheaf pr₂ ↔
            Set.range (pointsMap B (Spec A) hA T hm) ⊆ U)) ∧
      (∃ (X₁ : BigFppfOver B (Spec A) hA) (p₁ : yoneda.obj X₁ ⟶ X.obj),
        IsProper B (Spec A) hA p₁ ∧
          IsHQuasiProjective (B.inclusion.map X₁.hom) ∧
            U ⊆ Set.range (pointsMap B (Spec A) hA (yoneda.obj X₁) p₁)) ∧
      (∀ (T : (BigFppfOver B (Spec A) hA)ᵒᵖ ⥤ Type u) (hm : T ⟶ X.obj)
        (Pp : (BigFppfOver B (Spec A) hA)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj Wch)
        (pr₂ : Pp ⟶ T),
          IsPullback pr₁ pr₂ c hm → points B (Spec A) hA T →
            Set.range (pointsMap B (Spec A) hA T hm) ⊆ Uᶜ →
              ∀ r : ℕ,
                (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
                  (BigFppfOver.toScheme B (Spec A) hA)).presheaf pr₂ → r < d) ∧
      ∀ (K : Type u) (_ : Field K) (T : BigFppfOver B (Spec A) hA)
        (_ : (BigFppfOver.toScheme B (Spec A) hA).obj T ≅ Spec (CommRingCat.of K))
        (ξ : yoneda.obj T ⟶ X.obj) (Vf : BigFppfOver B (Spec A) hA) (q : Vf ⟶ T)
        (i : yoneda.obj Vf ⟶ yoneda.obj Wch),
        IsPullback i (yoneda.map q) c ξ →
          ∃ r : ℕ, r ≤ d ∧
            IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B (Spec A) hA).map q) r := by
  have hsep : IsSeparated B (Spec A) hA c :=
    isSeparated_of_isEtale_of_scheme_isSeparated B (Spec A) hA X.obj X.property Wch
      inferInstance c hc
  have hR : IsReasonableSpace B (Spec A) hA X.obj :=
    isReasonableSpace_of_isSeparated_toBase B (Spec A) hA inferInstance X.obj X.property hXsep
  obtain ⟨d, U, hUopen, hUne, hU1, hU2, hU3⟩ :=
    exists_minimalDegreeOpen_and_fibre_le_degree B (Spec A) hA X.obj Wch c X.property hR hW
      hc hsep hne
  have hd := degree_pos_of_isSurjective B (Spec A) hA Wch c hc hcs d U hU1 hUne
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  exact ⟨n + 1, U, hUopen, hUne, hd, hU1,
    exists_chowCover_of_degree_succ B A hA X hXsep hft Wch c hc hcs hsep hW n U hU1 hU3, hU2, hU3⟩

end AlgebraicGeometry.Space

end
