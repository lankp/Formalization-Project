/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/Induction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ClosedStratumChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CoproductChowCover
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.TopStratumCover
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Isomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceDescent
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.Tags.StacksAttribute

/-!
# Chow's lemma for algebraic spaces

## Main results

* `AlgebraicGeometry.Space.hasChowSchemeCover_of_isSeparated_isFiniteType`: an algebraic space that
  is separated and of finite type over `Spec A` has a proper surjective morphism from an
  H-quasi-projective scheme over `Spec A`.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### The empty algebraic space -/

/-- An algebraic space without points has a Chow cover. -/
theorem hasChowSchemeCover_of_isEmpty_points
    (B : BigFppfSite.{u}) (A : CommRingCat.{u}) (hA : B.Contains (Spec A))
    (X : AlgebraicSpaces B (Spec A) hA)
    (Wch : BigFppfOver B (Spec A) hA) (c : yoneda.obj Wch ⟶ X.obj)
    (hc : IsEtale B (Spec A) hA c) (hcs : IsSurjective B (Spec A) hA c)
    (hempty : IsEmpty (points B (Spec A) hA X.obj)) :
    HasChowSchemeCover B (Spec A) hA X.obj := by
  have hWempty : IsEmpty (points B (Spec A) hA (yoneda.obj Wch)) :=
    ⟨fun w ↦ hempty.elim (pointsMap B (Spec A) hA (yoneda.obj Wch) c w)⟩
  have hWsch : IsEmpty (B.inclusion.obj Wch.left) :=
    ⟨fun z ↦ hWempty.elim ((pointsEquivScheme B (Spec A) hA Wch).symm z)⟩
  have hui : UniversallyInjective B (Spec A) hA c := by
    intro Y' _ g a _ _
    exact hWempty.elim
      (pointsMap B (Spec A) hA (pullback g c) (pullback.snd g c) a)
  have hiso : IsIso c :=
    isIso_of_isEtale_of_universallyInjective_of_isSurjective B (Spec A) hA
      (isAlgebraicSpace_yoneda B (Spec A) hA Wch) X.property c hc hui hcs
  have _ := hiso
  have _ := hWsch
  have _ : IsAffine (B.inclusion.obj Wch.left) := inferInstance
  have _ : LocallyOfFiniteType (B.inclusion.map Wch.hom) := inferInstance
  exact ⟨Wch, c, isProper_of_isIso B (Spec A) hA c, hcs,
    isHQuasiProjective_of_isAffine_toSpec (B.inclusion.map Wch.hom)⟩

/-! ### The induction on the degree of the chart -/

/-- If the étale chart has degree at most `d` over field-valued points and is finite locally free of
rank `d'` over a nonempty locus, then `d' ≤ d`. -/
theorem degree_le_of_fibre_le (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X)
    (hc : IsEtale B S hS c) (d d' : ℕ) (U : Set (points B S hS X))
    (hU : ∀ (T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hm : T ⟶ X), IsAlgebraicSpace B S hS T →
      ∀ (Pp : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (pr₁ : Pp ⟶ yoneda.obj W) (pr₂ : Pp ⟶ T),
        IsPullback pr₁ pr₂ c hm →
        ((MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} d')
            (BigFppfOver.toScheme B S hS)).presheaf pr₂ ↔
          Set.range (pointsMap B S hS T hm) ⊆ U))
    (hUne : U.Nonempty)
    (hle : ∀ (K : Type u) (_ : Field K) (T : BigFppfOver B S hS)
      (_ : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (CommRingCat.of K))
      (ξ : yoneda.obj T ⟶ X) (Vf : BigFppfOver B S hS) (q : Vf ⟶ T)
      (i : yoneda.obj Vf ⟶ yoneda.obj W), IsPullback i (yoneda.map q) c ξ →
        ∃ r : ℕ, r ≤ d ∧ IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map q) r) :
    d' ≤ d := by
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨K, _, hK, b, ξ, Vf, q, i, hsq, hrank, -⟩ :=
    exists_fibre_isFiniteLocallyFreeOfRank B S hS W c hc d' U hU hx
  obtain ⟨r, hr, hrank'⟩ := hle K inferInstance _ (Iso.refl _) ξ Vf q _ hsq
  exact (IsFiniteLocallyFreeOfRank.rank_eq_of_point _
    (Classical.arbitrary (Spec (CommRingCat.of K))) hrank hrank').trans_le hr

/-- Let `X` be separated and of finite type over `S`. The complement of an open subset of `|X|` is
the set of points of a closed subspace that is separated and of finite type over `S`. -/
theorem exists_closedSubspace_range_eq_compl (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (X : AlgebraicSpaces B S hS)
    (hXsep : IsSeparated B S hS ((isTerminalYonedaTerminalObj B S hS).from X.obj))
    (hft : IsFiniteType B S hS ((isTerminalYonedaTerminalObj B S hS).from X.obj))
    (U : Set (points B S hS X.obj)) (hU : IsOpen U) :
    ∃ G : Subfunctor X.obj, IsAlgebraicSpace B S hS G.toFunctor ∧
      IsClosedImmersion B S hS G.ι ∧ Set.range (pointsMap B S hS G.toFunctor G.ι) = Uᶜ ∧
      IsSeparated B S hS ((isTerminalYonedaTerminalObj B S hS).from G.toFunctor) ∧
      IsFiniteType B S hS ((isTerminalYonedaTerminalObj B S hS).from G.toFunctor) := by
  let G := reducedClosedSubspace B S hS X.obj X.property Uᶜ hU.isClosed_compl
  have hG : IsAlgebraicSpace B S hS G.toFunctor :=
    isAlgebraicSpace_reducedClosedSubspace B S hS X.obj X.property Uᶜ hU.isClosed_compl
  have hGι : IsClosedImmersion B S hS G.ι :=
    isClosedImmersion_ι_reducedClosedSubspace B S hS X.property Uᶜ hU.isClosed_compl
  refine ⟨G, hG, hGι,
    range_pointsMap_ι_reducedClosedSubspace B S hS X.obj X.property Uᶜ hU.isClosed_compl, ?_⟩
  rw [(isTerminalYonedaTerminalObj B S hS).hom_ext
    ((isTerminalYonedaTerminalObj B S hS).from G.toFunctor)
    (G.ι ≫ (isTerminalYonedaTerminalObj B S hS).from X.obj)]
  exact ⟨isSeparated_comp B S hS _ _ (isSeparated_of_isClosedImmersion B S hS _ hGι) hXsep,
    isFiniteType_comp B S hS hG X.property (isAlgebraicSpace_yoneda B S hS (Over.mk (𝟙 (B.obj hS))))
      _ _ (isFiniteType_of_isClosedImmersion B S hS _ hGι) hft⟩

/-- Let `Z` be a closed subspace of `X` with a Chow cover, and `X₁ ⟶ X` a proper morphism from an
H-quasi-projective scheme whose image contains the complement of `Z`. Then `X` has a Chow cover. -/
theorem hasChowSchemeCover_of_isClosedImmersion (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hZ : IsAlgebraicSpace B S hS Z) (ι : Z ⟶ X) (hι : IsClosedImmersion B S hS ι)
    (h : HasChowSchemeCover B S hS Z) (X₁ : BigFppfOver B S hS) (p₁ : yoneda.obj X₁ ⟶ X)
    (hp₁ : IsProper B S hS p₁) (hq₁ : IsHQuasiProjective (B.inclusion.map X₁.hom))
    (hcov : (Set.range (pointsMap B S hS Z ι))ᶜ ⊆ Set.range (pointsMap B S hS _ p₁)) :
    HasChowSchemeCover B S hS X := by
  obtain ⟨X₂, p₂, hp₂, hsurj, hq₂⟩ := h
  refine hasChowSchemeCover_of_isProper_pair B S hS hX X₁ X₂ p₁ (p₂ ≫ ι) hp₁
    (isProper_comp B S hS (isAlgebraicSpace_yoneda B S hS X₂) hZ hX p₂ _ hp₂
      (isProper_of_isClosedImmersion B S hS hZ hX _ hι)) hq₁ hq₂ fun x ↦ ?_
  by_cases hx : x ∈ Set.range (pointsMap B S hS Z ι)
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨z, rfl⟩ := hsurj y
    exact Or.inr ⟨z, pointsMap_comp_apply B S hS p₂ ι z⟩
  · exact Or.inl (hcov hx)

/-- Let `X` be separated and of finite type over `Spec A`, and let its surjective étale chart by an
affine scheme have degree at most `d` over field-valued points. Then `X` has a Chow cover. -/
theorem hasChowSchemeCover_of_chart_fibre_le
    (B : BigFppfSite.{u}) (A : CommRingCat.{u}) (hA : B.Contains (Spec A)) (d : ℕ) :
    ∀ X : AlgebraicSpaces B (Spec A) hA,
      IsSeparated B (Spec A) hA ((isTerminalYonedaTerminalObj B (Spec A) hA).from X.obj) →
      IsFiniteType B (Spec A) hA ((isTerminalYonedaTerminalObj B (Spec A) hA).from X.obj) →
      ∀ (Wch : BigFppfOver B (Spec A) hA) (c : yoneda.obj Wch ⟶ X.obj),
        IsEtale B (Spec A) hA c → IsSurjective B (Spec A) hA c →
        IsAffine ((BigFppfOver.toScheme B (Spec A) hA).obj Wch) →
        (∀ (K : Type u) (_ : Field K) (T : BigFppfOver B (Spec A) hA)
          (_ : (BigFppfOver.toScheme B (Spec A) hA).obj T ≅ Spec (CommRingCat.of K))
          (ξ : yoneda.obj T ⟶ X.obj) (Vf : BigFppfOver B (Spec A) hA) (q : Vf ⟶ T)
          (i : yoneda.obj Vf ⟶ yoneda.obj Wch),
          IsPullback i (yoneda.map q) c ξ →
            ∃ r : ℕ, r ≤ d ∧
              IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B (Spec A) hA).map q) r) →
        HasChowSchemeCover B (Spec A) hA X.obj := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro X hXsep hft Wch c hc hcs hW hbd
  rcases isEmpty_or_nonempty (points B (Spec A) hA X.obj) with hemp | hne
  · exact hasChowSchemeCover_of_isEmpty_points B A hA X Wch c hc hcs hemp
  obtain ⟨d', U, hUopen, hUne, hd'pos, hU1, ⟨X₁, p₁, hp₁prop, hp₁qp, hp₁cov⟩, hU2, hU3⟩ :=
    exists_chowCover_minimalDegreeOpen B A hA X hXsep hft Wch c hc hcs hW hne
  have hd'le := degree_le_of_fibre_le B (Spec A) hA Wch c hc d d' U hU1 hUne hbd
  obtain ⟨G, hG, hGι, hGrange, hGsep, hGft⟩ :=
    exists_closedSubspace_range_eq_compl B (Spec A) hA X hXsep hft U hUopen
  obtain ⟨WT, cT, pW, hWT, hcTe, hcTs, hsqT⟩ :=
    exists_chart_of_isClosedSubspace B (Spec A) hA X.property _ hGι Wch c hc hcs hW
  have hbdT := exists_lt_of_chart_of_isClosedSubspace B (Spec A) hA G Wch c WT cT pW hsqT U d'
    hU2 hU3 hGrange.le
  refine hasChowSchemeCover_of_isClosedImmersion B (Spec A) hA X.property hG G.ι hGι
    (ih (d' - 1) (Nat.sub_one_lt_of_le hd'pos hd'le) ⟨G.toFunctor, hG⟩ hGsep hGft WT cT
      hcTe hcTs hWT fun K hK T eT ξ Vf q i hsqi ↦ ?_) X₁ p₁ hp₁prop hp₁qp ?_
  · obtain ⟨r, hlt, hrank⟩ := hbdT K hK T eT ξ Vf q i hsqi
    exact ⟨r, Nat.le_sub_one_of_lt hlt, hrank⟩
  · rwa [hGrange, compl_compl]

/-! ### Chow's lemma for algebraic spaces -/

/-- Let `X` be an algebraic space that is separated and of finite type over `Spec A`. There is a
proper surjective morphism to `X` from a scheme that is H-quasi-projective over `Spec A`. -/
@[stacks 089J]
theorem hasChowSchemeCover_of_isSeparated_isFiniteType
    (B : BigFppfSite.{u}) (A : CommRingCat.{u}) (hA : B.Contains (Spec A))
    (X : (BigFppfOver B (Spec A) hA)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B (Spec A) hA X)
    (f : X ⟶ yoneda.obj (Over.mk (𝟙 (B.obj hA))))
    (hsep : IsSeparated B (Spec A) hA f) (hft : IsFiniteType B (Spec A) hA f) :
    HasChowSchemeCover B (Spec A) hA X := by
  have hf : f = (isTerminalYonedaTerminalObj B (Spec A) hA).from X :=
    (isTerminalYonedaTerminalObj B (Spec A) hA).hom_ext _ _
  rw [hf] at hsep hft
  obtain ⟨Wch, c, hW, hcsurj, hc⟩ :=
    exists_isAffine_isEtale_isSurjective_chart_of_isQuasiCompact B (Spec A) hA hX
      ((isTerminalYonedaTerminalObj B (Spec A) hA).from X) hft.2
  have hcs : IsSurjective B (Spec A) hA c :=
    isSurjective_of_presheafSurjective B (Spec A) hA c hcsurj
  rcases isEmpty_or_nonempty (points B (Spec A) hA X) with hemp | hne
  · exact hasChowSchemeCover_of_isEmpty_points B A hA ⟨X, hX⟩ Wch c hc hcs hemp
  have hsepc : IsSeparated B (Spec A) hA c :=
    isSeparated_of_isEtale_of_scheme_isSeparated B (Spec A) hA X hX Wch inferInstance c hc
  have hR : IsReasonableSpace B (Spec A) hA X :=
    isReasonableSpace_of_isSeparated_toBase B (Spec A) hA inferInstance X hX hsep
  obtain ⟨d, -, -, -, -, -, hU3⟩ :=
    exists_minimalDegreeOpen_and_fibre_le_degree B (Spec A) hA X Wch c hX hR hW hc hsepc hne
  exact hasChowSchemeCover_of_chart_fibre_le B A hA d ⟨X, hX⟩ hsep hft Wch c hc hcs hW hU3

end AlgebraicGeometry.Space

end
