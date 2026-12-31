/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/ChartSplitLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.ChartPointDistinctLift
public import Preliminaries.SetTheory.FiniteType
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.FieldSeparableSections

/-!
# Lifts to the complement of the diagonals after an extension of the field

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.exists_hom_diagonalComplement_of_fibre`: a `K`-point of `X`
  over which the chart `W` has degree `m + 1` lifts, after an extension of `K`, to the
  complement of the diagonals in the `(m + 1)`-fold fibre product of `W` over `X`.

## References

* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Finite extensions of fields in the site -/

/-- If the spectrum of a field is in the site, then so is that of a finite extension. -/
theorem contains_spec_of_module_finite {K K' : Type u} [Field K] [Field K'] [Algebra K K']
    [Module.Finite K K'] (hK : B.Contains (Spec (CommRingCat.of K))) :
    B.Contains (Spec (CommRingCat.of K')) := by
  have hlft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K K'))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 (Module.Finite.finiteType (R := K) (A := K'))
  have _ := hlft
  exact lt_of_le_of_lt
    (Scheme.size_le_of_locallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap K K')))) hK

/-! ### Distinct lifts to the chart -/

/-- Let the fibre of the étale chart `W ⟶ X` over a `K`-point of `X` be finite locally free of rank
`d`. After an extension of `K`, the point has `d` distinct lifts to `W`. -/
theorem exists_injective_hom_of_isFiniteLocallyFreeOfRank_fibre
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X)
    (hc : IsEtale B S hS c) (d : ℕ) {K : Type u} [Field K]
    (hK : B.Contains (Spec (CommRingCat.of K))) (b : Spec (CommRingCat.of K) ⟶ S)
    (ξ : yoneda.obj (siteObject B S hS hK b) ⟶ X)
    (Vf : BigFppfOver B S hS) (q : Vf ⟶ siteObject B S hS hK b) (iW : Vf ⟶ W)
    (hsq : IsPullback (yoneda.map iW) (yoneda.map q) c ξ)
    (hrank : DCAG.Morphisms.IsFiniteLocallyFreeOfRank
      ((BigFppfOver.toScheme B S hS).map q) d) :
    ∃ (K' : Type u) (_ : Field K') (hK' : B.Contains (Spec (CommRingCat.of K')))
      (b' : Spec (CommRingCat.of K') ⟶ S)
      (ε : siteObject B S hS hK' b' ⟶ siteObject B S hS hK b)
      (w : Fin d → (siteObject B S hS hK' b' ⟶ W)),
      Function.Injective w ∧ ∀ k, yoneda.map (w k) ≫ c = yoneda.map ε ≫ ξ := by
  -- the fibre is étale over the spectrum of `K`, because the chart is étale
  have hetale : Etale ((BigFppfOver.toScheme B S hS).map q) :=
    ((isEtale_iff_presheaf_of_yoneda B S hS c).1 hc).property ξ (yoneda.map iW) q hsq
  obtain ⟨K', _, _, _, _, σ, hσinj, hσ⟩ :=
    DCAG.Morphisms.exists_finiteSeparable_hom_of_etale_isFiniteLocallyFreeOfRank
      ((BigFppfOver.toScheme B S hS).map q) d hrank hetale
  have hK' := contains_spec_of_module_finite B (K := K) (K' := K') hK
  let φ : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K K'))
  let ε : siteObject B S hS hK' (φ ≫ b) ⟶ siteObject B S hS hK b :=
    Over.homMk (ObjectProperty.homMk φ) rfl
  have hVf : (BigFppfOver.toScheme B S hS).map q ≫ b = B.inclusion.map Vf.hom :=
    (B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map (Over.w q))
  -- the `d` morphisms of the site into the fibre
  have hs (k : Fin d) : ∃ s : siteObject B S hS hK' (φ ≫ b) ⟶ Vf,
      (BigFppfOver.toScheme B S hS).map s = σ k :=
    BigFppfOver.exists_hom_of_comp_eq B S hS (X := siteObject B S hS hK' (φ ≫ b)) (σ k)
      (by rw [← hVf, ← Category.assoc]; exact congrArg (· ≫ b) (hσ k))
  choose s hs using hs
  have hsq' (k) : s k ≫ q = ε := (BigFppfOver.toScheme B S hS).map_injective <| by
    rw [Functor.map_comp, hs k]
    exact hσ k
  refine ⟨K', inferInstance, hK', φ ≫ b, ε, fun k ↦ s k ≫ iW, fun k l hkl ↦ ?_, fun k ↦ ?_⟩
  · have h : yoneda.map (s k) = yoneda.map (s l) := hsq.hom_ext
      (by rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg yoneda.map hkl)
      (by rw [← Functor.map_comp, ← Functor.map_comp, hsq' k, hsq' l])
    exact hσinj ((hs k).symm.trans
      ((congrArg (BigFppfOver.toScheme B S hS).map (yoneda.map_injective h)).trans (hs l)))
  · rw [Functor.map_comp, Category.assoc, hsq.w, ← Category.assoc, ← Functor.map_comp, hsq' k]

namespace SpacesEtale

variable (X : AlgebraicSpaces B S hS)

/-! ### The lift to the complement of the diagonals -/

/-- Let the fibre of the chart `W` over a `K`-point of `X` be finite locally free of rank `m + 1`.
After an extension of `K`, the point lifts to the complement `V` of the diagonals. -/
theorem exists_hom_diagonalComplement_of_fibre
    (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X.obj) (hc : IsEtale B S hS c)
    (hsep : IsSeparated B S hS c) (m : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (underlying B S hS X
      (diagonalComplement B S hS X (chartObj B S hS X W c hc) (m + 1) hsep)).obj)
    {K : Type u} [Field K] (hK : B.Contains (Spec (CommRingCat.of K)))
    (b : Spec (CommRingCat.of K) ⟶ S)
    (ξ : yoneda.obj (siteObject B S hS hK b) ⟶ X.obj)
    (Vf : BigFppfOver B S hS) (q : Vf ⟶ siteObject B S hS hK b) (iW : Vf ⟶ W)
    (hsq : IsPullback (yoneda.map iW) (yoneda.map q) c ξ)
    (hrank : DCAG.Morphisms.IsFiniteLocallyFreeOfRank
      ((BigFppfOver.toScheme B S hS).map q) (m + 1)) :
    ∃ (K' : Type u) (_ : Field K') (hK' : B.Contains (Spec (CommRingCat.of K')))
      (b' : Spec (CommRingCat.of K') ⟶ S)
      (ε : siteObject B S hS hK' b' ⟶ siteObject B S hS hK b)
      (t₀ : siteObject B S hS hK' b' ⟶ V),
      ∀ k, yoneda.map (t₀ ≫ diagonalComplementProj B S hS X W c hc hsep (m + 1) V e k) ≫ c =
        yoneda.map ε ≫ ξ := by
  obtain ⟨K', instK', hK', b', ε, w, hwinj, hwover⟩ :=
    exists_injective_hom_of_isFiniteLocallyFreeOfRank_fibre B S hS W c hc (m + 1) hK b ξ
      Vf q iW hsq hrank
  obtain ⟨t₀, ht₀⟩ :=
    exists_comp_diagonalComplementProj_eq B S hS X W c hc hsep m V e hK' b' w hwinj
      (fun k ↦ (hwover k).trans (hwover 0).symm)
  exact ⟨K', instK', hK', b', ε, t₀, fun k ↦ by rw [ht₀ k]; exact hwover k⟩

/-- A point of `X` over which the chart `W` has degree `m + 1` is in the image of `V ⟶ W ⟶ X`, for
each projection `V ⟶ W`. -/
theorem mem_range_pointsMap_diagonalComplementProj_comp
    (W : BigFppfOver B S hS) (c : yoneda.obj W ⟶ X.obj) (hc : IsEtale B S hS c)
    (hsep : IsSeparated B S hS c) (m : ℕ) (V : BigFppfOver B S hS)
    (e : yoneda.obj V ≅ (underlying B S hS X
      (diagonalComplement B S hS X (chartObj B S hS X W c hc) (m + 1) hsep)).obj)
    {K : Type u} [Field K] (hK : B.Contains (Spec (CommRingCat.of K)))
    (b : Spec (CommRingCat.of K) ⟶ S)
    (ξ : yoneda.obj (siteObject B S hS hK b) ⟶ X.obj)
    (Vf : BigFppfOver B S hS) (q : Vf ⟶ siteObject B S hS hK b) (iW : Vf ⟶ W)
    (hsq : IsPullback (yoneda.map iW) (yoneda.map q) c ξ)
    (hrank : DCAG.Morphisms.IsFiniteLocallyFreeOfRank
      ((BigFppfOver.toScheme B S hS).map q) (m + 1))
    (i : Fin (m + 1)) :
    pointsMap B S hS _ ξ (fieldSpecPoint B S hS hK b) ∈
      Set.range (pointsMap B S hS (yoneda.obj V)
        (yoneda.map (diagonalComplementProj B S hS X W c hc hsep (m + 1) V e i) ≫ c)) := by
  obtain ⟨K', instK', hK', b', ε, t₀, ht₀⟩ :=
    exists_hom_diagonalComplement_of_fibre B S hS X W c hc hsep m V e hK b ξ Vf q iW hsq hrank
  have hsub : Subsingleton (points B S hS (yoneda.obj (siteObject B S hS hK b))) :=
    subsingleton_points_yoneda_siteObject B S hS
      ({ carrier := K, contained := hK, toBase := b, value := 𝟙 _ } :
        FieldValuedPoint B S hS (yoneda.obj (siteObject B S hS hK b)))
  refine ⟨pointsMap B S hS (yoneda.obj (siteObject B S hS hK' b')) (yoneda.map t₀)
    (fieldSpecPoint B S hS hK' b'), ?_⟩
  rw [← pointsMap_comp_apply, ← Category.assoc, ← Functor.map_comp, ht₀ i, pointsMap_comp_apply,
    hsub.elim (pointsMap B S hS (yoneda.obj (siteObject B S hS hK' b')) (yoneda.map ε)
      (fieldSpecPoint B S hS hK' b')) (fieldSpecPoint B S hS hK b)]

end SpacesEtale

end AlgebraicGeometry.Space

end
