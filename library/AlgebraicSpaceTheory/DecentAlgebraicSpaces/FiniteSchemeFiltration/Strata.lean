/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/FiniteSchemeFiltration/Strata.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.DegreeFiltration
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.SchemeStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Stratifications of a quasi-compact algebraic space by schemes

A quasi-compact algebraic space `X` over `S` has a descending chain of open subspaces
`X = U_0 ⊇ U_1 ⊇ …` such that the reduced closed subspace `U_p \ U_{p + 1}` of `U_p` has an étale
neighbourhood by a separated scheme. Every point given by a quasi-compact morphism from the spectrum
of a field lies in one of these strata. If `X` is quasi-separated, then the chain ends after
finitely many steps and the neighbourhoods are quasi-compact.

## Main results

* `AlgebraicGeometry.Space.exists_schemeStratification_quasiCompactPoint_mem_stratum`: the
  stratification of a quasi-compact algebraic space
* `AlgebraicGeometry.Space.exists_finiteFiltration_of_isQuasiCompactSpace`: the finite filtration of
  a quasi-compact quasi-separated algebraic space

## References

* [Stacks Project, Tag 0BBN](https://stacks.math.columbia.edu/tag/0BBN)
* [Stacks Project, Tag 07S9](https://stacks.math.columbia.edu/tag/07S9)
* [Stacks Project, Tag 07SA](https://stacks.math.columbia.edu/tag/07SA)
* [Stacks Project, Tag 07ST](https://stacks.math.columbia.edu/tag/07ST)
* [GruRay, Proposition 5.7.8]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A subspace of an algebraic space without points is the empty subsheaf. -/
theorem subfunctor_eq_sheafify_bot_of_isEmpty_points {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (D : Subfunctor X) (hD : IsAlgebraicSpace B S hS D.toFunctor)
    (he : IsEmpty (points B S hS D.toFunctor)) :
    D = (⊥ : Subfunctor X).sheafify (BigFppfOver.topology B S hS) := by
  refine le_antisymm (fun T t ht ↦ ?_) (Subfunctor.sheafify_le _ _ bot_le
    ((isSheaf_iff_isSheaf_of_type _ _).1 hX.isSheaf)
      ((isSheaf_iff_isSheaf_of_type _ _).1 hD.isSheaf))
  have hT : IsEmpty ((BigFppfOver.toScheme B S hS).obj T.unop) := by
    refine ⟨fun x ↦ he.false (pointsMap B S hS (yoneda.obj T.unop) (yonedaEquiv.symm ⟨t, ht⟩) ?_)⟩
    exact (schemePointRepresentative B S hS _ x).class
  exact (BigFppfOver.topology B S hS).superset_covering bot_le (BigFppfOver.bot_mem_topology _ hT)

/-- Let `D` and `E` be open subspaces of an algebraic space `X`. There is a reduced closed subspace
of `D` with the points `|D| \ |E|`. -/
private theorem exists_isClosedSubspace_range_eq_diff {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {D E : Subfunctor X} (hD : IsOpenSubspace B S hS D)
    (hE : IsOpenSubspace B S hS E) :
    ∃ Z : Subfunctor D.toFunctor, IsClosedSubspace B S hS Z ∧
      Set.range (pointsMap B S hS Z.toFunctor (Z.ι ≫ D.ι)) =
        Set.range (pointsMap B S hS D.toFunctor D.ι) \ Set.range
        (pointsMap B S hS E.toFunctor E.ι) ∧
      HasEtaleLocalProperty B S hS Z.toFunctor fun Y : Scheme.{u} ↦ IsReduced Y := by
  let := pointTopology B S hS X
  let := pointTopology B S hS D.toFunctor
  have hclosed : IsClosed (pointsMap B S hS D.toFunctor D.ι ⁻¹' Set.range
    (pointsMap B S hS E.toFunctor E.ι))ᶜ :=
    ((isOpen_range_pointsMap_of_isOpenImmersion B S hS E.ι hE.2).preimage
      ((pointTopologyFamily B S hS).continuous hD.1 hX D.ι)).isClosed_compl
  refine ⟨_, isClosedSubspace_reducedClosedSubspace B S hS _ hD.1 _ hclosed, ?_,
    hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS _ hD.1 _ hclosed⟩
  rw [pointsMap_comp, Set.range_comp, range_pointsMap_ι_reducedClosedSubspace, ← Set.preimage_compl,
    Set.image_preimage_eq_inter_range, Set.inter_comm, Set.sdiff_eq]

/-- Let `a : h_A ⟶ X` be a surjective étale morphism from an affine scheme to an algebraic space.
There is a stratification `X = U_0 ⊇ U_1 ⊇ …` by schemes such that a finite locally free fibre of
`a` over a field-valued point in `U_p` has rank at least `p + 1`. If `a` is quasi-compact, then so
are the étale neighbourhoods of the strata. -/
theorem exists_schemeStratification_of_isAffine {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {A : BigFppfOver B S hS}
    (hA : IsAffine ((BigFppfOver.toScheme B S hS).obj A))
    (a : yoneda.obj A ⟶ X)
    (hs : (MorphismProperty.inverseImage (@Surjective.{u}) (BigFppfOver.toScheme B S hS)).presheaf
      a)
    (ha : IsEtale B S hS a) :
    ∃ strat : SchemeStratification B S hS X,
      (IsQuasiCompact B S hS a → ∀ p, CompactSpace
        ((BigFppfOver.toScheme B S hS).obj (strat.chart p))) ∧
      ∀ (p : ℕ) (z : FieldValuedPoint B S hS X),
        z.class ∈ Set.range (pointsMap B S hS (strat.openPart p).toFunctor (strat.openPart p).ι) →
        ∀ {R : BigFppfOver B S hS} {fst : yoneda.obj R ⟶ yoneda.obj A} {snd : R ⟶ z.siteObject},
          IsPullback fst (yoneda.map snd) a (fieldMorphism B S hS X z) → ∀ {r : ℕ},
            IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map snd) r → p + 1 ≤ r := by
  have hA' := isAlgebraicSpace_yoneda B S hS A
  have hf := relativelyRepresentable_of_isAlgebraicSpace B S hS hX a
  have ho := isOpenImmersion_diagonal_of_isUnramified B S hS hA' hX a
    (isUnramified_of_isEtale B S hS ha)
  have hc := isSeparated_of_isEtale_of_scheme_isSeparated B S hS X hX A inferInstance a ha
  choose D M h hD hrange hcomp hsep hsurj hetale hiso using fun p ↦
    exists_degreeFiltration_step B S hS a hf ho hc p hX hA ha
  choose Z hZ hZrange hZred using fun p ↦ exists_isClosedSubspace_range_eq_diff B S hS hX (hD p)
    (hD (p + 1))
  refine ⟨{ openPart := D, stratum := Z, chart := M, chartHom := h
            openPart_zero := top_le_iff.1 (le_of_range_pointsMap_ι_subset B S hS (hD 0) ?_)
            openPart_succ_le := fun p ↦ le_of_range_pointsMap_ι_subset B S hS (hD p) ?_
            isOpenSubspace_openPart := hD
            isClosedSubspace_stratum := hZ
            isReduced_stratum := hZred
            range_stratum := hZrange
            isSeparated_chart := hsep
            surjective_chartHom := hsurj
            isEtale_chartHom := hetale
            isIso_pullback_stratum := fun p ↦ hiso p (Z p) (hZ p).1 ?_ }, fun hqc p ↦ hcomp p hqc,
    fun p z hz _ _ _ hpb _ hr ↦
      succ_le_of_class_mem_range_distinctFiberPowerHom B S hS a hf ho hc p z (hrange p ▸ hz) hpb hr⟩
  · rw [hrange, range_pointsMap_distinctFiberPowerHom_zero B S hS a hf ho hc
      ((presheafSurjective_iff_isSurjective_yoneda B S hS X hX A a).1 hs)]
    exact Set.subset_univ _
  · rw [hrange, hrange]
    exact range_pointsMap_distinctFiberPowerHom_succ_subset B S hS a hf ho hc p
  · rw [hZrange, ← hrange (p + 1)]
    exact Set.disjoint_sdiff_left

/-- A quasi-compact algebraic space `X` over `S` has a descending chain of open subspaces starting
at `X` such that the reduced closed subspace given by the difference of two consecutive members has
a separated scheme as étale neighbourhood, isomorphic over that subspace. Every point of `|X|`
represented by a quasi-compact morphism from the spectrum of a field lies in one of these subspaces.
-/
@[stacks 0BBN]
theorem exists_schemeStratification_quasiCompactPoint_mem_stratum
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (hqc : IsQuasiCompactSpace B S hS X) :
    ∃ strat : SchemeStratification B S hS X,
      ∀ (x : points B S hS X) (z : FieldValuedPoint B S hS X), z.class B S hS X = x →
        IsQuasiCompact B S hS (fieldMorphism B S hS X z) →
        ∃ p : ℕ, x ∈ Set.range (pointsMap B S hS (strat.stratum p).toFunctor
          ((strat.stratum p).ι ≫ (strat.openPart p).ι)) := by
  obtain ⟨A, a, hA, hs, ha⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X hX).1 hqc
  obtain ⟨strat, -, hrank⟩ := exists_schemeStratification_of_isAffine B S hS hX hA a hs ha
  refine ⟨strat, ?_⟩
  rintro _ z rfl hz
  have ha' := presheaf_etale_of_isEtale B S hS ha
  obtain ⟨r, hr⟩ := exists_isFiniteLocallyFreeOfRank_snd_fieldMorphism B S hS z hz
    (Scheme.compactSpace_of_isAffine _)
    a ha'
  by_contra hno
  have hmem (p : ℕ) :
      z.class ∈ Set.range (pointsMap B S hS (strat.openPart p).toFunctor (strat.openPart p).ι) := by
    induction p with
    | zero =>
      rw [strat.openPart_zero]
      exact pointsMap_surjective_of_isIso B S hS (⊤ : Subfunctor X).ι _
    | succ p ih =>
      by_contra hp
      exact hno ⟨p, (strat.range_stratum p).ge ⟨ih, hp⟩⟩
  exact (hrank r z (hmem r) (ha'.rep.isPullback _) hr).not_gt r.lt_succ_self

/-- A quasi-compact quasi-separated algebraic space has a finite filtration by open subspaces such
that every reduced stratum has a quasi-compact separated scheme as an étale neighbourhood,
isomorphic over the stratum. -/
@[stacks 07ST]
theorem exists_finiteFiltration_of_isQuasiCompactSpace
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (hqc : IsQuasiCompactSpace B S hS X)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X) :
    ∃ (n : ℕ) (U : ℕ → Subfunctor X),
      0 < n ∧
      U 0 = ⊤ ∧
      U n = (⊥ : Subfunctor X).sheafify (BigFppfOver.topology B S hS) ∧
      (∀ p ≤ n, IsOpenSubspace B S hS (U p)) ∧
      (∀ p < n, U (p + 1) ≤ U p) ∧
      ∃ (T : (p : Fin n) → Subfunctor (U p.val).toFunctor) (V : Fin n → BigFppfOver B S hS)
        (f : ∀ p : Fin n, yoneda.obj (V p) ⟶ (U p.val).toFunctor),
        ∀ p : Fin n,
          IsClosedSubspace B S hS (T p) ∧
          Set.range (pointsMap B S hS (T p).toFunctor ((T p).ι ≫ (U p.val).ι)) =
            Set.range (pointsMap B S hS (U p.val).toFunctor (U p.val).ι) \
              Set.range (pointsMap B S hS (U (p.val + 1)).toFunctor (U (p.val + 1)).ι) ∧
          HasEtaleLocalProperty B S hS (T p).toFunctor (fun Y : Scheme.{u} ↦ IsReduced Y) ∧
          CompactSpace ((BigFppfOver.toScheme B S hS).obj (V p)) ∧
          Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj (V p)) ∧
          (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
            (BigFppfOver.toScheme B S hS)).presheaf (f p) ∧
          IsEtale B S hS (f p) ∧
          IsIso (pullback.fst (T p).ι (f p)) := by
  obtain ⟨A, a, hA, hs, ha⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X hX).1 hqc
  obtain ⟨strat, hcomp, hrank⟩ := exists_schemeStratification_of_isAffine B S hS hX hA a hs ha
  have haqc := isQuasiCompact_of_isQuasiCompactSpace B S hS hX hqs
    (isQuasiCompact_yoneda_of_compact B S hS A (Scheme.compactSpace_of_isAffine _)) a
  obtain ⟨N, hN⟩ := isReasonableSpace_of_isVeryReasonableSpace B S hS X hX
    (isVeryReasonableSpace_of_isAbsolutelyZariskiLocallyQuasiSeparated B S hS X hX
      (isAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated B S hS X hX hqs)) A
        hA a
    ((isEtale_iff_presheaf_of_yoneda B S hS a).1 ha)
  have hempty : IsEmpty (points B S hS (strat.openPart (N.toNat + 1)).toFunctor) := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨z, hz⟩ := Quot.exists_rep (pointsMap B S hS _ (strat.openPart (N.toNat + 1)).ι y)
    obtain ⟨R, snd, fst, r, hrN, hr, hpb⟩ := hN z.carrier z.siteObject (Iso.refl _)
      (fieldMorphism B S hS X z)
    have hle : r ≤ N.toNat := by simpa using Int.toNat_le_toNat hrN
    exact (hrank _ z ⟨y, hz.symm⟩ hpb hr).not_gt (Nat.lt_succ_of_le (Nat.le_succ_of_le hle))
  refine ⟨N.toNat + 1, strat.openPart, Nat.succ_pos _, strat.openPart_zero,
    subfunctor_eq_sheafify_bot_of_isEmpty_points B S hS hX _ (strat.isOpenSubspace_openPart _).1
      hempty,
    fun p _ ↦ strat.isOpenSubspace_openPart p, fun p _ ↦ strat.openPart_succ_le p, fun p ↦
      strat.stratum p,
    fun p ↦ strat.chart p, fun p ↦ strat.chartHom p, fun p ↦ ?_⟩
  exact ⟨strat.isClosedSubspace_stratum p, strat.range_stratum p, strat.isReduced_stratum p,
    hcomp haqc p,
    strat.isSeparated_chart p, strat.surjective_chartHom p, strat.isEtale_chartHom p,
      strat.isIso_pullback_stratum p⟩

end AlgebraicGeometry.Space

end
