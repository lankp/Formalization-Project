/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BoundedChartTopStratum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification

/-!
# The degree stratification of a chart with universally bounded fibres

Let `U ⟶ X` be a morphism from a scheme to an algebraic space whose fibres are universally bounded.
The degrees of its fibres are bounded, so the stratification of `X` by the degree of the fibre is
finite.

## Main results

* `AlgebraicGeometry.Space.exists_forall_isFiniteLocallyFreeOfRank_le_of_hasUniversallyBounded`: the
  fibres over the field-valued points of `X` are finite locally free of bounded rank
* `AlgebraicGeometry.Space.exists_bound_not_fibre_degree_ge_of_hasUniversallyBounded`: the degrees
  of the fibres are bounded
* `AlgebraicGeometry.Space.exists_max_degree_stratum_of_hasUniversallyBounded`: for a nonempty
  subset of `|X|` there is a largest `d` such that the subset meets the stratum of degree at least
  `d`

## References

* [Stacks Project, Tag 03JI](https://stacks.math.columbia.edu/tag/03JI)
* [Stacks Project, Tag 03JL](https://stacks.math.columbia.edu/tag/03JL)
* [Stacks Project, Tag 086T](https://stacks.math.columbia.edu/tag/086T)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The degrees of the fibres are bounded -/

/-- Let `U ⟶ X` be a morphism from a scheme to an algebraic space with universally bounded fibres.
There is an `N` such that the fibre over every field-valued point of `X` is finite locally free of a
rank at most `N`. -/
theorem exists_forall_isFiniteLocallyFreeOfRank_le_of_hasUniversallyBounded
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {U : BigFppfOver B S hS} (φ : yoneda.obj U ⟶ X)
    (hbdd : HasUniversallyBoundedFibers B S hS U φ) :
    ∃ N : ℕ, ∀ p : FieldValuedPoint B S hS X, ∃ r : ℕ, r ≤ N ∧
      IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map
        ((relativelyRepresentable_of_isAlgebraicSpace B S hS hX φ).snd
          (yonedaEquiv.symm p.value))) r := by
  obtain ⟨n, hn⟩ := hbdd
  refine ⟨n.toNat, fun p => ?_⟩
  obtain ⟨V, q, i, r, hrn, hrank, hsq⟩ :=
    hn p.carrier p.siteObject (Iso.refl _) (yonedaEquiv.symm p.value)
  exact ⟨r, by lia,
    (property_map_iff_of_isPullback B S hS (IsFiniteLocallyFreeOfRank.property.{u} r)
    (relativelyRepresentable_of_isAlgebraicSpace B S hS hX φ) hsq).1 hrank⟩

/-- Let `U ⟶ X` be a morphism from a scheme to an algebraic space with universally bounded fibres.
There is an `N` such that the fibre over a field-valued point of `X` never has degree at least `d`
for `d > N`. -/
theorem exists_bound_not_fibre_degree_ge_of_hasUniversallyBounded
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {U : BigFppfOver B S hS} (φ : yoneda.obj U ⟶ X)
    (hbdd : HasUniversallyBoundedFibers B S hS U φ) :
    ∃ N : ℕ, ∀ (d : ℕ), N < d → ∀ p : FieldValuedPoint B S hS X,
      ¬ (¬ (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsFinite.{u})
              (BigFppfOver.toScheme B S hS)).presheaf
              (pullback.fst (yonedaEquiv.symm p.value) φ) ∨
        ∃ r : ℕ, d ≤ r ∧
          (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
            (BigFppfOver.toScheme B S hS)).presheaf
            (pullback.fst (yonedaEquiv.symm p.value) φ)) := by
  obtain ⟨N, hN⟩ :=
    exists_forall_isFiniteLocallyFreeOfRank_le_of_hasUniversallyBounded B S hS hX φ hbdd
  refine ⟨N, fun d hd p ↦ ?_⟩
  obtain ⟨r, hrN, hr⟩ := hN p
  rw [← degreeGe_iff_presheaf B S hS (relativelyRepresentable_of_isAlgebraicSpace B S hS hX φ)]
  exact not_degreeGe_of_isFiniteLocallyFreeOfRank (k := p.carrier) hr (hrN.trans_lt hd)

/-! ### The largest stratum that meets a set of points -/

/-- Every point of a presheaf comes from its largest subfunctor. -/
theorem range_pointsMap_ι_top {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} :
    Set.range (pointsMap B S hS (⊤ : Subfunctor F).toFunctor (⊤ : Subfunctor F).ι)
      = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ ⟨pointsMap B S hS F (inv (⊤ : Subfunctor F).ι) x, by
    rw [← pointsMap_comp_apply, IsIso.inv_hom_id, pointsMap_id, id_eq]⟩

/-- Let `X = Y₀, Y₁, …` be open subspaces of an algebraic space such that a field-valued point
factors through `Y_d` if and only if it satisfies a condition `D d`, and let `D d` be unsatisfiable
for `d > N`. For every nonempty subset of `|X|` there is a `d ≤ N` such that the subset meets `Y_d`
and does not meet `Y_{d+1}`. -/
theorem exists_max_stratum_meeting
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (Y : ℕ → Subfunctor X) (hY0 : Y 0 = ⊤)
    (hYopen : ∀ d, IsOpenSubspace B S hS (Y d))
    (D : ℕ → FieldValuedPoint B S hS X → Prop)
    (hYD : ∀ (d : ℕ) (p : FieldValuedPoint B S hS X),
      (∃ g : yoneda.obj p.siteObject ⟶ (Y d).toFunctor,
        g ≫ (Y d).ι = yonedaEquiv.symm p.value) ↔ D d p)
    (N : ℕ) (hN : ∀ d : ℕ, N < d → ∀ p : FieldValuedPoint B S hS X, ¬ D d p)
    (W : Set (points B S hS X)) (hWne : W.Nonempty) :
    ∃ d : ℕ, d ≤ N ∧
      (W ∩ Set.range (pointsMap B S hS (Y d).toFunctor (Y d).ι)).Nonempty ∧
      W ∩ Set.range (pointsMap B S hS (Y (d + 1)).toFunctor (Y (d + 1)).ι) = ∅ := by
  let Q (d : ℕ) : Prop := (W ∩ Set.range (pointsMap B S hS (Y d).toFunctor (Y d).ι)).Nonempty
  have hQ0 : Q 0 := by
    simp only [Q]
    rwa [hY0, range_pointsMap_ι_top, Set.inter_univ]
  have hQN (d : ℕ) (hd : N < d) : ¬ Q d := by
    rintro ⟨x, -, hx⟩
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    exact hN d hd p ((hYD d p).1 ((exists_comp_ι_eq_iff_class_mem B S hS hX (hYopen d) p).2 hx))
  obtain ⟨d, hd, hd'⟩ : ∃ d, Q d ∧ ¬ Q (d + 1) := by
    by_contra h
    exact hQN (N + 1) N.lt_succ_self
      (Nat.rec hQ0 (fun d hd ↦ not_not.1 fun hd' ↦ h ⟨d, hd, hd'⟩) (N + 1))
  exact ⟨d, not_lt.1 fun h ↦ hQN d h hd, hd, Set.not_nonempty_iff_eq_empty.1 hd'⟩

/-- Let `U ⟶ X` be a flat and separated morphism from a scheme to an algebraic space, locally of
finite presentation and locally quasi-finite, with universally bounded fibres, and let `W` be a
nonempty subset of `|X|`. In the stratification `X = Y₀ ⊇ Y₁ ⊇ …` of `X` by the degree of the fibre
there is a `d` such that `W` meets `Y_d` and does not meet `Y_{d+1}`. -/
theorem exists_max_degree_stratum_of_hasUniversallyBounded
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {U : BigFppfOver B S hS} (φ : yoneda.obj U ⟶ X)
    (hflat : IsFlat B S hS φ) (hfp : IsLocallyOfFinitePresentation B S hS φ)
    (hsep : IsSeparated B S hS φ) (hlqf : IsLocallyQuasiFinite B S hS φ)
    (hbdd : HasUniversallyBoundedFibers B S hS U φ)
    (W : Set (points B S hS X)) (hWne : W.Nonempty) :
    ∃ (Y : ℕ → Subfunctor X) (d : ℕ),
      Y 0 = ⊤ ∧ Antitone Y ∧ (∀ e, IsOpenSubspace B S hS (Y e)) ∧
      (∀ (e : ℕ) (p : FieldValuedPoint B S hS X),
        (∃ g : yoneda.obj p.siteObject ⟶ (Y e).toFunctor,
            g ≫ (Y e).ι = yonedaEquiv.symm p.value) ↔
          (¬ (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsFinite.{u})
                (BigFppfOver.toScheme B S hS)).presheaf
                (pullback.fst (yonedaEquiv.symm p.value) φ) ∨
            ∃ r : ℕ, e ≤ r ∧
              (MorphismProperty.inverseImage (IsFiniteLocallyFreeOfRank.property.{u} r)
                (BigFppfOver.toScheme B S hS)).presheaf
                (pullback.fst (yonedaEquiv.symm p.value) φ))) ∧
      (W ∩ Set.range (pointsMap B S hS (Y d).toFunctor (Y d).ι)).Nonempty ∧
      W ∩ Set.range (pointsMap B S hS (Y (d + 1)).toFunctor (Y (d + 1)).ι) = ∅ := by
  obtain ⟨Y, hY0, hYanti, hYopen, hYdeg⟩ :=
    exists_antitone_isOpenSubspace_iff_fibre_degree_ge B S hS hX φ hflat hfp hsep hlqf
  obtain ⟨N, hN⟩ := exists_bound_not_fibre_degree_ge_of_hasUniversallyBounded B S hS hX φ hbdd
  obtain ⟨d, -, hmeet, hmiss⟩ :=
    exists_max_stratum_meeting B S hS hX Y hY0 hYopen _ hYdeg N hN W hWne
  exact ⟨Y, d, hY0, hYanti, hYopen, hYdeg, hmeet, hmiss⟩

end AlgebraicGeometry.Space

end
