/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceFromQuasicoherentIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallEtaleAffineSectionBaseChange
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules

/-!
# Closed subspaces and quasi-coherent sheaves of ideals

A quasi-coherent sheaf of ideals of an algebraic space is cartesian on affine charts. Therefore it
is the ideal of a closed subspace (Stacks 03MB).

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 0845](https://stacks.math.columbia.edu/tag/0845)
* [Stacks Project, Tag 0846](https://stacks.math.columbia.edu/tag/0846)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe v u

/-- Let `C ⟶ D i` be finitely many ring homomorphisms such that `∏ D i` is faithfully flat over `C`.
Two ideals `N₁ ≤ N₂` of `C` are equal if they generate the same ideal in every `D i`. -/
theorem Ideal.eq_of_le_of_forall_map_le {C : Type u} [CommRing C] {ι : Type v} [Finite ι]
    {D : ι → Type u} [∀ i, CommRing (D i)] [∀ i, Algebra C (D i)]
    [Module.FaithfullyFlat C (∀ i, D i)] {N₁ N₂ : Ideal C} (hle : N₁ ≤ N₂)
    (h : ∀ i, N₂.map (algebraMap C (D i)) ≤ N₁.map (algebraMap C (D i))) :
    N₁ = N₂ := by
  classical
  have _ := Fintype.ofFinite ι
  refine le_antisymm hle fun x hx ↦ ?_
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := ∀ i, D i) N₁, Ideal.mem_comap]
  have hy (i : ι) : ∃ y ∈ N₁.map (algebraMap C (∀ i, D i)), y i = algebraMap C (D i) x := by
    have hmap : (N₁.map (algebraMap C (∀ i, D i))).map (Pi.evalRingHom D i) =
        N₁.map (algebraMap C (D i)) := Ideal.map_map _ _
    have hmem := h i (Ideal.mem_map_of_mem _ hx)
    rw [← hmap] at hmem
    exact (Ideal.mem_map_iff_of_surjective _ (Function.surjective_eval i)).1 hmem
  choose y hyN hyx using hy
  have hsum : algebraMap C (∀ i, D i) x = ∑ i, Pi.single i 1 * y i := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hi ↦ by
      rw [Pi.mul_apply, Pi.single_eq_of_ne hi.symm, zero_mul]) (by simp), Pi.mul_apply,
      Pi.single_eq_same, one_mul, hyx, Pi.algebraMap_apply]
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (hyN i)

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

section Ideal

variable (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)

/-- Let `A' ⟶ A` be a morphism of étale charts. If the sections of a sheaf of ideals over `A`
generate its sections over `A'`, then the base change map to the sections over `A'` is surjective.
-/
theorem surjective_sectionsBaseChange_of_chartIdeal_le_map
    {A A' : SmallEtale B S hS X.1} (m : A' ⟶ A)
    (h : chartIdeal B S hS X N A' ≤
      Ideal.map (chartRestrict (hF := X.2) m) (chartIdeal B S hS X N A)) :
    Function.Surjective (sectionsBaseChange N.toSheafOfModules m) := by
  let _ := chartAlgebra (hF := X.2) m
  have key : ∀ w : chartRing B S hS X.1 X.2 A',
      w ∈ Ideal.map (chartRestrict (hF := X.2) m) (chartIdeal B S hS X N A) →
      ∃ z, (sectionsBaseChange N.toSheafOfModules m z).1 = w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
        obtain ⟨x, hx, rfl⟩ := hw
        refine ⟨(1 : chartRing B S hS X.1 X.2 A') ⊗ₜ ⟨x, hx⟩, ?_⟩
        change (1 : chartRing B S hS X.1 X.2 A') * chartRestrict (hF := X.2) m x = _
        rw [one_mul]
    | zero => exact ⟨0, by rw [map_zero]; rfl⟩
    | add a b _ _ ha hb =>
        obtain ⟨za, hza⟩ := ha
        obtain ⟨zb, hzb⟩ := hb
        refine ⟨za + zb, ?_⟩
        rw [map_add]
        exact congrArg₂ (· + ·) hza hzb
    | smul c a _ ha =>
        obtain ⟨za, hza⟩ := ha
        refine ⟨c • za, ?_⟩
        rw [map_smul]
        exact congrArg (fun t : chartRing B S hS X.1 X.2 A' ↦ c • t) hza
  intro y
  obtain ⟨z, hz⟩ := key _ (h y.2)
  exact ⟨z, Subtype.ext hz⟩

/-- If the sections of a sheaf of ideals over `W` are the base change of its sections over the chart
`U`, then the sections over `U` generate the ideal of sections over `W`. -/
theorem chartIdeal_le_map_of_hasSectionBaseChangeOn
    {U : (smallEtaleRingedSite B S hS X.1 X.2).C} {Q : Over U → Prop}
    (hbc : SmallEtale.HasSectionBaseChangeOn B S hS X.1 X.2
      (SheafOfModules.uliftForPresentation.{u + 1, u, u, u, u + 1}
        (N.toSheafOfModules.over U)) Q)
    (W : Over U) (hQ : Q W) :
    chartIdeal B S hS X N W.left ≤
      Ideal.map (chartRestrict (hF := X.2) W.hom) (chartIdeal B S hS X N U) := by
  have hspan := SmallEtale.globalSectionSpan_eq_top_of_hasSectionBaseChangeOn
    B S hS X.1 X.2 hbc W hQ
  rw [SheafOfModules.globalSectionSpan_eq_span_range] at hspan
  have hspan' := Submodule.eq_top_iff'.1 hspan
  intro y hy
  refine Submodule.span_induction
    (p := fun z _ ↦ (ULift.down z).1 ∈
      Ideal.map (chartRestrict (hF := X.2) W.hom) (chartIdeal B S hS X N U))
    ?_ ?_ ?_ ?_ (hspan' (ULift.up ⟨y, hy⟩))
  · rintro z ⟨x, rfl⟩
    rw [Over.mkIdTerminal.hom_ext ((Over.mkIdTerminal (X := U)).from W)
      (Over.homMk W.hom (by simp))]
    exact Ideal.mem_map_of_mem _ x.down.2
  · exact Ideal.zero_mem _
  · exact fun a b _ _ ha hb ↦ Ideal.add_mem _ ha hb
  · exact fun c a _ ha ↦ Ideal.mul_mem_left _ _ ha

/-- Let `V ⟶ U` be a morphism of affine étale charts and `N` a quasi-coherent sheaf of ideals.
There are finitely many charts `Z i ⟶ V` such that the product of their rings is faithfully flat
over the ring of `V` and the sections of `N` over `U` generate its sections over every `Z i`. -/
private theorem exists_faithfullyFlat_refinement_chartIdeal_le_map
    (hN : N.toSheafOfModules.IsQuasicoherentOnSite) {U V : SmallEtale B S hS X.1}
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj V))
    (f : V ⟶ U) :
    ∃ (n : ℕ) (Z : Fin n → SmallEtale B S hS X.1) (a : ∀ i, Z i ⟶ V),
      (letI : ∀ i, Algebra (chartRing B S hS X.1 X.2 V) (chartRing B S hS X.1 X.2 (Z i)) :=
        fun i ↦ (chartRestrict (hF := X.2) (a i)).toAlgebra
      Module.FaithfullyFlat (chartRing B S hS X.1 X.2 V)
        (∀ i, chartRing B S hS X.1 X.2 (Z i))) ∧
      ∀ i, chartIdeal B S hS X N (Z i) ≤
        Ideal.map (chartRestrict (hF := X.2) (a i ≫ f)) (chartIdeal B S hS X N U) := by
  obtain ⟨k, Y, g, hcov, hbc⟩ :=
    SmallEtale.exists_hasSectionBaseChangeOn_of_isQuasicoherentOnSite B S hS X.1 X.2
      N.toSheafOfModules hN U hU
  obtain ⟨n, Z, a, hZaff, hZmem, -, hfppf⟩ :=
    SmallEtale.exists_finite_affine_etale_ofArrows_le_over B S hS X.1 f hV
      (Sieve.pullback ((Over.mkIdTerminal (X := U)).from (Over.mk f)) (Sieve.ofArrows Y g))
      (((SmallEtale.topology B S hS X.1).over U).pullback_stable _ hcov)
  refine ⟨n, fun i ↦ (Z i).left, fun i ↦ (a i).left, ?_, fun i ↦ ?_⟩
  · let _ : ∀ i, Algebra Γ((BigFppfOver.toScheme B S hS).obj
        ((SmallEtale.toOver B S hS X.1).obj (Over.mk f).left), ⊤)
        Γ((BigFppfOver.toScheme B S hS).obj
          ((SmallEtale.toOver B S hS X.1).obj (Z i).left), ⊤) := fun i ↦
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS X.1).map (a i).left)).appTop.hom.toAlgebra
    exact SmallEtale.faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage
      B S hS X.1 Z a hV hZaff hfppf fun _ ↦ rfl
  · obtain ⟨j, e, -⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 (hZmem i)
    have hw : (a i).left ≫ f = (Z i).hom := Over.w (a i)
    rw [hw]
    exact chartIdeal_le_map_of_hasSectionBaseChangeOn B S hS X N hbc (Z i)
      ⟨hZaff i, j, ⟨e⟩⟩

/-- Let `V ⟶ U` be a morphism of affine étale charts. The base change map from the sections over `U`
of a quasi-coherent sheaf of ideals to its sections over `V` is surjective. -/
theorem surjective_sectionsBaseChange_submodule_unit_of_isQuasicoherentOnSite
    (hN : N.toSheafOfModules.IsQuasicoherentOnSite) {U V : SmallEtale B S hS X.1}
    (hU : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj V))
    (f : V ⟶ U) :
    Function.Surjective (sectionsBaseChange N.toSheafOfModules f) := by
  obtain ⟨n, Z, a, hff, hgen⟩ :=
    exists_faithfullyFlat_refinement_chartIdeal_le_map B S hS X N hN hU hV f
  have hmap : ∀ {A A' : SmallEtale B S hS X.1} (g : A' ⟶ A),
      Ideal.map (chartRestrict (hF := X.2) g) (chartIdeal B S hS X N A) ≤
        chartIdeal B S hS X N A' :=
    fun g ↦ Ideal.map_le_iff_le_comap.2 fun _ hx ↦ N.map_mem g.op hx
  let _ : ∀ i, Algebra (chartRing B S hS X.1 X.2 V) (chartRing B S hS X.1 X.2 (Z i)) :=
    fun i ↦ (chartRestrict (hF := X.2) (a i)).toAlgebra
  have _ : Module.FaithfullyFlat (chartRing B S hS X.1 X.2 V)
      (∀ i, chartRing B S hS X.1 X.2 (Z i)) := hff
  refine surjective_sectionsBaseChange_of_chartIdeal_le_map B S hS X N f
    (Ideal.eq_of_le_of_forall_map_le (D := fun i ↦ chartRing B S hS X.1 X.2 (Z i))
      (hmap f) fun i ↦ ?_).ge
  refine (hmap (a i)).trans ((hgen i).trans ?_)
  rw [chartRestrict_comp, ← Ideal.map_map]
  exact le_rfl

/-- A quasi-coherent sheaf of ideals of an algebraic space is cartesian on affine charts. -/
theorem isCartesianOnAffineCharts_submodule_unit_of_isQuasicoherentOnSite
    (hN : N.toSheafOfModules.IsQuasicoherentOnSite) :
    IsCartesianOnAffineCharts N.toSheafOfModules :=
  isCartesianOnAffineCharts_submodule_unit_of_surjective B S hS X N fun _ _ hU hV f ↦
    surjective_sectionsBaseChange_submodule_unit_of_isQuasicoherentOnSite B S hS X N hN hU hV f

/-- Every quasi-coherent sheaf of ideals of an algebraic space is the ideal of a closed subspace. -/
theorem exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite
    (hN : N.toSheafOfModules.IsQuasicoherentOnSite) :
    ∃ Z : ClosedSubspaces B S hS X.1, definingIdealSheaf B S hS X Z = N :=
  exists_definingIdealSheaf_eq_of_isCartesianOnAffineCharts B S hS X N
    (isCartesianOnAffineCharts_submodule_unit_of_isQuasicoherentOnSite B S hS X N hN)

end Ideal

end AlgebraicGeometry.Space
