/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.Basic
public import SchemeTheory.ToricSchemes.Refinement
import SchemeTheory.CohomologyOfSchemes.TwoAffineCharts
import SchemeTheory.ConstructionsOfSchemes.ProjectiveLineFinite
import SchemeTheory.ToricSchemes.Fans.Cone
import SchemeTheory.ToricSchemes.Fans.CutAlgebra

/-!
# The morphism of toric schemes given by a hyperplane

Let `Δ` be a fan and `u` an element of the lattice `M`.  Over the open subscheme
$U_σ = \mathrm{Spec}\,R[S_σ]$ of the toric scheme of `Δ`, the toric scheme of the refinement $Δ_u$
is the union of the affine schemes $U_{σ ∩ H_u^+}$ and $U_{σ ∩ H_u^-}$ with intersection
$U_{σ ∩ H_u^0}$, and it is finite over the projective line over $U_σ$.

## Main results

* `DCAG.Toric.toricScheme.isProper_map_cutFan`: the morphism $X_{Δ_u} → X_Δ$ is proper.
* `DCAG.Toric.toricScheme.fiberDimension_map_cutFan_le`: its fibres have dimension at most
  one.
* `DCAG.Toric.toricScheme.isIso_appTop_pullback_snd` and
  `DCAG.Toric.toricScheme.isZero_rightDerived_sections_pullback`: over $U_σ$ its source has
  the global functions $R[S_σ]$ and no higher cohomology.

## References

* [Lan26m] P. Lank, Lemma B.6.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
open scoped TensorProduct

universe u v

namespace DCAG.Toric.toricScheme

variable {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  (R : Type u) [CommRing R] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Δ : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))} [IsFan Δ] (u : M) (σ : Δ)

/-- The cone $σ ∩ H_u^s$ of the fan $Δ_u$. -/
private abbrev cutCone (s : SignType) : cutFan Δ u := ⟨σ.1 ⊓ signedHalfSpace u s, σ.1, σ.2, s, rfl⟩

/-- The preimage of $U_σ$ in the toric scheme of $Δ_u$. -/
private noncomputable abbrev cutPreimage : Scheme.{u} :=
  pullback (map R (isRefinement_cutFan Δ u)) (ι R Δ σ)

/-- The open immersion of $U_{σ ∩ H_u^s}$ into the preimage of $U_σ$. -/
private noncomputable def chart (s : SignType) :
    affineToricScheme R (cutCone u σ s).1 ⟶ cutPreimage R u σ :=
  pullback.lift (ι R (cutFan Δ u) (cutCone u σ s)) (affineToricMap R inf_le_left)
    (ι_map R _ inf_le_left)

@[reassoc]
private theorem chart_fst (s : SignType) :
    chart R u σ s ≫ pullback.fst _ _ = ι R (cutFan Δ u) (cutCone u σ s) :=
  pullback.lift_fst _ _ _

@[reassoc]
private theorem chart_snd (s : SignType) :
    chart R u σ s ≫ pullback.snd _ _ = affineToricMap R inf_le_left :=
  pullback.lift_snd _ _ _

private instance isOpenImmersion_chart (s : SignType) : IsOpenImmersion (chart R u σ s) := by
  have : IsOpenImmersion (chart R u σ s ≫
      pullback.fst (map R (isRefinement_cutFan Δ u)) (ι R Δ σ)) := by
    rw [chart_fst]
    infer_instance
  exact IsOpenImmersion.of_comp _ (pullback.fst (map R (isRefinement_cutFan Δ u)) (ι R Δ σ))

/-- The preimage of $U_σ$ is the union of $U_{σ ∩ H_u^+}$ and $U_{σ ∩ H_u^-}$. -/
private theorem opensRange_chart_sup :
    (chart R u σ 1).opensRange ⊔ (chart R u σ (-1)).opensRange = ⊤ := by
  let p := pullback.fst (map R (isRefinement_cutFan Δ u)) (ι R Δ σ)
  have key (w) (s : SignType) (hw : p w ∈ (ι R (cutFan Δ u) (cutCone u σ s)).opensRange) :
      w ∈ (chart R u σ s).opensRange := by
    obtain ⟨y, hy⟩ := hw
    refine ⟨y, p.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, chart_fst, hy]
  refine top_le_iff.1 fun w _ ↦ ?_
  have h1 : p w ∈ map R (isRefinement_cutFan Δ u) ⁻¹ᵁ (ι R Δ σ).opensRange :=
    ⟨pullback.snd (map R (isRefinement_cutFan Δ u)) (ι R Δ σ) w, by
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]⟩
  rw [map_preimage_opensRange_ι] at h1
  obtain ⟨⟨⟨τ, hτ⟩, hle⟩, h2⟩ := Opens.mem_iSup.1 h1
  obtain ⟨ρ, -, s, e⟩ := id hτ
  obtain hs | hs : s ≠ -1 ∨ s = -1 := (em (s = -1)).symm
  · exact .inl (key w 1 (opensRange_ι_mono R (le_inf hle fun v hv ↦ by
      simpa using (mem_signedHalfSpace.1 (e.ge hv).2).1 hs) h2))
  · exact .inr (key w (-1) (opensRange_ι_mono R (le_inf hle fun v hv ↦ by
      simpa [hs] using (e.ge hv).2) h2))

/-- The intersection of $U_{σ ∩ H_u^+}$ and $U_{σ ∩ H_u^-}$ is $U_{σ ∩ H_u^0}$. -/
private theorem isPullback_chart :
    IsPullback (affineToricMap R (inf_signedHalfSpace_zero_le σ.1 u 1))
      (affineToricMap R (inf_signedHalfSpace_zero_le σ.1 u (-1)))
      (chart R u σ 1) (chart R u σ (-1)) := by
  have h : (cutCone u σ 0).1 = (cutCone u σ 1).1 ⊓ (cutCone u σ (-1)).1 := by
    ext v
    simp [le_antisymm_iff]
    tauto
  have h1 := isPullback_affineToricMap_ι R h
  rw [← chart_fst, ← chart_fst] at h1
  have w := (cancel_mono (pullback.fst (map R (isRefinement_cutFan Δ u)) (ι R Δ σ))).1
    ((Category.assoc _ _ _).trans (h1.w.trans (Category.assoc _ _ _).symm))
  exact ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s ↦ h1.lift s.fst s.snd (by rw [reassoc_of% s.condition]))
    (fun s ↦ h1.lift_fst _ _ _) (fun s ↦ h1.lift_snd _ _ _)
    fun s m e₁ e₂ ↦ h1.hom_ext (e₁.trans (h1.lift_fst _ _ _).symm)
      (e₂.trans (h1.lift_snd _ _ _).symm)⟩⟩

/-- The homomorphism $R[S_σ][t] → R[S_τ]$ that maps `t` to $χ^m$, for cones $τ ⊆ σ$ and an element
`m` of $S_τ$. -/
private noncomputable def coord {σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} (hle : τ ≤ σ) {m : M}
    (hm : m ∈ dualMonoid τ) :
    (AddMonoidAlgebra R (dualMonoid σ))[X] →+* AddMonoidAlgebra R (dualMonoid τ) :=
  eval₂RingHom (AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion (dualMonoid_anti hle)))
    (.single (⟨m, hm⟩ : dualMonoid τ) (1 : R))

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
private theorem coord_X {σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} (hle : τ ≤ σ) {m : M}
    (hm : m ∈ dualMonoid τ) : coord R hle hm X = .single (⟨m, hm⟩ : dualMonoid τ) (1 : R) :=
  eval₂_X _ _

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
private theorem specMap_coord_comp_C {σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} (hle : τ ≤ σ)
    {m : M} (hm : m ∈ dualMonoid τ) :
    affineToricMap R hle = Spec.map (CommRingCat.ofHom ((coord R hle hm).comp C)) := by
  rw [coord]
  exact congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (eval₂RingHom_comp_C _ _).symm

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- The locus of $U_τ$ where $χ^m$ is invertible is $U_{τ ∩ H_m^0}$. -/
private theorem mem_range_of_coord_X {σ τ ρ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}
    (hτ : IsRationalCone τ) (hle : τ ≤ σ) {m : M} (hm : m ∈ dualMonoid τ)
    (h : τ ⊓ signedHalfSpace m 0 = ρ) (hρ : ρ ≤ τ)
    (q : PrimeSpectrum (AddMonoidAlgebra R (dualMonoid τ))) (hq : coord R hle hm X ∉ q.asIdeal) :
    q ∈ Set.range (PrimeSpectrum.comap (AddMonoidAlgebra.mapDomainRingHom R
      (AddSubmonoid.inclusion (dualMonoid_anti hρ)))) := by
  obtain ⟨_, e⟩ := hτ.opensRange_affineToricMap R hm h hρ
  rw [coord_X] at hq
  exact e.ge hq

/-- The preimage of $U_σ$ is finite over the projective line over $U_σ$. -/
private theorem exists_isFinite_hom :
    ∃ h : cutPreimage R u σ ⟶ projectiveLine (AddMonoidAlgebra R (dualMonoid σ.1)),
      IsFinite h ∧ h ≫ (projectiveLine _ ↘ Spec (.of _)) = pullback.snd _ _ := by
  have hu : u ∈ dualMonoid (cutCone u σ 1).1 := fun v hv ↦ by simpa using hv.2
  have hu' : -u ∈ dualMonoid (cutCone u σ (-1)).1 := fun v hv ↦ by simpa using hv.2
  have hσ := IsFan.isRationalCone σ.1 σ.2
  have h0 : (cutCone u σ 1).1 ⊓ signedHalfSpace u 0 = (cutCone u σ 0).1 :=
    le_antisymm (inf_le_inf_right _ inf_le_left)
      (le_inf (inf_signedHalfSpace_zero_le σ.1 u 1) inf_le_right)
  have h0' : (cutCone u σ (-1)).1 ⊓ signedHalfSpace (-u) 0 = (cutCone u σ 0).1 :=
    (congrArg _ (signedHalfSpace_neg u 0)).trans
      (le_antisymm (inf_le_inf_right _ inf_le_left)
        (le_inf (inf_signedHalfSpace_zero_le σ.1 u (-1)) inf_le_right))
  have hX : AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion
      (dualMonoid_anti (inf_signedHalfSpace_zero_le σ.1 u 1))) (coord R inf_le_left hu X) *
      AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion
        (dualMonoid_anti (inf_signedHalfSpace_zero_le σ.1 u (-1)))) (coord R inf_le_left hu' X) =
      1 := by
    simp only [coord_X, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one]
    exact congrArg (AddMonoidAlgebra.single · (1 : R)) (Subtype.ext (add_neg_cancel u))
  exact exists_isFinite_hom_projectiveLine (φ₁ := coord R inf_le_left hu)
    (φ₂ := coord R inf_le_left hu') (opensRange_chart_sup R u σ) (isPullback_chart R u σ)
    ((chart_snd R u σ 1).trans (specMap_coord_comp_C R _ hu))
    ((chart_snd R u σ (-1)).trans (specMap_coord_comp_C R _ hu')) hX
    (hσ.finite_eval₂RingHom R rfl inf_le_left hu)
    (hσ.finite_eval₂RingHom R (congrArg _ (signedHalfSpace_neg u 1)) inf_le_left hu')
    (mem_range_of_coord_X R (hσ.inf_signedHalfSpace u 1) _ hu h0
      (inf_signedHalfSpace_zero_le σ.1 u 1))
    (mem_range_of_coord_X R (hσ.inf_signedHalfSpace u (-1)) _ hu' h0'
      (inf_signedHalfSpace_zero_le σ.1 u (-1)))

/-- **Lemma B.6** (`lem:cd2-toric-step`), properness for toric schemes over a ring: the morphism
$X_{Δ_u} → X_Δ$ is proper. -/
theorem isProper_map_cutFan : IsProper (map R (isRefinement_cutFan Δ u)) := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) (openCover R Δ)).2 fun σ ↦ ?_
  obtain ⟨h, _, e⟩ := exists_isFinite_hom R u σ
  change IsProper (pullback.snd (map R (isRefinement_cutFan Δ u)) (ι R Δ σ))
  exact e ▸ isProper_of_isFinite_hom_projectiveLine h

/-- **Lemma B.6** (`lem:cd2-toric-step`), the fibres for toric schemes over a ring: the fibres of
$X_{Δ_u} → X_Δ$ have dimension at most one. -/
theorem fiberDimension_map_cutFan_le (x : toricScheme R Δ) :
    (map R (isRefinement_cutFan Δ u)).fiberDimension x ≤ 1 := by
  obtain ⟨σ, y, rfl⟩ := exists_ι_eq R Δ x
  obtain ⟨h, _, e⟩ := exists_isFinite_hom R u σ
  have := isProper_map_cutFan R (Δ := Δ) u
  have h1 := congrFun (Scheme.Hom.fiberDimension_pullback_snd
    (map R (isRefinement_cutFan Δ u)) (ι R Δ σ)) y
  exact h1.symm.trans_le (e ▸ fiberDimension_le_one_of_isFinite_hom_projectiveLine h y)

/-- **Lemma B.6** (`lem:cd2-toric-step`), the functions over $U_σ$: the functions on the preimage of
$U_σ$ in the toric scheme of $Δ_u$ are the elements of $R[S_σ]$. -/
theorem isIso_appTop_pullback_snd :
    IsIso (pullback.snd (map R (isRefinement_cutFan Δ u)) (ι R Δ σ)).appTop :=
  DCAG.Cohomology.isIso_appTop_of_affine_charts (opensRange_chart_sup R u σ)
    (isPullback_chart R u σ).w (chart_snd R u σ 1) (chart_snd R u σ (-1))
    (existsUnique_map_eq_and_map_eq R σ.1 u)

/-- **Lemma B.6** (`lem:cd2-toric-step`), the cohomology over $U_σ$: the structure sheaf of the
preimage of $U_σ$ in the toric scheme of $Δ_u$ has no higher cohomology. -/
theorem isZero_rightDerived_sections_pullback {q : ℕ} (hq : 0 < q) :
    IsZero (((DCAG.Cohomology.sectionsFunctor
      (pullback (map R (isRefinement_cutFan Δ u)) (ι R Δ σ)) ⊤).rightDerived q).obj
        (SheafOfModules.unit
          (pullback (map R (isRefinement_cutFan Δ u)) (ι R Δ σ)).ringCatSheaf)) :=
  DCAG.Cohomology.isZero_rightDerived_sections_unit_of_affine_charts (opensRange_chart_sup R u σ)
    (isPullback_chart R u σ) (exists_map_sub_map_eq R σ.1 u) hq

/-- **Lemma B.6** (`lem:cd2-toric-step`), the charts: let `T` be an affine scheme over
$\mathrm{Spec}\,R$.  Every point of $X_Δ ×_{\mathrm{Spec}\,R} T$ lies in an affine open subscheme
`Z` such that the base change `W` of $X_{Δ_u} → X_Δ$ to `Z` has the global functions of `Z` and no
higher cohomology of the structure sheaf: `Z` is $\mathrm{Spec}\,Λ[S_σ]$ for the ring `Λ` of `T`. -/
theorem exists_affine_chart {T : Scheme.{u}} [IsAffine T] (t : T ⟶ Spec (.of R))
    (z : ↥(pullback (toSpec R Δ) t)) :
    ∃ (Z W : Scheme.{u}) (j : Z ⟶ pullback (toSpec R Δ) t) (π : W ⟶ Z)
      (k : W ⟶ toricScheme R (cutFan Δ u)), IsAffine Z ∧ IsOpenImmersion j ∧ QuasiCompact j ∧
        z ∈ Set.range j ∧
        IsPullback k π (map R (isRefinement_cutFan Δ u)) (j ≫ pullback.fst (toSpec R Δ) t) ∧
        IsIso π.appTop ∧ ∀ q, 0 < q → IsZero (((DCAG.Cohomology.sectionsFunctor W ⊤).rightDerived
          q).obj (SheafOfModules.unit W.ringCatSheaf)) := by
  let φ : CommRingCat.of R ⟶ Γ(T, ⊤) := Spec.preimage (T.isoSpec.inv ≫ t)
  let : Algebra R Γ(T, ⊤) := φ.hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap R Γ(T, ⊤))) = T.isoSpec.inv ≫ t :=
    Spec.map_preimage _
  have sq : IsPullback (baseChange R Δ Γ(T, ⊤)) (toSpec Γ(T, ⊤) Δ ≫ T.isoSpec.inv) (toSpec R Δ) t :=
    (isPullback_baseChange R Δ Γ(T, ⊤)).of_iso (Iso.refl _) (Iso.refl _) T.isoSpec.symm (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [hφ])
  obtain ⟨σ, y, hy⟩ := exists_ι_eq Γ(T, ⊤) Δ (sq.isoPullback.inv z)
  let j := ι Γ(T, ⊤) Δ σ ≫ sq.isoPullback.hom
  have hj : IsOpenImmersion j := inferInstance
  refine ⟨_, _, j, pullback.snd (map Γ(T, ⊤) (isRefinement_cutFan Δ u)) (ι Γ(T, ⊤) Δ σ),
    pullback.fst _ _ ≫ baseChange R (cutFan Δ u) Γ(T, ⊤), inferInstance, hj, ?_, ⟨y, ?_⟩, ?_,
    isIso_appTop_pullback_snd Γ(T, ⊤) u σ,
    fun q hq ↦ isZero_rightDerived_sections_pullback Γ(T, ⊤) u σ hq⟩
  · have : QuasiCompact (j ≫ pullback.snd (toSpec R Δ) t) := inferInstance
    exact .of_comp j (pullback.snd (toSpec R Δ) t)
  · rw [Scheme.Hom.comp_apply, hy]
    exact congr($(sq.isoPullback.inv_hom_id) z)
  · have e : j ≫ pullback.fst (toSpec R Δ) t = ι Γ(T, ⊤) Δ σ ≫ baseChange R Δ Γ(T, ⊤) := by
      rw [Category.assoc, sq.isoPullback_hom_fst]
    rw [e]
    exact (IsPullback.of_hasPullback _ _).paste_horiz (isPullback_baseChange_map R Γ(T, ⊤) _)

end DCAG.Toric.toricScheme
