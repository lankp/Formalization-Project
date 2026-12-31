/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleChartsOverBase/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Basic
public import SchemeTheory.ConstructionsOfSchemes.AmpleImmersionReduction.Generation
public import SchemeTheory.ConstructionsOfSchemes.ProjGlobalSectionsAppTop.Consumers
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers

/-!
# Affine charts of an ample module over a base

Let `ℒ` be an ample invertible module on `X` and `f : X ⟶ S` a morphism. Finitely many sections of
one power of `ℒ` have affine nonvanishing opens that cover `X`, each with image in an affine open of
`S`. This is the first step of the embedding into projective space.

## Main results

* `DCAG.AmpleChartsOverBase.exists_pos_affine_nvOpen_le_preimage`: every point has an affine
  neighbourhood `X_s` with image in an affine open of `S`.
* `DCAG.AmpleChartsOverBase.exists_generating_family_over_of_isAmple`: the family of sections.
* `DCAG.AmpleChartsOverBase.exists_generating_family_finiteType_of_isAmple`: if `f` is locally of
  finite type, the rings of the charts are of finite type over those of the affine opens of `S`.

## References

* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01T2](https://stacks.math.columbia.edu/tag/01T2)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Ample DCAG.ProjectiveFromSections

universe u

namespace DCAG.AmpleChartsOverBase

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]

/-- For an ample `ℒ` on `X` and a morphism `f : X ⟶ S`, every point of `X` lies in an affine open
`X_s`, for a section `s` of a positive power of `ℒ`, with image in an affine open of `S`. -/
theorem exists_pos_affine_nvOpen_le_preimage (hL : IsAmple X L) {S : Scheme.{u}} (f : X ⟶ S)
    (x : X) :
    ∃ (n : ℕ) (s : Γ(tensorPowModule X L (n : ℤ), ⊤)) (V : S.Opens),
      1 ≤ n ∧ IsAffineOpen V ∧ IsAffineOpen (nvOpen (tensorPowModule X L (n : ℤ)) s) ∧
        x ∈ nvOpen (tensorPowModule X L (n : ℤ)) s ∧
        nvOpen (tensorPowModule X L (n : ℤ)) s ≤ f ⁻¹ᵁ V := by
  obtain ⟨-, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.base x)) isOpen_univ
  obtain ⟨n, hn, s, haff, hxs, hsV⟩ :=
    DCAG.SectionExtension.isBasisAffineNonvanishing_of_isAmple X L hL x (f ⁻¹ᵁ V) hxV
  exact ⟨n, s, V, hn, hV, haff, hxs, hsV⟩

/-- A finite family of global sections, indexed by `Fin (n + 1)` after adding zeros. -/
theorem exists_fin_family {M : X.Modules} {ι : Type*} [Finite ι] (t : ι → Γ(M, ⊤)) :
    ∃ (n : ℕ) (s : Fin (n + 1) → Γ(M, ⊤)) (φ : ι → Fin (n + 1)),
      (∀ i, s (φ i) = t i) ∧ ∀ j, s j = 0 ∨ ∃ i, φ i = j := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨n, Fin.lastCases 0 fun k ↦ t (e.symm k), fun i ↦ (e i).castSucc, fun i ↦ by simp,
    Fin.lastCases (Or.inl (by simp)) fun k ↦ Or.inr ⟨e.symm k, by simp⟩⟩

/-- For an ample `ℒ` on `X` and a morphism `f : X ⟶ S`, finitely many global sections of one
positive power of `ℒ` generate it, and their nonvanishing opens are affine, each with image in an
affine open of `S`. -/
theorem exists_generating_family_over_of_isAmple (hL : IsAmple X L) {S : Scheme.{u}} (f : X ⟶ S) :
    ∃ (N : ℕ) (n : ℕ) (s : Fin (n + 1) → Γ(tensorPowModule X L (N : ℤ), ⊤)),
      1 ≤ N ∧ GeneratesStalks s ∧ (∀ i, IsAffineOpen (nvCover s i)) ∧
        ∀ i, ∃ V : S.Opens, IsAffineOpen V ∧ nvCover s i ≤ f ⁻¹ᵁ V := by
  have := hL.compactSpace
  choose m a V hm hVaff haff hmem hle using exists_pos_affine_nvOpen_le_preimage L hL f
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover
    (fun y : X ↦ (nvOpen (tensorPowModule X L (m y : ℤ)) (a y) : Set X))
    (fun y ↦ (nvOpen (tensorPowModule X L (m y : ℤ)) (a y)).2)
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hmem x⟩
  choose b hb using fun y : X ↦
    DCAG.AmpleFiniteAvoidance.exists_powSections_nvLocus_eq L (m y) (a y)
  obtain ⟨N, b', hN, hb'⟩ := DCAG.FinGenFromCover.exists_common_degree_family L
    (ι := {y : X // y ∈ F}) (fun i ↦ m i.1) (fun i ↦ hm i.1) fun i ↦ b i.1
  choose t ht using fun i : {y : X // y ∈ F} ↦
    DCAG.SectionExtension.exists_tensorPow_section_nonvanishingLocus_eq L N (b' i)
  obtain ⟨n, s, φ, hs, h0⟩ := exists_fin_family t
  have hcs (i) : nvCover s (φ i) = nvOpen (tensorPowModule X L (m i.1 : ℤ)) (a i.1) := by
    refine TopologicalSpace.Opens.ext ?_
    rw [nvCover, hs, DCAG.NonvanishingOpen.coe_nonvanishingOpen,
      DCAG.NonvanishingOpen.coe_nonvanishingOpen, ht, hb', hb]
  have hP (j) : IsAffineOpen (nvCover s j) ∧
      ∃ V : S.Opens, IsAffineOpen V ∧ nvCover s j ≤ f ⁻¹ᵁ V := by
    obtain h | ⟨i, rfl⟩ := h0 j
    · rw [show nvCover s j = ⊥ from TopologicalSpace.Opens.ext (by
        rw [nvCover, h, DCAG.NonvanishingOpen.coe_nonvanishingOpen, nonvanishingLocus_zero]; simp)]
      exact ⟨isAffineOpen_bot X, ⊥, isAffineOpen_bot S, bot_le⟩
    · exact hcs i ▸ ⟨haff _, V _, hVaff _, hle _⟩
  refine ⟨N, n, s, hN, DCAG.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem _
    fun x ↦ ?_, fun i ↦ (hP i).1, fun i ↦ (hP i).2⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
  exact ⟨φ ⟨y, hy⟩, by rwa [hcs]⟩

/-- Let `ℒ` be ample on `X` and `f : X ⟶ S` locally of finite type. Finitely many global sections of
one positive power of `ℒ` generate it, and their nonvanishing opens `X_i` are affine with image in
affine opens `V_i` of `S` such that `Γ(S, V_i) ⟶ Γ(X, X_i)` is of finite type. -/
theorem exists_generating_family_finiteType_of_isAmple (hL : IsAmple X L) {S : Scheme.{u}}
    (f : X ⟶ S) [LocallyOfFiniteType f] :
    ∃ (N : ℕ) (n : ℕ) (s : Fin (n + 1) → Γ(tensorPowModule X L (N : ℤ), ⊤)),
      1 ≤ N ∧ GeneratesStalks s ∧ (∀ i, IsAffineOpen (nvCover s i)) ∧
        ∀ i, ∃ (V : S.Opens) (_ : IsAffineOpen V) (e : nvCover s i ≤ f ⁻¹ᵁ V),
          RingHom.FiniteType (f.appLE V (nvCover s i) e).hom := by
  obtain ⟨N, n, s, hN, hgen, haff, hover⟩ := exists_generating_family_over_of_isAmple L hL f
  refine ⟨N, n, s, hN, hgen, haff, fun i ↦ ?_⟩
  obtain ⟨V, hV, hle⟩ := hover i
  exact ⟨V, hV, hle, AlgebraicGeometry.HasRingHomProperty.appLE @LocallyOfFiniteType f
    ‹LocallyOfFiniteType f› ⟨V, hV⟩ ⟨nvCover s i, haff i⟩ hle⟩

end DCAG.AmpleChartsOverBase
