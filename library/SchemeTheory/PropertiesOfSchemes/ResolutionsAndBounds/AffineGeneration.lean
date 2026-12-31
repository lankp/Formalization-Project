/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/AffineGeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Coherent.ArtinRees

/-!
# Generation of modules by sections over an affine open

Let `M` be a quasi-coherent module on a scheme `X` and `U` an affine open.

## Main results

* `AlgebraicGeometry.exists_sum_smul_sections_of_span_eq_top`: if the sections `s j` span `Γ(M, U)`,
  then every section of `M` over an open of `U` is locally a combination of the restrictions of the
  `s j`.
* `AlgebraicGeometry.exists_fin_sections_generating_of_isCoherent`: for a coherent module on a
  locally Noetherian scheme there are finitely many such sections.

## References

* [Stacks Project, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 0FZ0](https://stacks.math.columbia.edu/tag/0FZ0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

noncomputable section

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The action of `Γ(X, U)` on sections over a smaller open is that of the restrictions. -/
private theorem smul_moduleOfLE (M : X.Modules) {U V : X.Opens} (h : V ≤ U) (r : Γ(X, U))
    (x : Γ(M, V)) :
    letI := moduleOfLE M h
    r • x = (X.presheaf.map (homOfLE h).op r) • x := rfl

/-- Let the sections `s j` span `Γ(M, U)`, for `M` quasi-coherent and `U` affine. Near every point,
a section of `M` over an open of `U` is a combination of the restrictions of the `s j`. -/
theorem exists_sum_smul_sections_of_span_eq_top (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) {k : ℕ} (s : Fin k → Γ(M, U))
    (hs : Submodule.span Γ(X, U) (Set.range s) = ⊤)
    {V : X.Opens} (hVU : V ≤ U) (t : Γ(M, V)) (p : X) (hp : p ∈ V) :
    ∃ (W : X.Opens) (hWV : W ≤ V) (hWU : W ≤ U), p ∈ W ∧
      ∃ c : Fin k → Γ(X, W),
        M.presheaf.map (homOfLE hWV).op t =
          ∑ j, c j • M.presheaf.map (homOfLE hWU).op (s j) := by
  obtain ⟨a, haV, hpa⟩ := hU.exists_basicOpen_le (V := V) ⟨p, hp⟩ (hVU hp)
  refine ⟨X.basicOpen a, haV, X.basicOpen_le a, hpa, ?_⟩
  let := moduleOfLE M (X.basicOpen_le a)
  have hloc : IsLocalizedModule.Away a (restrictₗ M (X.basicOpen_le a)) :=
    isLocalizedModule_restrictₗ M hU a rfl (X.basicOpen_le a)
  obtain ⟨⟨m, ⟨b, n, (hn : a ^ n = b)⟩⟩, hmb⟩ :=
    IsLocalizedModule.surj (Submonoid.powers a) (restrictₗ M (X.basicOpen_le a))
      (M.presheaf.map (homOfLE haV).op t)
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun Γ(X, U)).1 
    (hs ▸ Submodule.mem_top : m ∈ Submodule.span _ (Set.range s))
  set v := X.presheaf.map (homOfLE (X.basicOpen_le a)).op a with hv
  have hvunit : IsUnit v := X.toRingedSpace.isUnit_res_basicOpen a
  obtain ⟨w, hw⟩ : ∃ w : Γ(X, X.basicOpen a), w * v ^ n = 1 :=
    ⟨↑(hvunit.pow n).unit⁻¹, by simp⟩
  refine ⟨fun j ↦ w * X.presheaf.map (homOfLE (X.basicOpen_le a)).op (d j), ?_⟩
  have hres : (restrictₗ M (X.basicOpen_le a)) m
      = ∑ j, X.presheaf.map (homOfLE (X.basicOpen_le a)).op (d j) •
          M.presheaf.map (homOfLE (X.basicOpen_le a)).op (s j) := by
    rw [← hd, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul]
    exact smul_moduleOfLE M (X.basicOpen_le a) (d j) _
  calc M.presheaf.map (homOfLE haV).op t
      = w • (v ^ n • M.presheaf.map (homOfLE haV).op t) := by rw [← mul_smul, hw, one_smul]
    _ = w • ∑ j, X.presheaf.map (homOfLE (X.basicOpen_le a)).op (d j) •
          M.presheaf.map (homOfLE (X.basicOpen_le a)).op (s j) := by
      rw [← hres, ← hmb, Submonoid.smul_def,
        smul_moduleOfLE M (X.basicOpen_le a) (b : Γ(X, U)), ← hn, hv, map_pow]
    _ = _ := by
        simp only [Finset.smul_sum, mul_smul]

/-- The sections of a coherent module over an affine open of a locally Noetherian scheme are spanned
by finitely many. -/
theorem exists_fin_span_sections_of_isCoherent [IsLocallyNoetherian X] (F : X.Modules)
    [F.IsCoherent] (U : X.affineOpens) :
    ∃ (k : ℕ) (s : Fin k → Γ(F, U.1)), Submodule.span Γ(X, U.1) (Set.range s) = ⊤ :=
  have : Module.Finite Γ(X, U.1) Γ(F, U.1) := moduleFinite_sections F U
  Module.Finite.exists_fin

/-- Let `F` be a coherent module on a locally Noetherian scheme and `U` an affine open. There are
finitely many sections over `U` such that every section of `F` over an open of `U` is locally a
combination of their restrictions. -/
theorem exists_fin_sections_generating_of_isCoherent [IsLocallyNoetherian X] (F : X.Modules)
    [F.IsCoherent] (U : X.affineOpens) :
    ∃ (k : ℕ) (s : Fin k → Γ(F, U.1)),
      ∀ {V : X.Opens}, V ≤ U.1 → ∀ (t : Γ(F, V)) (p : X), p ∈ V →
        ∃ (W : X.Opens) (hWV : W ≤ V) (hWU : W ≤ U.1), p ∈ W ∧
          ∃ c : Fin k → Γ(X, W),
            F.presheaf.map (homOfLE hWV).op t =
              ∑ j, c j • F.presheaf.map (homOfLE hWU).op (s j) := by
  have : F.IsQuasicoherent := _root_.SheafOfModules.isQuasicoherent_of_isCoherent F
  obtain ⟨k, s, hs⟩ := exists_fin_span_sections_of_isCoherent F U
  exact ⟨k, s, fun hVU ↦ exists_sum_smul_sections_of_span_eq_top F U.2 s hs hVU⟩

end AlgebraicGeometry

end
