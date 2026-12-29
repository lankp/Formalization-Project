/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/ClopenIdempotent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.ProperGeomConnected.Sections

/-!
# The idempotent global section of a clopen set of a scheme

A clopen subset `U` of a scheme `X` is the nonvanishing locus of exactly one idempotent global
section, the section which is `1` on `U` and `0` on its complement. This file constructs that
section and records how it behaves under pullback and under the "exclusive or" of two
idempotents.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- **The idempotent of a clopen set exists.** A clopen subset of a scheme is the nonvanishing
locus of an idempotent global section. -/
theorem exists_isIdempotentElem_basicOpen_eq (U : Set X) (hU : IsClopen U) :
    ∃ e : Γ(X, ⊤), IsIdempotentElem e ∧ (X.basicOpen e : Set X) = U := by
  classical
  let W : ULift.{u} Bool → X.Opens := fun i ↦
    if i.down then ⟨U, hU.isOpen⟩ else ⟨Uᶜ, hU.isClosed.isOpen_compl⟩
  have hcover : ⊤ ≤ ⨆ i, W i := by
    intro x _
    rw [Opens.mem_iSup]
    by_cases hx : x ∈ U
    · exact ⟨⟨true⟩, hx⟩
    · exact ⟨⟨false⟩, hx⟩
  have hdisj : ∀ i j, i ≠ j → W i ⊓ W j = ⊥ := by
    rintro ⟨i⟩ ⟨j⟩ hij
    have hij' : i ≠ j := fun h ↦ hij (congrArg ULift.up h)
    rw [eq_bot_iff]
    intro x hx
    have h1 : x ∈ W ⟨i⟩ := hx.1
    have h2 : x ∈ W ⟨j⟩ := hx.2
    cases i <;> cases j
    · exact absurd rfl hij'
    · exact absurd (show x ∈ U from h2) (show x ∈ Uᶜ from h1)
    · exact absurd (show x ∈ U from h1) (show x ∈ Uᶜ from h2)
    · exact absurd rfl hij'
  have hbij := DCAG.AlgebraicGeometry.ProperGeomConnected.bijective_piRestrict W hcover hdisj
  obtain ⟨e, he⟩ := hbij.2 fun i ↦ if i.down then 1 else 0
  have hres : ∀ i, (X.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op).hom e =
      if i.down then 1 else 0 := fun i ↦ congrFun he i
  refine ⟨e, ?_, ?_⟩
  · apply hbij.1
    funext i
    simp only [RingHom.pi_apply, map_mul, hres i]
    by_cases hi : i.down <;> simp [hi]
  · ext x
    have hmem : x ∈ X.basicOpen e ↔ ∀ i (hxi : x ∈ W i),
        IsUnit (X.presheaf.germ (W i) x hxi
          ((X.presheaf.map (homOfLE (le_top : W i ≤ ⊤)).op).hom e)) := by
      rw [mem_basicOpen_top]
      refine ⟨fun h i hxi ↦ ?_, fun h ↦ ?_⟩
      · rwa [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]
      · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcover (Set.mem_univ x))
        have := h i hi
        rwa [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res] at this
    change x ∈ X.basicOpen e ↔ x ∈ U
    rw [hmem]
    by_cases hx : x ∈ U
    · refine ⟨fun _ ↦ hx, fun _ i hxi ↦ ?_⟩
      rcases i with ⟨_ | _⟩
      · exact absurd hx hxi
      · rw [hres]; simp
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h hx⟩
      have := h ⟨false⟩ hx
      rw [hres] at this
      simp at this

end AlgebraicGeometry.Scheme

end
