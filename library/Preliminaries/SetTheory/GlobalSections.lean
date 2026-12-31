/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/GlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SetTheory.Cutoff

/-!
# Global sections of a quasi-compact scheme

## Main results

* `AlgebraicGeometry.Scheme.mk_globalSections_le_size`: `#Γ(X, ⊤) ≤ size X` for `X` quasi-compact.
* `AlgebraicGeometry.Scheme.mk_globalSections_le_aleph0`: a scheme of finite type over the integers
  has countably many global sections.
* `Subalgebra.mk_fg_le`: an algebra `A` has at most `max ℵ₀ #A` finitely generated subalgebras.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u v w

/-- An algebra `A` has at most `max ℵ₀ #A` finitely generated subalgebras. -/
theorem Subalgebra.mk_fg_le (R : Type v) (A : Type w) [CommSemiring R] [Semiring A]
    [Algebra R A] : #{S : Subalgebra R A // S.FG} ≤ max ℵ₀ #A := by
  classical
  let enc : {S : Subalgebra R A // S.FG} → List A := fun S ↦ S.2.choose.toList
  have henc : ∀ S, Algebra.adjoin R {a | a ∈ enc S} = S.1 := fun S ↦ by
    simpa [enc] using S.2.choose_spec
  have hinj : Function.Injective enc := fun S T h ↦ Subtype.ext (by rw [← henc S, ← henc T, h])
  exact (mk_le_of_injective hinj).trans (mk_list_le_max A)

namespace AlgebraicGeometry

/-- A quasi-compact scheme `X` has at most `size X` global sections. -/
theorem Scheme.mk_globalSections_le_size (X : Scheme.{u}) [CompactSpace X] :
    #Γ(X, ⊤) ≤ X.size := by
  obtain ⟨I, _, U, -, hU, -⟩ := Scheme.Hom.exists_finite_affineCover (𝟙 X)
  exact Scheme.mk_sections_le_of_eq_iSup hU.symm X.aleph0_le_size fun i ↦
    X.mk_sections_le_size (U i)

/-- The spectrum of the integers has size `ℵ₀`. -/
theorem Scheme.size_terminal : (⊤_ Scheme.{u}).size = ℵ₀ := by
  have e : (⊤_ Scheme.{u}) ≅ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
    IsTerminal.uniqueUpToIso terminalIsTerminal specULiftZIsTerminal
  rw [Scheme.size_congr e, Scheme.size_Spec]
  simp

/-- A scheme of finite type over the integers has countably many global sections. -/
theorem Scheme.mk_globalSections_le_aleph0 (X : Scheme.{u}) [CompactSpace X]
    [LocallyOfFiniteType (terminal.from X)] : #Γ(X, ⊤) ≤ ℵ₀ :=
  X.mk_globalSections_le_size.trans
    ((Scheme.size_le_of_locallyOfFiniteType (terminal.from X)).trans Scheme.size_terminal.le)

end AlgebraicGeometry
