/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/SmoothProjectiveVariety.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Smooth
public import SchemeTheory.Varieties.Defs.Basic

/-!
# Projective space over a field is a smooth variety

Projective `n`-space `ℙⁿ_S` over a scheme `S` is smooth and quasi-compact over `S`, since it is the
base change of `ℙⁿ_ℤ`, which is smooth and quasi-compact over `Spec ℤ`. Projective `n`-space over a
domain is integral, and projective `n`-space over a field is a variety.

## Main results

* `AlgebraicGeometry.projectiveSpaceOver.smooth`: `ℙⁿ_S ⟶ S` is smooth.
* `AlgebraicGeometry.projectiveSpaceOver.quasiCompact`: `ℙⁿ_S ⟶ S` is quasi-compact.
* `AlgebraicGeometry.projectiveSpaceOverRing.isIntegral`: `ℙⁿ_R` is integral over a domain `R`.
* `AlgebraicGeometry.projectiveSpaceOverRing.isVariety`: `ℙⁿ_k` is a variety over a field `k`.

## References

* [Stacks Project, Tag 0B2P](https://stacks.math.columbia.edu/tag/0B2P)
* [Stacks Project, Tag 01NH](https://stacks.math.columbia.edu/tag/01NH)
* [Stacks Project, Tag 020D](https://stacks.math.columbia.edu/tag/020D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.ProjPolyChart

namespace AlgebraicGeometry

universe u

/-! ### Smoothness -/

/-- Projective `n`-space over the integers is smooth over the terminal scheme `Spec ℤ`. -/
theorem smooth_terminalFrom_projectiveSpaceAtUniverse (n : ℕ) :
    Smooth (terminal.from (projectiveSpaceAtUniverse.{u} n)) := by
  have hiso : IsIso (terminal.from (Spec (CommRingCat.of (ULift.{u} ℤ)))) :=
    isIso_of_isTerminal specULiftZIsTerminal terminalIsTerminal _
  have hbase : projToSpecCoeff (ULift.{u} ℤ) n ≫
      terminal.from (Spec (CommRingCat.of (ULift.{u} ℤ))) =
      terminal.from (projectiveSpaceAtUniverse.{u} n) :=
    terminalIsTerminal.hom_ext _ _
  rw [← hbase]
  exact MorphismProperty.comp_mem @Smooth (projToSpecCoeff (ULift.{u} ℤ) n)
    (terminal.from (Spec (CommRingCat.of (ULift.{u} ℤ))))
    (smooth_projToSpecCoeff (ULift.{u} ℤ) n) inferInstance

namespace projectiveSpaceOver

/-- Projective `n`-space over a scheme `S` is smooth over `S` ([Stacks, Tag 0B2P]). -/
@[stacks 0B2P "projective_space_smooth", ega "IV 17.3.9" "free E, P^n_S"]
instance smooth (n : ℕ) (S : Scheme.{u}) : Smooth (projectiveSpaceOver n S ↘ S) :=
  smooth_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n))).flip
    (smooth_terminalFrom_projectiveSpaceAtUniverse n)

end projectiveSpaceOver

/-! ### Quasi-compactness -/

/-- Projective `n`-space over the integers is quasi-compact over the terminal scheme `Spec ℤ`. -/
theorem quasiCompact_terminalFrom_projectiveSpaceAtUniverse (n : ℕ) :
    QuasiCompact (terminal.from (projectiveSpaceAtUniverse.{u} n)) := by
  have h : CompactSpace (projectiveSpaceAtUniverse.{u} n) := compactSpace_proj (ULift.{u} ℤ) n
  exact (compactSpace_iff_quasiCompact _).mp h

namespace projectiveSpaceOver

/-- Projective `n`-space over a scheme `S` is quasi-compact over `S`. -/
@[stacks 01NH "quasi-compact"]
instance quasiCompact (n : ℕ) (S : Scheme.{u}) :
    QuasiCompact (projectiveSpaceOver n S ↘ S) := by
  have h : QuasiCompact (terminal.from (projectiveSpaceAtUniverse.{u} n)) :=
    quasiCompact_terminalFrom_projectiveSpaceAtUniverse n
  change QuasiCompact (pullback.fst (terminal.from S)
    (terminal.from (projectiveSpaceAtUniverse.{u} n)))
  infer_instance

end projectiveSpaceOver

/-! ### Integrality and the variety structure -/

namespace projectiveSpaceOverRing

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Projective `n`-space over a domain is integral. -/
instance isIntegral [IsDomain R] :
    IsIntegral (projectiveSpaceOverRing n (CommRingCat.of R)) := by
  have e := (DCAG.AlgebraicGeometry.ProjBaseChange.polynomialComparison R n).iso
  refine (isIntegral_iff_irreducibleSpace_and_isReduced _).2 ⟨?_, ?_⟩
  · exact e.hom.homeomorph.irreducibleSpace_iff.mpr inferInstance
  · exact isReduced_of_isOpenImmersion e.hom

/-- Projective `n`-space over a field is a variety over the field ([Stacks, Tag 0B2P]). -/
@[stacks 0B2P "projective_space_variety"]
instance isVariety (k : Type u) [Field k] (n : ℕ) :
    IsVariety k (projectiveSpaceOverRing n (CommRingCat.of k) ↘ Spec (CommRingCat.of k)) :=
  IsVariety.mk

end projectiveSpaceOverRing

end AlgebraicGeometry
