/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/AbelianTorsion/Cube/OpenAtUnit/FormalNeighbourhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.NonvanishingSectionNearFibre
public import SchemeTheory.SemistableReduction.Curves.Models.PicardTorsionInjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# An invertible module trivial on every thickening of a fibre is trivial near the fibre

Let `R` be a Noetherian ring, `I ⊆ R` an ideal, `f : P ⟶ Spec R` a proper morphism and `ℒ` an
invertible `𝒪_P`-module.  Write `P_n = P ×_{Spec R} Spec(R / I^{n+1})` for the thickenings of
`P_0 = P ×_{Spec R} Spec(R / I)`.  If `ℒ` is trivial on every `P_n`, then:

* some global section `s` of `ℒ` vanishes at no point of `P_0`;
* for every point `x ∈ Spec R` with `I ⊆ 𝔭_x`, `ℒ` is trivial over `P ×_{Spec R} U` for some open
  neighbourhood `U` of `x`.

The first statement is the stabilization clause of the theorem on formal functions at `p = 0`
([Stacks, Tag 02OB], with [Stacks, Tag 02O8] proved): the images in `Γ(ℒ / Iℒ)` of
`Γ(ℒ / I^{c+1}ℒ)` and of `Γ(ℒ)` agree for some `c`, and a trivialization of `ℒ` on `P_c` gives a
generator of `ℒ / I^{c+1}ℒ`.  The second is the tube lemma for the closed map `f`,
`AlgebraicGeometry.SheafOfModules.exists_isTrivial_modulePullback_fst_ι_of_mem_nonvanishingLocus`.

This is the general form of the argument of
`DCAG.Models.RegularProperModelSituation.nonempty_iso_unit_of_forall_truncation`, where `R` is a
discrete valuation ring and `I` its maximal ideal; it is step 1(b) of the cube proof.

## References

* [Stacks Project, Tag 02OB](https://stacks.math.columbia.edu/tag/02OB)
* [Stacks Project, Tag 0EL1](https://stacks.math.columbia.edu/tag/0EL1)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.FormalFunctions (baseIdealSheaf baseIdealSheaf_pow
  moduleGlobalSectionsRightDerivedZeroIso)
open DCAG.Algebraization (idealPowerQuotient idealPowerMultiple idealPowerQuotientDrop idealQuotientPushforwardIso idealQuotientPushforwardMap_π idealPowerQuotientDrop_π idealPowerQuotientDrop_π_assoc)

universe u

namespace DCAG.FormalNeighbourhood

variable {R : Type u} [CommRing R] {P : Scheme.{u}} (f : P ⟶ Spec (.of R)) (I : Ideal R)

/-! ### The thickenings -/

/-- The closed immersion `Spec(R / I^{n+1}) ⟶ Spec R`. -/
abbrev truncationBase (n : ℕ) : Spec (.of (R ⧸ I ^ (n + 1))) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1))))

/-- The thickening `P_n = P ×_{Spec R} Spec(R / I^{n+1})`. -/
abbrev truncation (n : ℕ) : Scheme.{u} := pullback f (truncationBase I n)

/-- The closed immersion `P_n ⟶ P`. -/
abbrev truncationι (n : ℕ) : truncation f I n ⟶ P := pullback.fst f (truncationBase I n)

/-- `Spec(R / I^{n+1}) ⟶ Spec R` is a closed immersion. -/
instance isClosedImmersion_truncationBase (n : ℕ) :
    IsClosedImmersion (truncationBase I n) :=
  IsClosedImmersion.spec_of_quotient_mk (R := .of R) _

/-- `P_n ⟶ P` is a closed immersion. -/
instance isClosedImmersion_truncationι (n : ℕ) : IsClosedImmersion (truncationι f I n) :=
  inferInstanceAs (IsClosedImmersion (pullback.fst f (truncationBase I n)))

/-- The ideal sheaf of `P_n ⊆ P` is `(I · 𝒪_P) ^ (n + 1)`. -/
theorem ker_truncationι (n : ℕ) :
    (truncationι f I n).ker = baseIdealSheaf R I f ^ (n + 1) := by
  rw [← baseIdealSheaf_pow]
  exact (DCAG.PuncturedSpectrumPicard.baseIdealSheaf_eq_ker_pullback_fst _ _ _).symm

variable (L : P.Modules) [L.IsQuasicoherent]

/-- **The theorem on formal functions at `p = 0`.** For a coherent `ℒ` there is a `c` such that
every global section of `ℒ / I^{c+1}ℒ` agrees in `ℒ / Iℒ` with a global section of `ℒ`. -/
theorem exists_forall_exists_π_eq_drop [IsNoetherianRing R] [IsProper f] (L : P.Modules)
    (hL : DCAG.SheafOfModules.IsCoherent L) :
    ∃ c : ℕ, ∀ t : Γ(idealPowerQuotient (baseIdealSheaf R I f) (c + 1) L, ⊤),
      ∃ s : Γ(L, ⊤),
        (cokernel.π (C := P.Modules)
            (idealPowerMultiple (baseIdealSheaf R I f) (0 + 1) L).ι).app ⊤ s =
          (idealPowerQuotientDrop (baseIdealSheaf R I f) (Nat.le_add_left 1 c) L).app ⊤ t := by
  obtain ⟨c, -, -, hrange⟩ :=
    DCAG.Cohomology.FormalFunctions.exists_uniform_bound_cohomology_idealPowerQuotient
      R f inferInstance I L hL 0
      DCAG.FormalFunctions.isReesFinite_cohomologyIdealPowerSystem
  refine ⟨c, fun t => ?_⟩
  have hr := hrange 1 (c + 1) (by omega)
  set E := moduleGlobalSectionsRightDerivedZeroIso P
  set t' := (E.inv.app _).hom t
  have hmem : (((AlgebraicGeometry.moduleGlobalSections P).rightDerived 0).map
      (idealPowerQuotientDrop (baseIdealSheaf R I f) (Nat.le_add_left 1 c) L)).hom t' ∈
      LinearMap.range (((AlgebraicGeometry.moduleGlobalSections P).rightDerived 0).map
        (cokernel.π (C := P.Modules)
          (idealPowerMultiple (baseIdealSheaf R I f) 1 L).ι)).hom := by
    rw [← hr]
    exact ⟨t', rfl⟩
  obtain ⟨s', hs'⟩ := hmem
  refine ⟨(E.hom.app L).hom s', ?_⟩
  have nat {A B : P.Modules} (g : A ⟶ B) (u) := LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.1 (E.hom.naturality g)) u
  have h1 := nat (cokernel.π (C := P.Modules)
    (idealPowerMultiple (baseIdealSheaf R I f) 1 L).ι) s'
  have h2 := nat (idealPowerQuotientDrop (baseIdealSheaf R I f) (Nat.le_add_left 1 c) L) t'
  have h3 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 (E.inv_hom_id_app
    (idealPowerQuotient (baseIdealSheaf R I f) (c + 1) L))) t
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_id,
    LinearMap.id_coe] at h1 h2 h3
  have h3' : (E.hom.app _).hom t' = t := h3
  refine h1.symm.trans ?_
  rw [hs', h2, h3']
  rfl

end DCAG.FormalNeighbourhood

end
