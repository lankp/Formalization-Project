/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/CoherentExtension/ArtinReesSeparation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Coherent.ArtinRees
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Separating a quasi-coherent torsion subsheaf from a high ideal power

Let `X` be a Noetherian scheme, `F` a coherent `𝒪_X`-module, `I ⊆ 𝒪_X` a quasi-coherent sheaf of
ideals and `G ⊆ F` a quasi-coherent subsheaf which is annihilated by `I ^ n`. Artin–Rees then
separates `G` from a sufficiently high ideal power: there is an `m` with

`I ^ m F ⊓ G = 0`.

Indeed Artin–Rees supplies a single `c` with `I ^ m F ⊓ G = I ^ (m - c) (I ^ c F ⊓ G)` for all
`m ≥ c`, and taking `m = n + c` bounds the right-hand side by `I ^ n G`, which is zero.

This is the step on which the surjectivity half of [Stacks, Tag 01YB] turns. There the subsheaf
`G` is the subsheaf `F_n` of sections annihilated by `I ^ n`, taken at an exponent where the
ascending chain of those subsheaves has become constant, and the conclusion is that `F' = I ^ m F`
agrees with `F` away from the closed subscheme cut out by `I` while having no `I`-power torsion at
all. The last two results below record that specialization.

## Main results

* `AlgebraicGeometry.exists_idealPow_smul_inf_eq_bot` — the separation statement above.

## Implementation notes

No `@[stacks 01YB]` attribute is placed here. Tag 01YB is the canonical isomorphism
`colim_n Hom(I ^ n G, F) ≅ Hom_{𝒪_U}(G|_U, F|_U)`, and these are lemmas used in proving it, not
that statement or any part of it.

Everything is phrased on the modules of sections over affine opens, which is the form in which
Artin–Rees is available (`AlgebraicGeometry.exists_ideal_pow_smul_inf_eq`) and the form in which
its consumers use it: quasi-coherent subsheaves of a quasi-coherent sheaf are determined by their
sections over affine opens, so an equality tested there is an equality of subsheaves.

The ideal power `AlgebraicGeometry.idealPower` is a least subsheaf rather than a sectionwise
power, so the containment of the sectionwise power in it needs the defining infimum property;
that is `AlgebraicGeometry.pow_sections_le_idealPower`, and it is what converts membership in the
annihilator subsheaf into annihilation by the sections of `I ^ n`. It and
`AlgebraicGeometry.smul_eq_zero_of_mem_idealPowerAnnihilator` live beside the definition of the
annihilator subsheaf, in
`StacksFrontier.AlgebraicGeometry.Properties.IdealPowerAnnihilatorQuasicoherent`, together with the
quasi-coherence of that subsheaf which the two results below now obtain by instance search
instead of as a hypothesis.

## References

* [Stacks Project, Tag 01YA](https://stacks.math.columbia.edu/tag/01YA)
* [Stacks Project, Tag 01PQ](https://stacks.math.columbia.edu/tag/01PQ)
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- **The Artin–Rees separation step of Stacks Project, Tag 01YB.** On a Noetherian scheme, a
quasi-coherent subsheaf `G` of a coherent sheaf `F` annihilated by `I ^ n` meets a sufficiently
high ideal multiple of `F` in zero: there is an `m` with `I ^ m F ⊓ G = 0` on every affine open.

Artin–Rees (Tag 01YA) gives a single `c` valid on all affine opens, and `m = n + c` works. -/
theorem exists_idealPow_smul_inf_eq_bot [IsNoetherian X] (F : X.Modules) [F.IsCoherent]
    (G : F.Submodule) [G.toSheafOfModules.IsQuasicoherent]
    (I : (SheafOfModules.unit.{u} X.ringCatSheaf).Submodule)
    [I.toSheafOfModules.IsQuasicoherent] (n : ℕ)
    (hG : ∀ U : X.affineOpens,
      (show Ideal Γ(X, U.1) from I.toSubmodule.obj (op U.1)) ^ n •
          (show Submodule Γ(X, U.1) Γ(F, U.1) from G.toSubmodule.obj (op U.1)) =
        ⊥) :
    ∃ m : ℕ, ∀ U : X.affineOpens,
      ((show Ideal Γ(X, U.1) from I.toSubmodule.obj (op U.1)) ^ m •
            (⊤ : Submodule Γ(X, U.1) Γ(F, U.1))) ⊓
          G.toSubmodule.obj (op U.1) =
        ⊥ := by
  obtain ⟨c, hc⟩ := exists_ideal_pow_smul_inf_eq F G I
  refine ⟨n + c, fun U ↦ ?_⟩
  have h := hc (n + c) (Nat.le_add_left c n) U
  rw [← h, Nat.add_sub_cancel]
  refine le_antisymm (le_trans (smul_mono_right _ inf_le_right) ?_) bot_le
  exact le_of_eq (hG U)

end AlgebraicGeometry
