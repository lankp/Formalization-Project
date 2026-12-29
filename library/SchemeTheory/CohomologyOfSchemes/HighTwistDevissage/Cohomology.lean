/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HighTwistDevissage/Cohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.SectionsExact.Discharge
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Descending

/-!
# Descending dévissage in the cohomology of `𝒪_X`-modules

`library/SchemeTheory/CohomologyOfSchemes/HighTwistDevissage/Descending.lean` proves the descending
dévissage principle for an abstract cohomological δ-functor. This file instantiates it at
`Hⁿ(U, -)`, the `ℕ`-indexed right derived functors of `Γ(U, -)` on `Mod(𝒪_X)` of Tag 01E3
(`Hfunctor`), which is the form the cohomological arguments of Chapter 30
need:

> Let `P` be a class of `𝒪_X`-modules. If `Hᵖ(U, F) = 0` for every `F` in `P` and every `p > e`,
> and every `F` in `P` is the quotient term of a short exact sequence `0 → F' → G → F → 0` with
> `F'` again in `P` and `G` acyclic over `U` in positive degrees, then `Hᵖ(U, F) = 0` for every
> `F` in `P` and every `p > 0`.

The bound `e` is in practice read off a finite affine cover ([Stacks, Tag 01XI]); the short exact
sequence is produced by an ample twist ([Stacks, Tag 0EBD], [Stacks, Tag 01Q3]) or by a surjection
from a finite direct sum of twists ([Stacks, Tag 01YS] part (1), [Stacks, Tag 0B5Q] part (1)).

## Main results

* `DCAG.HighTwistDevissage.isZero_hgroup_iff_isZero_functor_obj`: in positive degrees, the
  positive-degree part of a cohomology δ-functor vanishes on a module exactly when the cohomology
  group does.
* `DCAG.HighTwistDevissage.exists_isZero_hgroup_twist_of_descending_devissage`: the twisted
  form, concluding vanishing on all sufficiently large twists. This is the shape of
  [Stacks, Tag 01YS] part (4) and [Stacks, Tag 0B5Q] part (3).

## Implementation notes

**Why the δ-functor is a parameter in the first version.** Discharging it costs the two
`HasDerivedCategory` instances that
`DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives` needs — the long exact
sequence for the `ℕ`-indexed `CategoryTheory.Functor.rightDerived` is built through `D⁺`. A
consumer that has a δ-functor from elsewhere, or that is working over a site where the derived
category has been constructed by hand, should use the parametrised version and pay nothing.

**The degree bookkeeping.** `DCAG.CohomologyVanishing.IsCohomologyDeltaFunctor` identifies
`D.functor (m + 1)` with `Hfunctor R U (m + 1)` and `D.functor 0` with `Γ(U, -)`, not with
`H⁰(U, -)`; the two differ by `CategoryTheory.Functor.rightDerivedZeroIsoSelf`. So every
translation below is guarded by `0 < p` and goes through `p = m + 1`. The vanishing bound needs
no guard of its own: `e < p` already forces `p ≥ 1`.

No tag attribute is attached: this is an engine for several tags of Chapter 30 and the statement
of none of them.

## References

* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
* [Stacks Project, Tag 0EBD](https://stacks.math.columbia.edu/tag/0EBD)
* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
* [Stacks Project, Tag 0B5Q](https://stacks.math.columbia.edu/tag/0B5Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u w

namespace DCAG.HighTwistDevissage

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EnoughInjectives (SheafOfModules.{w} R)]

/-- In a positive degree, the degree-`p` part of a cohomology δ-functor over `U` vanishes on `F`
exactly when `Hᵖ(U, F)` does. -/
theorem isZero_hgroup_iff_isZero_functor_obj {U : Opens X}
    {D : DeltaFunctor (SheafOfModules.{w} R) AddCommGrpCat}
    (hD : DCAG.CohomologyVanishing.IsCohomologyDeltaFunctor R U D) {p : ℕ} (hp : 0 < p)
    (F : SheafOfModules.{w} R) : IsZero ((D.functor p).obj F) ↔ IsZero (Hgroup R U p F) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = m + 1 := ⟨p - 1, by omega⟩
  exact ((hD.isoSucc m).app F).isZero_iff

variable [HasDerivedCategory (SheafOfModules.{w} R)] [HasDerivedCategory AddCommGrpCat.{w}]

/-- **Twisted descending dévissage for the cohomology of `𝒪_X`-modules.** The conclusion is
vanishing of `Hᵖ(U, T d F)` for all sufficiently large `d`, from a vanishing bound on all twists
and a dévissage sequence whose twists are all short exact and whose middle term is eventually
acyclic.

This is the form [Stacks, Tag 01YS] part (4) and [Stacks, Tag 0B5Q] part (3) are stated in: there
`T d` is the twist by the `d`-th power of the twisting sheaf on `Proj`, `P` is coherence, and the
dévissage sequence is the kernel sequence of a surjection from a finite direct sum of twists.
Instantiating it needs the twist to be available as a *functor* `T d : Mod(𝒪_X) ⥤ Mod(𝒪_X)`
preserving zero morphisms; at this pin the twist of a module sheaf on `Proj`
(`AlgebraicGeometry.ProjectiveSpectrum.Proj.twistSheafOfModules`) is a function of the module and
not a functor, so that functor is the missing input, not this lemma. -/
theorem exists_isZero_hgroup_twist_of_descending_devissage (U : Opens X)
    (T : ℤ → SheafOfModules.{w} R ⥤ SheafOfModules.{w} R)
    [∀ d : ℤ, (T d).PreservesZeroMorphisms] (P : SheafOfModules.{w} R → Prop) (e : ℕ)
    (hbound : ∀ p : ℕ, e < p → ∀ F : SheafOfModules.{w} R, P F → ∀ d : ℤ,
      IsZero (Hgroup R U p ((T d).obj F)))
    (step : ∀ F : SheafOfModules.{w} R, P F →
      ∃ S : ShortComplex (SheafOfModules.{w} R), S.X₃ = F ∧ P S.X₁ ∧
        (∀ d : ℤ, (S.map (T d)).ShortExact) ∧
        ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d → ∀ m : ℕ, 0 < m →
          IsZero (Hgroup R U m ((T d).obj S.X₂)))
    (p : ℕ) (hp : 0 < p) (F : SheafOfModules.{w} R) (hF : P F) :
    ∃ d₀ : ℤ, ∀ d : ℤ, d₀ ≤ d → IsZero (Hgroup R U p ((T d).obj F)) := by
  have hD := DCAG.CohomologyVanishing.isCohomologyDeltaFunctor_rightDerived R U
  obtain ⟨d₀, hd₀⟩ := exists_isZero_obj_twist_of_descending_devissage
    (DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (secF R U)) T P e
    (fun q hq G hG d =>
      (isZero_hgroup_iff_isZero_functor_obj R hD (by omega) _).2 (hbound q hq G hG d))
    (fun G hG => by
      obtain ⟨S, hX₃, hP₁, hSE, d₂, hd₂⟩ := step G hG
      exact ⟨S, hX₃, hP₁, hSE, d₂, fun d hd m hm =>
        (isZero_hgroup_iff_isZero_functor_obj R hD hm _).2 (hd₂ d hd m hm)⟩)
    p hp F hF
  exact ⟨d₀, fun d hd => (isZero_hgroup_iff_isZero_functor_obj R hD hp _).1 (hd₀ d hd)⟩

end DCAG.HighTwistDevissage

end
