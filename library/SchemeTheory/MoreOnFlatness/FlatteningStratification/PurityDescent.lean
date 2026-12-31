/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningStratification/PurityDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MoreOnFlatness.RelativelyPure.ImpurityAscent
public import SchemeTheory.Schemes.ResidueFieldMapPullback

/-!
# Purity descends along flat base changes

## Main results

* `AlgebraicGeometry.isPureAlong_of_isPureAlong_baseChange`: let `g : S' ⟶ S` be flat at a point
  `s'` over `s`. If the base change of a module is pure along the fibre over `s'`, then the module
  is pure along the fibre over `s`.

## References

* [Stacks Project, Tag 05J9](https://stacks.math.columbia.edu/tag/05J9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `g : S' ⟶ S` be flat at a point `s'` over `s`.  If the base change of a module along `g` is
pure along the fibre over `s'`, then the module is pure along the fibre over `s`. -/
@[stacks 05J9 "the assertion on purity"]
theorem isPureAlong_of_isPureAlong_baseChange {P : PrePureSituation.{u}} {S' : Scheme.{u}}
    (g : S' ⟶ P.S) {s' : S'} (hs : g s' = P.s) (hflat : IsFlatAt g.toLRSHom.toShHom s')
    (h : IsPureAlong (P.baseChange g s')) : IsPureAlong P := by
  rw [isPureAlong_iff] at h ⊢
  intro D _ hD hImp
  obtain ⟨t₁', t₁, ht, hts, y, hy, ht₁, hE⟩ := exists_isImpurity_baseChange hImp g hs hflat
  have h₁ : Etale (pullback.snd D.g g) := inferInstance
  have h₂ : IsIso ((pullback.snd D.g g).residueFieldMap t₁) :=
    pullback_snd_residueFieldMap_isIso D.g g t₁ (by rwa [ht₁])
  exact h (D.baseChange g s' ht hts hy) h₁ h₂ hE

end AlgebraicGeometry
