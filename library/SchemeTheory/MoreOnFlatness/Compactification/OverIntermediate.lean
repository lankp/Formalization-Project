/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/OverIntermediate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MoreOnFlatness.Compactification.QuasiAffineSource

/-!
# Compactifications over an intermediate scheme

## Main results

* `AlgebraicGeometry.exists_quasiCompact_compactification_over`: if `X ⟶ Y ⟶ S` has a
  compactification and `Y` is separated and of finite type over `S`, then `X ⟶ Y` has a
  compactification.

## References

* [Stacks Project, Tag 0A9Z](https://stacks.math.columbia.edu/tag/0A9Z)
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `Y` be separated and of finite type over a quasi-compact and quasi-separated scheme `S`.  If
a scheme `X` over `Y` has a compactification over `S`, then it has one over `Y`. -/
@[stacks 0A9Z, sga "4 XVII 3.2.2" "(v)"]
theorem exists_quasiCompact_compactification_over
    {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [CompactSpace S] [QuasiSeparatedSpace S]
    [IsSeparated g] [LocallyOfFiniteType g] [QuasiCompact g]
    (hX : ∃ j : CompactificationOf (Over.mk (f ≫ g)),
      QuasiCompact j.immersion) :
    ∃ j : CompactificationOf (Over.mk f),
      QuasiCompact j.immersion := by
  obtain ⟨j, _⟩ := hX
  let s : X ⟶ pullback j.toBase g := pullback.lift j.immersion f
    (by simp [CompactificationOf.immersion, CompactificationOf.toBase])
  have hs : s ≫ pullback.fst j.toBase g = j.immersion := pullback.lift_fst _ _ _
  have hs' : s ≫ pullback.snd j.toBase g = f := pullback.lift_snd _ _ _
  have : IsImmersion (s ≫ pullback.fst j.toBase g) := hs ▸ inferInstance
  have : IsImmersion s := IsImmersion.of_comp s (pullback.fst j.toBase g)
  have : QuasiCompact (s ≫ pullback.fst j.toBase g) := hs.symm ▸ inferInstance
  have : QuasiCompact s := QuasiCompact.of_comp s (pullback.fst j.toBase g)
  rw [← hs']
  exact exists_quasiCompact_compactificationOf_of_isImmersion_isProper s (pullback.snd j.toBase g)

end AlgebraicGeometry
