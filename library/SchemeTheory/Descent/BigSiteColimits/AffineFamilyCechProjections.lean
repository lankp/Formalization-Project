/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/
AffineFamilyCechProjections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# The projections of the triple fibre products of a family

## Main results

* `CategoryTheory.IsPullback.exists_familyCechProjections`: the projections of a triple fibre
  product to the double ones.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
-/

@[expose] public section

universe v u

namespace CategoryTheory.IsPullback

/-- For a family `{Y i ⟶ T}`, let `Pb i j` be the fibre product of `Y i` and `Y j`, and `Pb₃ i j k`
that of `Y i` and `Pb j k`. Then there are projections of `Pb₃ i j k` to `Pb i j` and `Pb i k` that
are compatible with the projections to the `Y i`. -/
theorem exists_familyCechProjections {C : Type u} [Category.{v} C] {T : C} {ι : Type*}
    {Y : ι → C} {g : ∀ i, Y i ⟶ T} {Pb : ι → ι → C}
    {pr₁ : ∀ i j, Pb i j ⟶ Y i} {pr₂ : ∀ i j, Pb i j ⟶ Y j}
    (hpb : ∀ i j, IsPullback (pr₁ i j) (pr₂ i j) (g i) (g j))
    {Pb₃ : ι → ι → ι → C} {q : ∀ i j k, Pb₃ i j k ⟶ Y i}
    {t₂₃ : ∀ i j k, Pb₃ i j k ⟶ Pb j k}
    (hpb₃ : ∀ i j k, IsPullback (q i j k) (t₂₃ i j k) (g i) (pr₁ j k ≫ g j)) :
    ∃ (t₁₂ : ∀ i j k, Pb₃ i j k ⟶ Pb i j) (t₁₃ : ∀ i j k, Pb₃ i j k ⟶ Pb i k),
      (∀ i j k, t₁₂ i j k ≫ pr₁ i j = q i j k) ∧
      (∀ i j k, t₁₃ i j k ≫ pr₁ i k = q i j k) ∧
      (∀ i j k, t₁₂ i j k ≫ pr₂ i j = t₂₃ i j k ≫ pr₁ j k) ∧
      (∀ i j k, t₁₃ i j k ≫ pr₂ i k = t₂₃ i j k ≫ pr₂ j k) := by
  have key : ∀ i j k m (h : Pb j k ⟶ Y m), pr₁ j k ≫ g j = h ≫ g m →
      ∃ t : Pb₃ i j k ⟶ Pb i m, t ≫ pr₁ i m = q i j k ∧ t ≫ pr₂ i m = t₂₃ i j k ≫ h :=
    fun i j k m h hw ↦
      ⟨(hpb i m).lift (q i j k) (t₂₃ i j k ≫ h)
          (by rw [Category.assoc, ← hw]; exact (hpb₃ i j k).w),
        (hpb i m).lift_fst .., (hpb i m).lift_snd ..⟩
  choose t₁₂ h₁ h₃ using fun i j k ↦ key i j k j (pr₁ j k) rfl
  choose t₁₃ h₂ h₄ using fun i j k ↦ key i j k k (pr₂ j k) (hpb j k).w
  exact ⟨t₁₂, t₁₃, h₁, h₂, h₃, h₄⟩

end CategoryTheory.IsPullback
