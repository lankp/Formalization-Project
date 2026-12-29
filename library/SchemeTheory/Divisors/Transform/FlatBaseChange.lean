/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.ClassifyingMorphism
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic

/-!
# Blowing up commutes with flat base change

Let `g : X₁ ⟶ X₂` be a flat morphism of schemes and let `Z₂ ⊆ X₂` be the closed subscheme cut
out by a quasi-coherent ideal `I`. The inverse image of `Z₂` in `X₁` is cut out by `I.comap g`,
and the blowup of `X₁` in it is the base change along `g` of the blowup of `X₂` in `I`.

## Main results

* `AlgebraicGeometry.exists_isPullback_blowUpToBase_comap`: the square formed by the two blowup
  morphisms and `g` is cartesian.

## Implementation notes

The comparison morphism between the two blowups comes from the universal property of the
blowup (`DCAG.Blowup.isTerminal_blowUp`): the composite `X₁' ⟶ X₁ ⟶ X₂` makes `I` an
effective Cartier divisor, so it factors through `X₂'`. Flatness is used exactly once, to see
that `I` stays an effective Cartier divisor after pulling back along the second projection of
`X₁ ×_{X₂} X₂'`, which is a base change of the flat morphism `g`; that makes the pullback an
object of the same category, and terminality identifies it with `X₁'`.

## References

* [Stacks Project, Tag 0805](https://stacks.math.columbia.edu/tag/0805)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Two morphisms into a terminal object of `CartierOver I` over the same base agree. -/
private theorem left_ext_of_isTerminal {X : Scheme.{u}} {I : X.IdealSheafData}
    {T : DCAG.Blowup.CartierOver I} (t : IsTerminal T) {Y : DCAG.Blowup.CartierOver I}
    (u v : Y.obj.left ⟶ T.obj.left) (hu : u ≫ T.obj.hom = Y.obj.hom)
    (hv : v ≫ T.obj.hom = Y.obj.hom) : u = v :=
  congrArg (fun q : Y ⟶ T => q.hom.left)
    (t.hom_ext ⟨Over.homMk u hu⟩ ⟨Over.homMk v hv⟩)

/-- **Stacks Project, Tag 0805.** Blowing up commutes with flat base change: for a flat
`g : X₁ ⟶ X₂` and a quasi-coherent ideal `I` on `X₂`, the blowup of `X₁` in the inverse image
of `I` sits in a cartesian square over the blowup of `X₂` in `I`. -/
@[stacks 0805]
theorem exists_isPullback_blowUpToBase_comap {X₁ X₂ : Scheme.{u}} (g : X₁ ⟶ X₂) [Flat g]
    (I : X₂.IdealSheafData) :
    ∃ h : blowUp (I.comap g) ⟶ blowUp I,
      IsPullback (blowUpToBase (I.comap g)) h g (blowUpToBase I) := by
  obtain ⟨h₁, ⟨t₁⟩⟩ := DCAG.Blowup.isTerminal_blowUp (I.comap g)
  obtain ⟨h₂, ⟨t₂⟩⟩ := DCAG.Blowup.isTerminal_blowUp I
  set b₁ := blowUpToBase (I.comap g)
  set b₂ := blowUpToBase I
  let o₁ : DCAG.Blowup.CartierOver (I.comap g) := ⟨Over.mk b₁, h₁⟩
  have h₁₂ : DCAG.Blowup.IsCartierOver I (Over.mk (b₁ ≫ g)) := by
    change DCAG.Divisors.IsEffectiveCartierDivisor (I.comap (b₁ ≫ g))
    rwa [Scheme.IdealSheafData.comap_comp]
  let f : blowUp (I.comap g) ⟶ blowUp I := (t₂.from ⟨Over.mk (b₁ ≫ g), h₁₂⟩).hom.left
  have hf : f ≫ b₂ = b₁ ≫ g := Over.w (t₂.from ⟨Over.mk (b₁ ≫ g), h₁₂⟩).hom
  let p₁ := pullback.fst g b₂
  let p₂ := pullback.snd g b₂
  have hP2 : DCAG.Divisors.IsEffectiveCartierDivisor (I.comap (p₂ ≫ b₂)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact DCAG.Divisors.isPullbackDefined_of_flat p₂ (I.comap b₂) h₂
  have hP : DCAG.Divisors.IsEffectiveCartierDivisor ((I.comap g).comap p₁) := by
    rwa [← Scheme.IdealSheafData.comap_comp, pullback.condition]
  let k : pullback g b₂ ⟶ blowUp (I.comap g) := (t₁.from ⟨Over.mk p₁, hP⟩).hom.left
  have hk : k ≫ b₁ = p₁ := Over.w (t₁.from ⟨Over.mk p₁, hP⟩).hom
  let h : blowUp (I.comap g) ⟶ pullback g b₂ := pullback.lift b₁ f hf.symm
  have hfst : h ≫ p₁ = b₁ := pullback.lift_fst b₁ f hf.symm
  have hsnd : h ≫ p₂ = f := pullback.lift_snd b₁ f hf.symm
  let oP₂ : DCAG.Blowup.CartierOver I := ⟨Over.mk (p₂ ≫ b₂), hP2⟩
  have hkf : k ≫ f = p₂ :=
    left_ext_of_isTerminal t₂ (Y := oP₂) _ _
      (by
        change (k ≫ f) ≫ b₂ = p₂ ≫ b₂
        rw [Category.assoc, hf, ← Category.assoc, hk, pullback.condition]) rfl
  have hcompP : k ≫ h = 𝟙 _ :=
    pullback.hom_ext (by rw [Category.assoc, hfst, hk, Category.id_comp])
      (by rw [Category.assoc, hsnd, hkf, Category.id_comp])
  have hcompB₁ : h ≫ k = 𝟙 _ :=
    left_ext_of_isTerminal t₁ (Y := o₁) _ _
      (by change (h ≫ k) ≫ b₁ = b₁; rw [Category.assoc, hk, hfst]) (Category.id_comp _)
  exact ⟨f, IsPullback.iff_exists_over_iso.2
    ⟨Over.isoMk ⟨h, k, hcompB₁, hcompP⟩ hfst, hsnd.symm⟩⟩

end AlgebraicGeometry

end
