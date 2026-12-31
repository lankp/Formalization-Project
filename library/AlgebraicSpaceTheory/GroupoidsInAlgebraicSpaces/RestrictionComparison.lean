/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/Quotient/RestrictionComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# The fibre product of the restriction of a groupoid

For a groupoid `(U, R, s, t, c)` and `g : U' ⟶ U`, the arrows of the restriction are
`U' ×_{g, U, t} R ×_{s, U, g} U'`.  This iterated fibre product is the base change of `(t, s)` along
`g × g`, which is how the restriction of a groupoid compares with that of its pre-relation
([Stacks, Tag 044D]).

## Main results

* `CategoryTheory.Limits.isPullback_prodLift_of_isPullback`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 044D
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Limits

/-- If `A` is the fibre product of `g : U' ⟶ U` and `t : R ⟶ U`, `D` that of `s : R ⟶ U` and `g`,
and `P` that of `A` and `D` over `R`, then `P` is the fibre product of
`prod.map g g : U' ⨯ U' ⟶ U ⨯ U` and `prod.lift t s : R ⟶ U ⨯ U`.  See also [EGA, I 5.3.5]. -/
theorem isPullback_prodLift_of_isPullback {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    {R U U' A D P : C} {t s : R ⟶ U} {g : U' ⟶ U}
    {a₁ : A ⟶ U'} {a₂ : A ⟶ R} (ha : IsPullback a₁ a₂ g t)
    {d₁ : D ⟶ R} {d₂ : D ⟶ U'} (hd : IsPullback d₁ d₂ s g)
    {p₁ : P ⟶ A} {p₂ : P ⟶ D} (hp : IsPullback p₁ p₂ a₂ d₁) :
    IsPullback (prod.lift (p₁ ≫ a₁) (p₂ ≫ d₂)) (p₁ ≫ a₂) (prod.map g g) (prod.lift t s) := by
  have hw : prod.lift (p₁ ≫ a₁) (p₂ ≫ d₂) ≫ prod.map g g = (p₁ ≫ a₂) ≫ prod.lift t s :=
    prod.hom_ext (by simp [ha.w]) (by simp [← hd.w, hp.w_assoc])
  refine ⟨⟨hw⟩, ⟨PullbackCone.isLimitAux' _ fun c ↦ ?_⟩⟩
  have h₁ : (c.fst ≫ prod.fst) ≫ g = c.snd ≫ t := by
    simpa using congrArg (· ≫ prod.fst) c.condition
  have h₂ : c.snd ≫ s = (c.fst ≫ prod.snd) ≫ g := by
    simpa using (congrArg (· ≫ prod.snd) c.condition).symm
  have h : ha.lift _ _ h₁ ≫ a₂ = hd.lift _ _ h₂ ≫ d₁ :=
    (ha.lift_snd _ _ h₁).trans (hd.lift_fst _ _ h₂).symm
  refine ⟨hp.lift _ _ h, prod.hom_ext (by simp) (by simp), by simp, fun {m} hm hm' ↦ ?_⟩
  rw [PullbackCone.mk_fst] at hm
  rw [PullbackCone.mk_snd] at hm'
  refine hp.hom_ext (ha.hom_ext ?_ ?_) (hd.hom_ext ?_ ?_)
  · simp [← hm]
  · simp [hm']
  · simp [← hp.w, hm']
  · simp [← hm]

end CategoryTheory.Limits

end
