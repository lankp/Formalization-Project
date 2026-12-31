/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/Product.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.ClassifyingMorphism
public import SchemeTheory.Divisors.EffectiveCartier.SumPullback
public import SchemeTheory.Divisors.EffectiveCartier.Summands
public import SchemeTheory.Divisors.Transform.RegularPullback

/-!
# Blowing up a product of ideals

Let `I` and `J` be quasi-coherent ideals on a scheme `X`. Blowing up `X` in `I` and the result in
the inverse image of `J` gives the blowup of `X` in `I * J`, canonically over `X`.

## Main definitions

* `AlgebraicGeometry.sequentialBlowUpOver`: the two-step blowup over `X`.
* `AlgebraicGeometry.blowUpMulIso`: its isomorphism over `X` with the blowup in `I * J`.

## Main results

* `AlgebraicGeometry.isCartierOver_sequentialBlowUpOver`
* `AlgebraicGeometry.isTerminal_sequentialBlowUpOver`

## References

* [Stacks Project, Tag 080A](https://stacks.math.columbia.edu/tag/080A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (I J : X.IdealSheafData)

/-- The blowup of `X` in `I`, blown up in the inverse image of `J`, over `X`. -/
abbrev sequentialBlowUpOver : Over X :=
  Over.mk (blowUpToBase (J.comap (blowUpToBase I)) ≫ blowUpToBase I)

/-- The inverse image of `I * J` on the two-step blowup is an effective Cartier divisor. -/
theorem isCartierOver_sequentialBlowUpOver :
    DCAG.Blowup.IsCartierOver (I * J) (sequentialBlowUpOver I J) := by
  change DCAG.Divisors.IsEffectiveCartierDivisor
    ((I * J).comap (blowUpToBase (J.comap (blowUpToBase I)) ≫ blowUpToBase I))
  rw [comap_mul, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
  refine isEffectiveCartierDivisor_mul _ _ ?_ ?_
  · exact isPullbackDefined_blowUpToBase (J.comap (blowUpToBase I)) (I.comap (blowUpToBase I))
      (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I)
  · exact DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal (J.comap (blowUpToBase I))

/-- The two-step blowup of `X` is terminal among the `X`-schemes on which the inverse image of `I *
J` is an effective Cartier divisor. -/
theorem isTerminal_sequentialBlowUpOver :
    Nonempty (IsTerminal (⟨sequentialBlowUpOver I J, isCartierOver_sequentialBlowUpOver I J⟩ :
      DCAG.Blowup.CartierOver (I * J))) := by
  have hmul (Z : DCAG.Blowup.CartierOver (I * J)) : DCAG.Divisors.IsEffectiveCartierDivisor
      (I.comap Z.obj.hom * J.comap Z.obj.hom) := by
    have h : DCAG.Divisors.IsEffectiveCartierDivisor ((I * J).comap Z.obj.hom) := Z.2
    rwa [comap_mul] at h
  have hI (Z : DCAG.Blowup.CartierOver (I * J)) :
      DCAG.Divisors.IsEffectiveCartierDivisor (I.comap Z.obj.hom) :=
    isEffectiveCartierDivisor_left_of_mul _ _ (hmul Z)
  have hJ (Z : DCAG.Blowup.CartierOver (I * J)) {k : Z.obj.left ⟶ blowUp I}
      (hk : k ≫ blowUpToBase I = Z.obj.hom) :
      DCAG.Divisors.IsEffectiveCartierDivisor ((J.comap (blowUpToBase I)).comap k) := by
    rw [← Scheme.IdealSheafData.comap_comp, hk]
    exact isEffectiveCartierDivisor_right_of_mul _ _ (hmul Z)
  refine ⟨IsTerminal.ofUniqueHom (fun Z ↦ ObjectProperty.homMk (Over.homMk
    (blowUpLift _ _ (hJ Z (blowUpLift_comp I Z.obj.hom (hI Z))))
    ((blowUpLift_comp_assoc _ _ _ _).trans (blowUpLift_comp I Z.obj.hom (hI Z))))) fun Z m ↦ ?_⟩
  have hm : (m.hom.left ≫ blowUpToBase (J.comap (blowUpToBase I))) ≫ blowUpToBase I =
      Z.obj.hom := (Category.assoc _ _ _).trans (Over.w m.hom)
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (blowUpLift_unique _ _ _ _
    (blowUp_hom_ext (hI Z) hm (blowUpLift_comp I Z.obj.hom (hI Z)))))

/-- The blowup of `X` in `I`, blown up in the inverse image of `J`, is canonically isomorphic over
`X` to the blowup of `X` in `I * J`. -/
@[stacks 080A "canonical isomorphism"]
def blowUpMulIso :
    Over.mk (blowUpToBase (J.comap (blowUpToBase I)) ≫ blowUpToBase I) ≅
      Over.mk (blowUpToBase (I * J)) :=
  (ObjectProperty.ι (DCAG.Blowup.IsCartierOver (I * J))).mapIso
    ((Classical.choice (isTerminal_sequentialBlowUpOver I J)).uniqueUpToIso
      (Classical.choice (Classical.choose_spec (DCAG.Blowup.isTerminal_blowUp (I * J)))))

end AlgebraicGeometry

end
