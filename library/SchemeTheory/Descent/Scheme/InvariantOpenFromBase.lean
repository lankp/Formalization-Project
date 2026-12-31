/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/InvariantOpenFromBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.DescentDatumSectionsPushout

/-!
# Restriction of a descent datum to open subsets of the base

## Main results

* `AlgebraicGeometry.DescentDatum.isTransitionInvariant_preimage_base`: the preimage of an open
  subset of the base is invariant.
* `AlgebraicGeometry.DescentDatum.etale_restrictOpen`: the restriction of an étale descent datum to
  an invariant open subset is étale.

## References

* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f)

/-- The preimage of an open subset of `S` in the scheme of a descent datum is invariant. -/
theorem isTransitionInvariant_preimage_base (T : S.Opens) :
    D.IsTransitionInvariant ((D.over.hom ≫ f) ⁻¹ᵁ T) := by
  have key : D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f ≫
      D.over.hom ≫ f = pullback.snd f (D.over.hom ≫ f) ≫ D.over.hom ≫ f := by
    rw [pullback.condition, ← Category.assoc,
      D.transitionPullbackIso_inv_comp_pullbackSnd, Category.assoc]
  have h := congrArg (fun k : pullback f (D.over.hom ≫ f) ⟶ S ↦ k ⁻¹ᵁ T) key
  simp only [Scheme.Hom.comp_preimage, Scheme.Hom.inv_preimage] at h
  change D.transitionPullbackIso.hom ''ᵁ
      (pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ ((D.over.hom ≫ f) ⁻¹ᵁ T)) =
    pullback.snd f (D.over.hom ≫ f) ⁻¹ᵁ ((D.over.hom ≫ f) ⁻¹ᵁ T)
  simpa only [Scheme.Hom.comp_preimage] using h

/-- If the scheme of a descent datum is étale over `X`, then so is that of its restriction to an
invariant open subset. -/
instance etale_restrictOpen {W : D.over.left.Opens} (hW : D.IsTransitionInvariant W)
    [Etale D.over.hom] : Etale (D.restrictOpen W hW).over.hom :=
  inferInstanceAs (Etale (W.ι ≫ D.over.hom))

end DescentDatum

end AlgebraicGeometry
