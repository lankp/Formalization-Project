/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/InvariantOpenFromBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import SchemeTheory.Descent.DescentDatumSectionsPushout
public import SchemeTheory.Descent.Scheme.EffectiveCriterion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import SchemeTheory.Descent.Scheme.DescentData
public import SchemeTheory.Descent.Scheme.OpenSubDatum

/-!
# Invariant opens of a descent datum coming from the base

Let `f : X ⟶ S` be a morphism of schemes and let `(V, φ)` be a descent datum relative to
`X/S`. The preimage in `V` of an open `T ⊆ S` is an invariant open, and an open covering of `S`
pulls back to a covering of `V` by invariant opens. Restricting the datum to such an open preserves
étaleness of the scheme it carries.

## Main results

* `AlgebraicGeometry.DescentDatum.isTransitionInvariant_preimage_base`: the same statement for a
  descent datum relative to a single morphism.
* `AlgebraicGeometry.DescentDatum.etale_restrictOpen`: the restriction of a descent datum with
  étale underlying scheme to an invariant open again has étale underlying scheme.

## References

* [Stacks Project, Tag 023V](https://stacks.math.columbia.edu/tag/023V)
* [Stacks Project, Tag 023W](https://stacks.math.columbia.edu/tag/023W)
* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
* [Stacks Project, Tag 0BTM](https://stacks.math.columbia.edu/tag/0BTM)
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f)

/-- The preimage in `V` of an open of `S` is an invariant open. -/
theorem isTransitionInvariant_preimage_base (T : S.Opens) :
    D.IsTransitionInvariant ((D.over.hom ≫ f) ⁻¹ᵁ T) := by
  have key : D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f ≫
      D.over.hom ≫ f = pullback.snd f (D.over.hom ≫ f) ≫ D.over.hom ≫ f := by
    rw [pullback.condition, ← Category.assoc,
      D.transitionPullbackIso_inv_comp_pullbackSnd, Category.assoc]
  have h := congrArg (fun k : pullback f (D.over.hom ≫ f) ⟶ S => k ⁻¹ᵁ T) key
  simp only [Scheme.Hom.comp_preimage, Scheme.Hom.inv_preimage] at h
  change D.transitionPullbackIso.hom ''ᵁ
      (pullback.fst (D.over.hom ≫ f) f ⁻¹ᵁ ((D.over.hom ≫ f) ⁻¹ᵁ T)) =
    pullback.snd f (D.over.hom ≫ f) ⁻¹ᵁ ((D.over.hom ≫ f) ⁻¹ᵁ T)
  simpa only [Scheme.Hom.comp_preimage] using h

/-- The restriction of a descent datum whose scheme is étale over `X` to an invariant open
again has a scheme étale over `X`. -/
instance etale_restrictOpen {W : D.over.left.Opens} (hW : D.IsTransitionInvariant W)
    [Etale D.over.hom] : Etale (D.restrictOpen W hW).over.hom :=
  inferInstanceAs (Etale (W.ι ≫ D.over.hom))

end DescentDatum

end AlgebraicGeometry

end

end
