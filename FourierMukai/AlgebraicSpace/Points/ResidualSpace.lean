/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Regular
public import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceClosedPoint
public import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceExistence
public import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceFieldSpectrum

/-!
# The residual space at a closed point

Let `X` be a Noetherian algebraic space and `p` a closed point of `|X|`.  The residual space of `X`
at `p` is the spectrum of a field `κ(p)`, and `Spec κ(p) ⟶ X` is a closed immersion.

## Main results

* `FourierMukai.AlgebraicSpace.exists_representative_isClosedImmersion`: the statement above.

## References

* [GL26b], proof of Lemma 5.6
* [Stacks Project, Tag 06QZ](https://stacks.math.columbia.edu/tag/06QZ)
* [Stacks Project, Tag 0H1R](https://stacks.math.columbia.edu/tag/0H1R)
* [Stacks Project, Tag 0H1U](https://stacks.math.columbia.edu/tag/0H1U)
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A closed point `p` of a Noetherian algebraic space `X` has a representative `Spec κ(p) ⟶ X`
which is a closed immersion.  It is the residual space of `X` at `p` ([Stacks, Tag 06QZ]), which is
the spectrum of a field since `X` is decent ([Stacks, Tag 0H1R]), and which is a closed subspace
since `p` is closed ([Stacks, Tag 0H1U]). -/
theorem exists_representative_isClosedImmersion
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) {p : Pts X} (hp : IsClosedPt p) :
    ∃ x : Representative X, x.Represents p ∧ IsClosedImmersion B S hS x.hom.hom := by
  obtain ⟨Z, f, hf⟩ := exists_isResidualSpaceAt B S hS X.2 p
  have hcl := (hf.isClosed_singleton_iff_isClosedImmersion B S hS X.2 hX.2.2).1 hp
  obtain ⟨q, hq⟩ := exists_isIso_fieldMorphism_of_isDecentSpace B S hS X.2
    (isDecentSpace_of_isNoetherianSpace hX) p f hf
  have hx : (Representative.hom (q.map B S hS Z f)).hom = fieldMorphism B S hS Z q ≫ f :=
    (yonedaEquiv_symm_naturality_right _ f q.value).symm
  refine ⟨q.map B S hS Z f, hf.2.2.2.2.2.2 (q.class B S hS Z), ?_⟩
  rw [hx]
  have : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).RespectsIso := MorphismProperty.RespectsIso.inverseImage _ _
  exact MorphismProperty.RespectsIso.precomp
    (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@_root_.AlgebraicGeometry.IsClosedImmersion.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS))) (fieldMorphism B S hS Z q) f hcl

end FourierMukai.AlgebraicSpace
