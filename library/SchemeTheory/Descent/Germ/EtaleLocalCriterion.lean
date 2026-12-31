/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germ/EtaleLocalCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.Germ.InducedProperty
public import SchemeTheory.Descent.Germ.OfSchemeHom

/-!
# Étale local properties of morphisms of schemes and of germs

## Main results

* `AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget.iff_forall_hasRepresentativeWithProperty`: if `P`
  is étale local on the source and the target, then a morphism of schemes has `P` if and only if its
  morphism of germs at every point has a representative with `P`.

## References

* [Stacks Project, Tag 04R7](https://stacks.math.columbia.edu/tag/04R7)
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory

universe u

/-- If `P` is étale local on the source and the target, then `f` has `P` if and only if the morphism
of germs of `f` at every point of `X` has a representative with `P`. -/
@[stacks 04R7]
theorem IsEtaleLocalOnSourceAndTarget.iff_forall_hasRepresentativeWithProperty
    (P : MorphismProperty Scheme.{u}) (hP : IsEtaleLocalOnSourceAndTarget P)
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    P f ↔ ∀ x : X, MorphismOfGerms.HasRepresentativeWithProperty P
      (MorphismOfGerms.ofSchemeHom f x) := by
  refine ⟨fun hf x ↦ ⟨⟨⊤, (by simp), X.topIso.hom ≫ f, (by change f x = f x; rfl)⟩,
    rfl, hP.precomp.precomp X.topIso.hom inferInstance f hf⟩, fun hq ↦ ?_⟩
  refine (hP.iff_forall_exists_etale_neighborhood f).mpr fun x ↦ ?_
  obtain ⟨g, hg, hPg⟩ := hq x
  obtain ⟨W, hxW, hWg, hW₀, hAgree⟩ := MorphismOfGerms.mk_eq_mk_iff.mp hg
  exact ⟨W.toScheme, Y, W.ι, 𝟙 Y, X.homOfLE hWg ≫ g.hom, ⟨x, hxW⟩, inferInstance, inferInstance,
    (by simp), (by simpa [Category.assoc] using hAgree),
    hP.precomp.precomp (X.homOfLE hWg) inferInstance g.hom hPg⟩

end AlgebraicGeometry
