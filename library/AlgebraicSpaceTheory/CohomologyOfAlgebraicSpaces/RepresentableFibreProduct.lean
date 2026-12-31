/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/RepresentableFibreProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.SelfProdUnderlying

/-!
# Fibre products of schemes over an algebraic space

## Main results

* `AlgebraicGeometry.Space.isRepresentable_pullback`: the fibre product of two schemes over an
  algebraic space is a scheme.

## References

* [Stacks Project, Tag 02X2](https://stacks.math.columbia.edu/tag/02X2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Presheaf

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A fibre product is representable if a representable presheaf is a fibre product of the same
morphisms. -/
private theorem isRepresentable_pullback_of_isPullback {W : BigFppfOver B S hS}
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ X} {g : G ⟶ X}
    {fst : yoneda.obj W ⟶ F} {snd : yoneda.obj W ⟶ G} (h : IsPullback fst snd f g) :
    (pullback f g).IsRepresentable :=
  Functor.IsRepresentable.mk' ((IsPullback.of_hasPullback f g).isoIsPullback _ _ h).symm

/-- The fibre product of two representable presheaves over an algebraic space is representable. -/
theorem isRepresentable_pullback (hX : IsAlgebraicSpace B S hS X)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : F.IsRepresentable) (hG : G.IsRepresentable)
    (f : F ⟶ X) (g : G ⟶ X) : (pullback f g).IsRepresentable := by
  obtain ⟨U, ⟨rU⟩⟩ := hF.has_representation
  obtain ⟨V, ⟨rV⟩⟩ := hG.has_representation
  have ha : yoneda.relativelyRepresentable (rU.toIso.hom ≫ f) :=
    hX.diagonal_representable.of_diag _
  have hsq : IsPullback (ha.fst (rV.toIso.hom ≫ g) ≫ rU.toIso.hom)
      (yoneda.map (ha.snd (rV.toIso.hom ≫ g)) ≫ rV.toIso.hom) f g :=
    (ha.isPullback (rV.toIso.hom ≫ g)).of_iso (Iso.refl _) rU.toIso rV.toIso
      (Iso.refl X) (by simp) (by simp) (by simp) (by simp)
  exact isRepresentable_pullback_of_isPullback B S hS hsq

end Presheaf

/-- The fibre product of algebraic spaces with representable factors is representable. -/
theorem isRepresentable_pullback_algebraicSpaces {F G H : AlgebraicSpaces B S hS}
    (hF : F.1.IsRepresentable) (hG : G.1.IsRepresentable) (f : F ⟶ H) (g : G ⟶ H) :
    (pullback f g).1.IsRepresentable :=
  have := isRepresentable_pullback B S hS H.2 hF hG f.hom g.hom
  isRepresentable_of_natIso _ (pullbackFiberProductIso B S hS f g).symm

end AlgebraicGeometry.Space

end
