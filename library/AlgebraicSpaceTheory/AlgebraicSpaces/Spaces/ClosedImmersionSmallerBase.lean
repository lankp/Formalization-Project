/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionSmallerBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase

/-!
# Closed immersions and a change of base scheme

Let `h : W ⟶ S` be a morphism of a big fppf site and let `Λ_h` be the lower-shriek extension
`CategoryTheory.OverShriek.relocalizePresheafFunctor h` of Stacks 03I5 part (2).

`AlgebraicGeometry.presheaf_relocalizeMap_of` of
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/ProperSmallerBase.lean` shows that a
property of a morphism
of presheaves tested on its representable base changes is *inherited from* its extension. This
file proves the converse implication, so that such a property is *unchanged* by the extension,
and reads it at closed immersions: being a closed immersion of algebraic spaces does not depend
on the base scheme it is read over.

## Main results

* `AlgebraicGeometry.presheaf_relocalizeMap`: a property of a morphism of presheaves tested on
  representable base changes is carried to its lower-shriek extension.

## Implementation notes

The argument is the one of the converse direction of
`AlgebraicGeometry.presheaf_relocalizeChart_iff`, with the chart replaced by an arbitrary
morphism: every scheme-valued point of `Λ_h Y` is the extension of a point of `Y`
(`AlgebraicGeometry.exists_relocalizeChart`), the extension preserves fibre products
(`AlgebraicGeometry.relocalizePresheaf_preservesConnectedLimits`) and carries representable
presheaves to representable presheaves (Stacks 03I4 part (2)), and corresponding base changes
have the same underlying morphism of schemes.

## References

* [Stacks Project, Tag 03I4](https://stacks.math.columbia.edu/tag/03I4)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (W S : Scheme.{u}) (hW : B.Contains W) (hS : B.Contains S)
  (h : B.obj hW ⟶ B.obj hS)

/-- **A property of a morphism of presheaves, tested on representable base changes, is carried to
its lower-shriek extension.** The converse of `AlgebraicGeometry.presheaf_relocalizeMap_of`. -/
theorem presheaf_relocalizeMap (Q : MorphismProperty Scheme.{u})
    [MorphismProperty.RespectsIso Q]
    {X Y : (BigFppfOver B W hW)ᵒᵖ ⥤ Type u} (k : X ⟶ Y)
    (hk : (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B W hW)).presheaf k) :
    (MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)).presheaf
      ((OverShriek.relocalizePresheafFunctor h).map k) := by
  have _ : PreservesLimitsOfShape WalkingCospan (OverShriek.relocalizePresheafFunctor h) :=
    relocalizePresheaf_preservesConnectedLimits h
  refine MorphismProperty.relative.of_exists (F := yoneda) ?_
  intro V' e'
  obtain ⟨ψ, hψ, e₀, he⟩ := exists_relocalizeChart B W S hW hS h V' e'
  have hpull₀ := hk.1.isPullback e₀
  have hQr₀ := hk.2 e₀ (hk.1.fst e₀) (hk.1.snd e₀) hpull₀
  set T₀ := hk.1.pullback e₀
  set r₀ := hk.1.snd e₀
  set p₀ := hk.1.fst e₀
  have hpullS : IsPullback
      ((relocalizedYonedaIso B (B.obj hW) (B.obj hS) h T₀).inv ≫
        (OverShriek.relocalizePresheafFunctor h).map p₀)
      (yoneda.map ((Over.map h).map r₀))
      ((OverShriek.relocalizePresheafFunctor h).map k)
      (relocalizeChart B W S hW hS h e₀) := by
    refine (hpull₀.map (OverShriek.relocalizePresheafFunctor h)).of_iso
      (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h T₀) (Iso.refl _)
      (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · exact (relocalizedYonedaIso_naturality B (B.obj hW) (B.obj hS) h r₀).symm
    · simp
    · simp [relocalizeChart]
  set ι := relocalizeBaseHom B W S hW hS h hψ
  refine ⟨(Over.map h).obj T₀,
    (relocalizedYonedaIso B (B.obj hW) (B.obj hS) h T₀).inv ≫
      (OverShriek.relocalizePresheafFunctor h).map p₀,
    (Over.map h).map r₀ ≫ inv ι, ?_, ?_⟩
  · refine hpullS.of_iso (Iso.refl _) (Iso.refl _)
      (yoneda.mapIso (asIso ι)).symm (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp [he]
  · exact MorphismProperty.RespectsIso.postcomp Q
      ((BigFppfOver.toScheme B S hS).map (inv ι))
      ((BigFppfOver.toScheme B S hS).map ((Over.map h).map r₀)) hQr₀

end AlgebraicGeometry

end
