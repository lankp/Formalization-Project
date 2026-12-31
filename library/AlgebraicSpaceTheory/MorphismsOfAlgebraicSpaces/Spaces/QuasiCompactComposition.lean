/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae

/-!
# Composition of quasi-compact morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isQuasiCompact_of_presheaf_quasiCompact`: **Stacks 03HD, (1) ⟹ (2)**, a
  representable morphism with quasi-compact represented base changes is quasi-compact.
* `AlgebraicGeometry.Space.isQuasiCompact_comp`: **Stacks 03HG**, a composite of quasi-compact
  morphisms is quasi-compact.

## References

* [Stacks Project, Tag 03HD](https://stacks.math.columbia.edu/tag/03HD)
* [Stacks Project, Tag 03HG](https://stacks.math.columbia.edu/tag/03HG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03HD, (1) ⟹ (2).** A representable morphism with quasi-compact represented base changes
is quasi-compact. -/
@[stacks 03HD "part (1) implies part (2)"]
theorem isQuasiCompact_of_presheaf_quasiCompact
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hf : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    IsQuasiCompact B S hS f := by
  refine isQuasiCompact_of_forall_yoneda B S hS fun U g hU ↦ ?_
  exact (isQuasiCompactSpace_yoneda_obj B S hS
    (@QuasiCompact.compactSpace_of_compactSpace _ _ _ (hf.property_snd g) hU)).of_iso B S hS
      (hf.rep.isPullback g).flip.isoPullback

/-- **Stacks 03HG.** A composite of quasi-compact morphisms of algebraic spaces is quasi-compact. -/
@[stacks 03HG]
theorem isQuasiCompact_comp {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsQuasiCompact B S hS f) (hg : IsQuasiCompact B S hS g) :
    IsQuasiCompact B S hS (f ≫ g) := by
  intro W hW hWqc h
  exact isQuasiCompactSpace_of_iso B S hS (pullbackLeftPullbackSndIso h g f)
    (hf (pullback h g) (isAlgebraicSpace_pullback B S hS h g hW hY hZ)
      (hg W hW hWqc h) (pullback.snd h g))

end AlgebraicGeometry.Space

end
