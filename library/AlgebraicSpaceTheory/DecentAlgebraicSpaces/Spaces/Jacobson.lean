/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Jacobson.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import Mathlib.CategoryTheory.Sites.LocalSite

/-!
# Jacobson algebraic spaces

An algebraic space is Jacobson if it has a surjective étale morphism from a Jacobson scheme.

## Main results

* `AlgebraicGeometry.Space.exists_jacobson_atlas_of_isLocallyOfFiniteType`: an algebraic space
  locally of finite type over a Jacobson one is Jacobson (Stacks 0BA3).

## References

* [Stacks Project, Tag 0BA3](https://stacks.math.columbia.edu/tag/0BA3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- Let `P` be a property of morphisms of schemes that is stable under composition and base change,
and `W` the fiber product of `b ≫ f : V ⟶ X` and `a : U ⟶ X`.  If `a` and `b` have `P`, then
`W ⟶ V ⟶ Y` has `P`. -/
private theorem presheaf_comp_of_isPullback {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} (P : MorphismProperty Scheme.{u}) [P.IsStableUnderComposition]
    [P.IsStableUnderBaseChange] {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U V W : BigFppfOver B S hS}
    {a : yoneda.obj U ⟶ X} {b : yoneda.obj V ⟶ Y} {f : Y ⟶ X} {r : W ⟶ V} {q : W ⟶ U}
    (h : IsPullback (yoneda.map r) (yoneda.map q) (b ≫ f) a)
    (ha : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf a)
    (hb : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf b) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map r ≫ b) :=
  have := inverseImage_isStableUnderComposition B S hS (P := P) inferInstance
  MorphismProperty.comp_mem _ _ _
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ r).2
      (ha.property _ (yoneda.map q) r h.flip)) hb

/-- **Stacks 0BA3**.  Let `X` be a Jacobson algebraic space and `f : Y ⟶ X` a morphism locally of
finite type.  Then `Y` is Jacobson. -/
@[stacks 0BA3, ega "IV 10.4.7" "Y Jacobson"]
theorem exists_jacobson_atlas_of_isLocallyOfFiniteType (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : Y ⟶ X)
    (hf : IsLocallyOfFiniteType B S hS f)
    (hJac : ∃ (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a ∧
      JacobsonSpace ((BigFppfOver.toScheme B S hS).obj U)) :
    ∃ (V : BigFppfOver B S hS) (b : yoneda.obj V ⟶ Y),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) b ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) b ∧
      JacobsonSpace ((BigFppfOver.toScheme B S hS).obj V) := by
  obtain ⟨U, a, haS, haE, haJ⟩ := hJac
  obtain ⟨V, b, hbS, hbE⟩ := hY.exists_atlas
  have hb := Functor.relativelyRepresentable.of_diag hX.diagonal_representable (b ≫ f)
  let r := yoneda.preimage (hb.fst a)
  have h : IsPullback (yoneda.map r) (yoneda.map (hb.snd a)) (b ≫ f) a := by
    simpa [r] using hb.isPullback a
  have := surjective_isStableUnderComposition.{u}
  have hE := presheaf_comp_of_isPullback _ h haE hbE
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map (hb.snd a)) :=
    hf _ U (yoneda.map r ≫ b) a _ hE haE (by rw [Category.assoc, h.w])
  exact ⟨_, _, presheaf_comp_of_isPullback _ h haS hbS, hE,
    LocallyOfFiniteType.jacobsonSpace ((BigFppfOver.toScheme B S hS).map (hb.snd a))⟩

end AlgebraicGeometry.Space

end
