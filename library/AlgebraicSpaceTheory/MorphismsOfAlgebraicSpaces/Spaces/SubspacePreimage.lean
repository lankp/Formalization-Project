/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SubspacePreimage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation

/-!
# Inverse images of subspaces of algebraic spaces

The inverse image of a subspace `Z` of `X` along `f : Y ⟶ X` is
`CategoryTheory.Subfunctor.preimage`.

## Main definitions

* `AlgebraicGeometry.Space.IsSubspaceWith`: a subspace whose inclusion has a given property `Q`.

## Main results

* `CategoryTheory.Subfunctor.isPullback_preimage`: **Stacks 083Q**, the inverse image is the fibre
  product `Z ×[X] Y`.
* `AlgebraicGeometry.Space.isClosedSubspace_preimage`: **Stacks 083Q**, the inverse image of a
  closed subspace is a closed subspace.

## References

* [Stacks Project, Tag 083Q](https://stacks.math.columbia.edu/tag/083Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Subfunctor

/-- The second leg of a cone over `Z.ι` and `f` lands in the preimage of `Z`. -/
private lemma range_snd_le_preimage {C : Type*} [Category C] {X Y : C ⥤ Type u}
    (f : Y ⟶ X) (Z : Subfunctor X) (s : PullbackCone Z.ι f) :
    Subfunctor.range s.snd ≤ Z.preimage f := by
  intro i y hy
  obtain ⟨a, rfl⟩ := hy
  have hv : f.app i (s.snd.app i a) = (Z.ι.app i) (s.fst.app i a) := by
    simpa using (congrArg (fun k ↦ k a) (congr_app s.condition i)).symm
  change f.app i (s.snd.app i a) ∈ Z.obj i
  rw [hv]
  exact (s.fst.app i a).property

add_to_stacks 083Q "inverse-image construction" CategoryTheory.Subfunctor.preimage

/-- **Stacks 083Q.** The inverse image of a subfunctor is its fibre product with the source of the
morphism. -/
@[stacks 083Q "fibre-product characterization"]
theorem isPullback_preimage {C : Type*} [Category C] {X Y : C ⥤ Type u}
    (f : Y ⟶ X) (Z : Subfunctor X) :
    IsPullback (Z.fromPreimage f) (Z.preimage f).ι Z.ι f := by
  have hc : Z.fromPreimage f ≫ Z.ι = (Z.preimage f).ι ≫ f :=
    Subfunctor.fromPreimage_ι Z f
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hc) ?_
  refine PullbackCone.IsLimit.mk hc (fun s ↦
    Subfunctor.lift s.snd (range_snd_le_preimage f Z s)) ?_ ?_ ?_
  · intro s
    apply (cancel_mono Z.ι).mp
    rw [Category.assoc, hc, ← Category.assoc, Subfunctor.lift_ι, s.condition]
  · intro s
    simp [Subfunctor.lift_ι]
  · intro s m hm₁ hm₂
    apply (cancel_mono (Z.preimage f).ι).mp
    simpa [Subfunctor.lift_ι] using hm₂

/-- In a cartesian square of presheaves of types, the range of a leg is the preimage of the range of
the opposite leg. -/
theorem range_eq_preimage_of_isPullback {C : Type*} [Category C] {W X Y Z : C ⥤ Type u}
    {f : W ⟶ X} {g : W ⟶ Y} {a : X ⟶ Z} {b : Y ⟶ Z} (sq : IsPullback f g a b) :
    Subfunctor.range f = (Subfunctor.range b).preimage a := by
  ext i w
  change w ∈ Set.range (f.app i) ↔ a.app i w ∈ Set.range (b.app i)
  simpa using congrArg (fun s : Set _ ↦ w ∈ s)
    (Limits.Types.range_fst_of_isPullback (sq.map ((evaluation _ _).obj i)))

end CategoryTheory.Subfunctor

namespace AlgebraicGeometry.Space

/-- A monomorphism of functors to types is the inclusion of its range, after the isomorphism onto
the range. -/
theorem inv_toRange_comp {C : Type*} [Category C] {F F' : C ⥤ Type u} (f : F' ⟶ F) [Mono f] :
    (asIso (Subfunctor.toRange f)).inv ≫ f = (Subfunctor.range f).ι :=
  (asIso (Subfunctor.toRange f)).inv_comp_eq.2 (Subfunctor.toRange_ι f).symm

/-- A subfunctor is a *`Q`-subspace* if it is an algebraic space and the represented base changes of
its inclusion have `Q`. For open immersions, closed immersions and immersions these are
`IsOpenSubspace`, `IsClosedSubspace` and `IsLocallyClosedSubspace`. -/
abbrev IsSubspaceWith (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (Q : MorphismProperty Scheme.{u}) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (Z : Subfunctor F) : Prop :=
  IsAlgebraicSpace B S hS Z.toFunctor ∧
    (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf Z.ι

/-- The inverse image of a `Q`-subspace along a morphism of algebraic spaces is a `Q`-subspace. -/
theorem isSubspaceWith_preimage {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {Q : MorphismProperty Scheme.{u}} {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : Y ⟶ X)
    (Z : Subfunctor X) (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsSubspaceWith B S hS Q Z) : IsSubspaceWith B S hS Q (Z.preimage f) := by
  have hsq := Subfunctor.isPullback_preimage f Z
  exact ⟨isAlgebraicSpace_of_iso B S hS hsq.isoPullback
      (isAlgebraicSpace_pullback B S hS Z.ι f hZ.1 hY hX),
    (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback hsq hZ.2⟩

/-- **Stacks 083Q.** The inverse image of a closed subspace along a morphism of algebraic spaces is
a closed subspace. -/
@[stacks 083Q "closedness of inverse image"]
theorem isClosedSubspace_preimage
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : Y ⟶ X) (Z : Subfunctor X)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsClosedSubspace B S hS Z) :
    IsClosedSubspace B S hS (Z.preimage f) :=
  isSubspaceWith_preimage f Z hX hY hZ

end AlgebraicGeometry.Space

end
