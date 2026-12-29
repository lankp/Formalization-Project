/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DenseSchematicLocusEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionCriteria
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus

/-!
# The local nonemptiness hypothesis of Tag 086U is equivalent to its conclusion

For an algebraic space `X` over a scheme `S`, the conclusion of Tag 086U, that `X` has a
representable open subspace with dense point set, is equivalent to the hypothesis that every
nonempty open subspace of `X` contains a nonempty representable open subspace. An algebraic space
also has a largest open subspace which is a scheme (Tag 03JH).

## Main results

* `AlgebraicGeometry.Space.isRepresentable_of_le_of_isRepresentable`: an open subspace
  contained in a representable subfunctor is representable.
* `AlgebraicGeometry.Space.isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace`:
  the schematic locus of an algebraic space is an open subspace and is representable.

## References

* [Stacks Project, Tag 086U](https://stacks.math.columbia.edu/tag/086U)
* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 02YX](https://stacks.math.columbia.edu/tag/02YX)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open subspace of a presheaf on the big fppf site of `S` which is contained in a
representable subfunctor is itself representable. -/
theorem isRepresentable_of_le_of_isRepresentable
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {H L : Subfunctor X}
    (hH : IsOpenSubspace B S hS H) (hle : H ≤ L) (hL : L.toFunctor.IsRepresentable) :
    H.toFunctor.IsRepresentable := by
  have hmono : Mono (Subfunctor.homOfLe hle) := mono_of_mono_fac (Subfunctor.homOfLe_ι hle)
  set H' := Subfunctor.range (Subfunctor.homOfLe hle) with hH'def
  have hH' : IsOpenSubspace B S hS H' := isOpenSubspace_of_le B S hS H L hH hle
  set e := L.toFunctor.reprW with hedef
  have hpb := hH'.2.rep.isPullback e.hom
  have hiso : IsPullback (𝟙 H'.toFunctor) (H'.ι ≫ e.inv) H'.ι e.hom :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  exact Functor.IsRepresentable.mk' (hpb.isoIsPullback _ _ hiso ≪≫
    (asIso (Subfunctor.toRange (Subfunctor.homOfLe hle))).symm)

/-- The schematic locus of an algebraic space over `S` is an open subspace and is
representable. -/
@[stacks 03JH "openness and representability"]
theorem isOpenSubspace_and_isRepresentable_schematicLocus_of_isAlgebraicSpace
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X) :
    IsOpenSubspace B S hS (schematicLocus B S hS X) ∧
      (schematicLocus B S hS X).toFunctor.IsRepresentable := by
  classical
  obtain ⟨μ, hμ, hbound⟩ := exists_lt_cutoff_size_le_of_isOpenSubspace B S hS hX
  have hsmall := small_isRepresentable_isOpenSubspace B S hS hX
  let e := (equivShrink {G : Subfunctor X //
    IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable}).symm
  have hcof : ∀ G : Subfunctor X, IsOpenSubspace B S hS G → G.toFunctor.IsRepresentable →
      G ≤ ⨆ i, (e i).1 := fun G h1 h2 =>
    le_iSup_of_le (e.symm ⟨G, h1, h2⟩) (le_of_eq (by rw [e.apply_symm_apply]))
  have hι : Cardinal.mk (Shrink.{u} {G : Subfunctor X //
      IsOpenSubspace B S hS G ∧ G.toFunctor.IsRepresentable}) < B.cutoff :=
    mk_lt_cutoff_of_injective_points B S hS hX
      (fun i => Set.range (pointsMap B S hS (e i).1.toFunctor (e i).1.ι)) fun a b h =>
      e.injective (Subtype.ext (eq_of_range_pointsMap_ι_eq B S hS (e a).2.1 (e b).2.1 h))
  exact isOpenSubspace_and_isRepresentable_schematicLocus_of_size_le
    B S hS hX (fun i => (e i).1) (fun i => (e i).2.1) (fun i => (e i).2.2) hcof
    hι hμ (fun i T hT => hbound T _ (e i).2.1 hT)

end AlgebraicGeometry.Space

end
