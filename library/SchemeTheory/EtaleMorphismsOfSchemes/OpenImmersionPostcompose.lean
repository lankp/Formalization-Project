/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/OpenCovariance/Postcompose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Topologies.Etale
public import Preliminaries.SitesAndSheaves.Pretopology.EquivalenceComparison

/-!
# Composition with an open immersion in the big étale site

## Main results

* `AlgebraicGeometry.SmallEtale.scheme_range_comp_iso`: the composition with an isomorphism does not
  change the image of a morphism.

## References

* [Stacks Project, Tag 0F6S](https://stacks.math.columbia.edu/tag/0F6S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) {X' X Y : B.Scheme} (j : X' ⟶ X)
  [IsOpenImmersion (B.inclusion.map j)]

section Postcompose

/-- An open immersion is a monomorphism of the big étale site. -/
instance mono_openImmersion : Mono j := by
  refine ⟨fun {Z} g h e ↦ B.inclusion.map_injective ?_⟩
  have : Mono (B.inclusion.map j) := inferInstance
  rw [← cancel_mono (B.inclusion.map j), ← Functor.map_comp, ← Functor.map_comp, e]

/-- The composition with a morphism, as a functor between slice categories, preserves fibre
products. -/
instance preservesPullbacks_overMap {P Q : B.Scheme} (g : P ⟶ Q) :
    PreservesLimitsOfShape WalkingCospan (Over.map g) := by
  have h : PreservesLimitsOfShape WalkingCospan (Over.map g ⋙ Over.forget Q) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (Over.forget P))
  exact preservesLimitsOfShape_of_reflects_of_preserves (Over.map g) (Over.forget Q)

end Postcompose

section BaseChangeHom

variable (f : X ⟶ Y)

omit [IsOpenImmersion (B.inclusion.map j)] in
/-- The composition with an isomorphism does not change the image of a morphism. -/
theorem scheme_range_comp_iso {P Q R : Scheme.{u}} (e : P ⟶ Q) [IsIso e] (k : Q ⟶ R) :
    Set.range (e ≫ k).base = Set.range k.base := by
  have hsurj : Function.Surjective e.base := fun x ↦
    ⟨(inv e).base x, congrArg (fun m : Q ⟶ Q ↦ m.base x) (IsIso.inv_hom_id e)⟩
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, hsurj.range_eq, Set.image_univ]

end BaseChangeHom

end AlgebraicGeometry.SmallEtale
