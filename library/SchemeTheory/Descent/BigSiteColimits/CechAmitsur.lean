/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/CechAmitsur.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Preliminaries.CommutativeAlgebra.Descent.AmitsurComplex
public import SchemeTheory.Descent.BigSiteColimits.H1Vanishing

/-!
# The Čech complex of a single covering morphism, and the Amitsur complex

Let `h : W ⟶ U` be a morphism of a site, let `V` be a double self-product of `W` over `U` with
projections `q₁, q₂ : V ⟶ W`, and let `V₃` be a triple one with the three projections
`t₁₂, t₁₃, t₂₃ : V₃ ⟶ V` onto the double products.  The alternating sums of the restriction maps
along these arrows are the first two differentials of the Čech complex of the one-element
covering `{h}` with values in a presheaf of modules, and this file identifies that complex with
the Amitsur complex of `Module.Descent` and transports the exactness of the latter back to
sections.

The identification is taken as data, in the shape the identification actually comes in: three
maps from the terms `B ⊗[A] M`, `B ⊗[A] (B ⊗[A] M)` and `B ⊗[A] (B ⊗[A] (B ⊗[A] M))` of the
Amitsur complex of an `A`-module `M` along `A → B` to the sections of the presheaf over `W`, `V`
and `V₃`, together with the two equations saying that the Čech differentials correspond to the
Amitsur differentials.  Those two equations are the whole content of the identification: over an
affine object with ring `A`, covered by an affine object with ring `B`, the double and triple
products have rings `B ⊗[A] B` and `B ⊗[A] B ⊗[A] B`, the first projection of the double product
is `b ⊗ₜ m ↦ b ⊗ₜ (1 ⊗ₜ m)` and the second is `x ↦ 1 ⊗ₜ x`, so their difference is
`Module.Descent.amitsurDiff₀`, and likewise the three projections of the triple product insert a
`1` into the three slots, so their alternating sum is `Module.Descent.amitsurDiff₁`.

Nothing here assumes that the presheaf of modules is a sheaf, that `U`, `W`, `V` and `V₃` are
affine, or that `{h}` is a covering.  What the results below do with the identification is
exactly what the Amitsur complex supplies: in degree zero, that a section over `W` on which the
two projections agree is the restriction of a section over `U`, which is the sheaf condition for
the one-element covering; and in degree one, that a `1`-cocycle over `V` is the Čech coboundary
of a section over `W`, which is the vanishing of the first Čech cohomology of the covering.  Both
are stated in element form and as the surjectivity of a map of sections onto the cocycles.

The last result is the passage from the first Čech cohomology to the descent of sections.  A
section of the target of a morphism `b` which lifts over `W` gives a `1`-cocycle with values in
the kernel of `b`, namely the Čech coboundary of the lift; a `1`-cocycle of the kernel which is a
coboundary corrects the lift to one that descends; and the lift that descends has an image over
`U` which agrees with the given section after restriction, hence agrees with it.  So the
vanishing of the first Čech cohomology **of the kernel** of `b`, and not of its source, is what
makes `b` surjective on sections.

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
-/

@[expose] public section

open CategoryTheory Opposite TensorProduct

universe u v r m

namespace PresheafOfModules

section Cech

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{r}} (P : PresheafOfModules.{m} R)

/-- Restriction along a composite is the composite of the restrictions.  This is
`PresheafOfModules.map_comp_apply` for arrows of `C` rather than of `Cᵒᵖ`, and in the
`PresheafOfModules.restrictₛₗ` spelling the submodule lemmas apply to.

Named with the `_op` suffix because `PresheafOfModules.restrictₛₗ_restrictₛₗ` already exists
for arrows of `Cᵒᵖ` with the module universe pinned to the ring universe, which this form is
not; the two are different statements, not duplicates. -/
lemma restrictₛₗ_restrictₛₗ_op {U W V : C} (a : V ⟶ W) (g : W ⟶ U) (x : P.obj (op U)) :
    P.restrictₛₗ a.op (P.restrictₛₗ g.op x) = P.restrictₛₗ (a ≫ g).op x := by
  simp only [restrictₛₗ_apply, op_comp]
  exact (P.map_comp_apply g.op a.op x).symm

end Cech

end PresheafOfModules

end
