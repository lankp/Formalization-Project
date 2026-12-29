/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineLocallySpannedDischarge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import SchemeTheory.Descent.BigSiteColimits.AffineCokernelDescent
public import SchemeTheory.Descent.BigSiteColimits.AffineLocalSpanning

/-!
# The span condition at the affine objects, from a global presentation

On a slice of the fppf site associated with a category fibred in groupoids over a big fppf
category of schemes, at an *affine* object `x`, the terminal object is `x` itself and the affine
objects of the slice are those whose underlying scheme is affine.  This file composes the two
halves of the span condition there:

* `SheafOfModules.globalSectionSpan_eq_top_of_surjective_val_app` turns surjectivity of a
  presenting morphism on the sections over an affine object into the statement that the sections
  there are spanned by the restrictions of the sections over `x`, given bases of the sections of
  the presenting coproduct over both objects;
* `AlgebraicGeometry.FibredSite.surjective_val_app_of_isSheafFor_affine_of_isColimit` supplies
  that surjectivity from the sheaf condition for the cokernel of the presenting morphism computed
  in presheaves of modules, together with injectivity of restriction to the members of a finite
  covering family of affine objects.

The bases come from `AlgebraicGeometry.FibredSite.tautBasisOfIsAffineOverCoeffs` at the two
objects, the injectivity from
`AlgebraicGeometry.FibredSite.injective_map_cokernel_of_isAffineOver`, and the sheaf condition is
the one hypothesis which remains.  So the span condition at the affine objects of such a slice is
reduced to the sheaf condition for the presheaf cokernel of the presentation, and nothing else.

No instance is created for the module structures: the ring of global functions on the object
covered acts on the sections over an affine object of the slice through the induced map of global
functions, the algebra structure is the one that map defines, and the scalar towers hold by
`rfl`, so a consumer's own structures are not shadowed.

The relations half of a global presentation asks the same question for the kernel of a covering
of the module by a coproduct of copies of the structure sheaf.  Its module-theoretic content is
recorded here as `Module.BaseChange.mem_span_image_ker_of_liftBaseChange`: a section of the
coproduct over an affine object which the presenting morphism kills is a combination of the
restrictions of the sections it kills over the terminal object.  This is the exact counterpart,
for the relations, of `Module.BaseChange.surjective_liftBaseChange_of_generators`, and it needs
one thing more than that lemma does — injectivity, not merely surjectivity, of the base-change
comparison for the module presented — which is right exactness of the tensor product at work.

## Main results

* `Module.BaseChange.mem_span_image_ker_of_liftBaseChange`: **a relation among the sections of a
  coproduct over an affine object is a combination of the relations over the terminal object**, as
  soon as the base-change comparison of the presenting coproduct is surjective and that of the
  module presented is injective.

## Implementation notes

The commutative rings are the rings of global functions on the underlying schemes and the module
structures over them are the structures over the rings of sections of the coefficient sheaf of
rings, which are the same rings definitionally
(`AlgebraicGeometry.FibredSite.ringStructureSheafCore_over_obj_obj`).  They are introduced by
`inferInstanceAs` rather than by a global instance, and the action of the ring of global functions
on the object covered on the sections over a member is `Module.compHom` along the induced map, so
that both scalar towers are `IsScalarTower.of_algebraMap_smul fun _ _ => rfl`.

The types of those rings are written out rather than abbreviated: a `let`-bound type in the proof
of a theorem is lifted to an auxiliary definition whose statement no longer mentions the ring of
sections, and the lifted statement then fails to typecheck against the one the consumer needs.

The two sheafification conditions on the slice are instance arguments of the first statement,
whose universe of module sections is free, and are produced inside the second from
`CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat` and
`AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat`, which apply because the
universe in which global presentations are taken is at least that of the objects and of the
morphisms of the slice.

## References

* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 06WN](https://stacks.math.columbia.edu/tag/06WN)
* [Stacks Project, Tag 06WV](https://stacks.math.columbia.edu/tag/06WV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe y v w u t

namespace Module.BaseChange

variable {A Bc : Type*} [CommRing A] [CommRing Bc] [Algebra A Bc]
  {PT NT PW NW : Type*} [AddCommGroup PT] [Module A PT] [AddCommGroup NT] [Module A NT]
  [AddCommGroup PW] [Module A PW] [Module Bc PW] [IsScalarTower A Bc PW]
  [AddCommGroup NW] [Module A NW] [Module Bc NW] [IsScalarTower A Bc NW]

/-- **A relation among the sections over an object is a combination of the relations over the
base.**  Let `bW` be the base change of `bT` along `A → Bc`, in the sense that the two squares of
restriction maps commute on elements, let the base-change comparison for the source be surjective
and that for the target injective, and let `bT` be surjective.  Then an element of `PW` which `bW`
kills lies in the `Bc`-span of the restrictions of the elements of `PT` which `bT` kills.

This is the relations counterpart of
`Module.BaseChange.surjective_liftBaseChange_of_generators`, and the one place where injectivity
of the comparison for the module presented is used rather than surjectivity: the element is
written as a base change, its image under `bT ⊗ 1` is seen to vanish, and right exactness of the
tensor product (`LinearMap.lTensor_exact` applied to the kernel of `bT`) exhibits it as coming
from the base change of that kernel. -/
theorem mem_span_image_ker_of_liftBaseChange (bT : PT →ₗ[A] NT) (bW : PW →ₗ[Bc] NW)
    (rP : PT →ₗ[A] PW) (rN : NT →ₗ[A] NW) (hsqb : ∀ p, rN (bT p) = bW (rP p))
    (hP : Function.Surjective (rP.liftBaseChange Bc))
    (hN : Function.Injective (rN.liftBaseChange Bc)) (hbT : Function.Surjective bT) {z : PW}
    (hz : bW z = 0) : z ∈ Submodule.span Bc (rP '' (LinearMap.ker bT : Set PT)) := by
  have key : ∀ u : Bc ⊗[A] LinearMap.ker bT,
      rP.liftBaseChange Bc (LinearMap.lTensor Bc (LinearMap.ker bT).subtype u) ∈
        Submodule.span Bc (rP '' (LinearMap.ker bT : Set PT)) := by
    intro u
    induction u with
    | tmul c k =>
      rw [LinearMap.lTensor_tmul, LinearMap.liftBaseChange_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k.1, k.2, rfl⟩)
    | add u u' hv hv' => rw [map_add, map_add]; exact add_mem hv hv'
  obtain ⟨y, rfl⟩ := hP z
  have h0 : LinearMap.lTensor Bc bT y = 0 := hN (by
    rw [liftBaseChange_comp_lTensor (A := A) (B := Bc) bT bW rP rN hsqb y, hz, map_zero])
  obtain ⟨u, hu⟩ :=
    (lTensor_exact Bc (LinearMap.exact_subtype_ker_map bT) hbT y).1 h0
  exact hu ▸ key u

end Module.BaseChange

end
