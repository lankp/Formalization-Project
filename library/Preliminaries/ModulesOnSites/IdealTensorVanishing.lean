/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/IdealTensorVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.IdealSubsheafLocal
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-!
# Tensoring the inclusion of a sheaf of ideals with a module killed by that ideal

Let `(C, O)` be a ringed site and `I ⊆ O` a sheaf of ideals. For a sheaf of `O`-modules `G`
all of whose sections are killed by the corresponding sections of `I`, the map

`I ⊗_O G ⟶ O ⊗_O G`

induced in the first variable by the inclusion `I ⟶ O` is zero. This applies to the graded
pieces `Iⁿ/Iⁿ⁺¹` of the filtration of the structure sheaf by the powers of `I`.

## Implementation notes

The tensor product of sheaves of modules is the sheafification of the objectwise tensor product
of the underlying presheaves of modules, so the map in question is the sheafification of the
presheaf-level map, and sheafification is additive, being a left adjoint of the additive
forgetful functor. The presheaf-level map is objectwise the tensor product of the inclusion
`I(U) ⟶ O(U)` with the identity of `G(U)`, which on pure tensors is `a ⊗ g ↦ a ⊗ g`; reading
the latter in `O(U) ⊗_{O(U)} G(U)` as `1 ⊗ (a · g)` shows that it vanishes as soon as `a · g`
does.

That the sections of `I` kill those of `Iⁿ/Iⁿ⁺¹` is not objectwise information: the projection
`Iⁿ ⟶ Iⁿ/Iⁿ⁺¹` is an epimorphism of sheaves of modules, hence only locally surjective on
sections, so a section `g` of `Iⁿ/Iⁿ⁺¹` is only locally the image of a section `t` of `Iⁿ`.
Where it is, the product of a section of `I` with `t` lies in `I · Iⁿ ⊆ Iⁿ⁺¹` and so dies in the
quotient. Vanishing of a section is itself a local condition, because a sheaf is separated, and
that is what turns the local statement into the objectwise one.

## References

* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory

universe w v₁ u₁ u v

namespace DCAG.Sites

open AlgebraicGeometry.RingedSite

variable {X : RingedSite.{u, v, w}}

attribute [local instance] AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat

variable [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

section Quotient

variable (I : IdealSubsheaf.{v, u, w} X.O)
  {M : _root_.SheafOfModules.{w, v, u, w}
    (C := X.C) (J := X.J)
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O)}
  {N' N : _root_.SheafOfModules.Submodule.{w, v, u, w}
    (R := DCAG.SheafOfModules.Tensor.ringSheaf X.O) M}
  (h : N' ≤ N)
  (hs : idealSmul.{w, v, u, w} (C := X.C) (J := X.J) (O := X.O) (M := M) I N ≤ N')

include h hs

/-- **A step of a filtration whose next term absorbs the product with `I` has a quotient killed
by `I`.** The inclusion of `I · N` into `N`, composed with the projection onto `N/N'`,
vanishes. -/
@[reassoc]
theorem idealSmul_homOfLE_comp_cokernelπ :
    DCAG.SheafOfModules.Submodule.homOfLE (hs.trans h) ≫
      cokernel.π (DCAG.SheafOfModules.Submodule.homOfLE h) = 0 := by
  rw [← DCAG.SheafOfModules.Submodule.homOfLE_comp_homOfLE hs h, Category.assoc,
    cokernel.condition, comp_zero]

/-- **The image in `N/N'` of a section of `N` is killed by every section of `I`.** The product
of a section of `I` with a section of `N` lies in `I · N`, which is contained in `N'` and
therefore dies in the quotient. -/
theorem smul_cokernelπ_homOfLE_app_eq_zero (V : X.Cᵒᵖ)
    (a : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj V) (ha : a ∈ I.obj V)
    (t : (N.toSheafOfModules).val.obj V) :
    a • (cokernel.π (DCAG.SheafOfModules.Submodule.homOfLE h)).val.app V t = 0 := by
  rw [← map_smul]
  exact DCAG.SheafOfModules.val_app_apply_eq_zero _ _
    (idealSmul_homOfLE_comp_cokernelπ I h hs) V
    ⟨a • t.val, smul_mem_idealSmul I ha t.2⟩

/-- **The sections of a sheaf of ideals kill the sections of such a quotient.** A section of
`N/N'` is, after restriction along the arrows of some covering sieve, the image of a section of
`N`, because the projection onto the quotient is an epimorphism of sheaves of modules and hence
locally surjective; there the product with a section of `I` vanishes. A sheaf is separated, so
the product vanishes outright. -/
theorem smul_cokernel_homOfLE_eq_zero (U : X.Cᵒᵖ)
    (a : (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj.obj U) (ha : a ∈ I.obj U)
    (g : (cokernel (DCAG.SheafOfModules.Submodule.homOfLE h)).val.obj U) : a • g = 0 := by
  obtain ⟨S, hS, hlift⟩ := DCAG.SheafOfModules.EpiMono.exists_covering_of_epi
    (cokernel.π (DCAG.SheafOfModules.Submodule.homOfLE h)) g
  refine DCAG.SheafOfModules.eq_zero_of_locally_eq_zero _ hS fun {V} f hf => ?_
  obtain ⟨t, ht⟩ := hlift f hf
  rw [PresheafOfModules.map_smul,
    ← show (cokernel.π (DCAG.SheafOfModules.Submodule.homOfLE h)).val.app (op V) t =
      (cokernel (DCAG.SheafOfModules.Submodule.homOfLE h)).val.map f.op g from ht]
  exact smul_cokernelπ_homOfLE_app_eq_zero I h hs (op V) _ (I.map_mem f.op ha) t

end Quotient

end DCAG.Sites

end
