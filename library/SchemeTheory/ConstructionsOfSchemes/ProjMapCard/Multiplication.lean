/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjMapCard/Multiplication.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.Basic

/-!
# Tag 01MY: the comparison maps on twists are compatible with the multiplication maps

Let `ψ : 𝒜 →+*ᵍ ℬ` be a homomorphism of nonnegatively graded rings, `U(ψ) ⊆ Proj ℬ` its domain
of definition, `r_ψ : U(ψ) ⟶ Proj 𝒜` the induced morphism and `θ n` the comparison map on the
`n`-th twist. The twists of `Proj 𝒜` carry multiplication maps
`𝒪(n) ⊗ 𝒪(m) → 𝒪(n + m)` (Tag 01MU) making `⨁_n 𝒪(n)` a graded algebra, and Tag 01MY asserts
that the family `θ` is a map of graded algebras. This file proves the multiplicativity clause:

`r_ψ^*𝒪(n) ⊗ r_ψ^*𝒪(m) ⟶ r_ψ^*𝒪(n + m) ⟶ ι^*𝒪(n + m)` equals
`r_ψ^*𝒪(n) ⊗ r_ψ^*𝒪(m) ⟶ ι^*𝒪(n) ⊗ ι^*𝒪(m) ⟶ ι^*𝒪(n + m)`,

where both pulled-back multiplications are formed with the Tag 01CD comparison between the
pullback of a tensor product and the tensor product of the pullbacks.

## The route

The source of both sides is a tensor product of two pullbacks, and nothing can be said about
its sections directly. Composing with the Tag 01CD comparison, which is invertible, replaces
that source by the pullback `r_ψ^*(𝒪(n) ⊗ 𝒪(m))`, and
`DCAG.AlgebraicGeometry.ProjTwistTheta.comparison_comp_pullbackTwistMultiplication` collapses
the left-hand side to `r_ψ^*` of the multiplication map followed by `θ (n + m)`. A morphism out
of a pullback of a tensor product is determined by its adjoint transpose on the
sheafification-unit images of pure tensors (`pullbackTensor_hom_ext`), so the clause reduces to
an identity between sections over an open of `Proj 𝒜`, and there every term is concrete:

* `θ` on a pullback-unit image is the adjoint form of `θ` followed by the identification of
  restriction with pullback (`DCAG.AlgebraicGeometry.ProjTwistTheta.unit_comp_map_twistMap`);
* the Tag 01CD comparison on a pullback-unit image of a pure tensor is the pure tensor of the
  pullback-unit images (`DCAG.RingedSpace.comparison_homEquiv_unit_tmul`);
* its *inverse* on a pure tensor of sections read through the restriction functor is the
  companion file's `restrictFunctorIsoPullback_tensorSheafUnit_eq`, which is the step no
  earlier round could take;
* and what is left is multiplicativity on sections, which is
  `DCAG.AlgebraicGeometry.ProjTwistTheta.twistPushforwardMap_mul_val` — the fibre comparison
  is a ring homomorphism.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules` is a `def`, so every transport of an equality of morphisms
onto an element is `congrArg` of a function that evaluates a morphism, and the computation is a
chain of `Eq.trans`; a rewrite fails its motive check even where both sides print identically.
The one `rw` in the file is the cancellation of the comparison isomorphism, which happens before
any element is in sight.

Each of the identities above is used in the spelling
`CategoryTheory.PresheafOfModules.Hom.app _ (.op U)`; the twist files use
`(_.val.app (.op U)).hom'` and `DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection`,
  and all three agree by
`rfl`.

## What is not done

The unit law in the spelling of the tagged statement and uniqueness of the family of comparison
maps are not proved here; neither is the statement that `θ` is an isomorphism.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousLocalization TopologicalSpace CategoryTheory Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.RingedSpace PresheafOfModules RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare DCAG.AlgebraicGeometry.ProjTwistTheta
open DCAG.AlgebraicGeometry.TwistTensor DCAG.AlgebraicGeometry.ProjInvertibleLocus
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.ProjMapCard

universe u w w'

/-! ### Morphisms out of the pullback of a tensor product -/

section Generic

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
  (P Q : SheafOfModules.{u} (structureRingSheaf Y))

/-- The adjoint transpose of a morphism out of a pullback, evaluated on a section, is the
morphism evaluated on the pullback-unit image of that section. -/
public theorem homEquiv_app_pullbackUnit {R : SheafOfModules.{u} (structureRingSheaf X)}
    (α : (pullbackFunctor f).obj P ⟶ R) (U : (Opens Y.carrier)ᵒᵖ) (t : P.val.obj U) :
    Hom.app ((pullbackAdjunction f).homEquiv P R α).val U t =
      Hom.app α.val ((opensMap f).op.obj U) (pullbackUnit f P U t) := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- **Two morphisms out of `f^*(P ⊗ Q)` are equal as soon as their adjoint transposes agree on
the sheafification-unit images of pure tensors of sections.** This is the extensionality
principle the multiplicativity clause is proved with: the source of the clause has no usable
sections, and this is what replaces them. -/
public theorem pullbackTensor_hom_ext {R : SheafOfModules.{u} (structureRingSheaf X)}
    (α β : (pullbackFunctor f).obj (((Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨((Y)).presheaf, ((Y)).IsSheaf⟩))).obj (P, Q)) ⟶ R)
    (h : ∀ (U : Opens Y.carrier) (x : P.val.obj (op U)) (y : Q.val.obj (op U)),
      Hom.app α.val (op ((opensMap f).obj U))
          (pullbackUnit f (((Functor.uncurry.obj
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨((Y)).presheaf, ((Y)).IsSheaf⟩))).obj (P, Q)) (op U)
            (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
              ⟨(Y).presheaf, (Y).IsSheaf⟩).unit.app
              (PresheafOfModules.tensorObj (O := (Y).presheaf) (P).val (Q).val)) (op U) (x ⊗ₜ y))) =
        Hom.app β.val (op ((opensMap f).obj U))
          (pullbackUnit f (((Functor.uncurry.obj
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            ⟨((Y)).presheaf, ((Y)).IsSheaf⟩))).obj (P, Q)) (op U)
            (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
              ⟨(Y).presheaf, (Y).IsSheaf⟩).unit.app
              (PresheafOfModules.tensorObj (O := (Y).presheaf) (P).val (Q).val)) (op U)
              (x ⊗ₜ y)))) :
    α = β := by
  refine ((pullbackAdjunction f).homEquiv _ _).injective ?_
  refine DCAG.SheafOfModules.Tensor.sheafification_hom_ext
    (PresheafOfModules.tensorObj_hom_ext fun U x y ↦ ?_)
  exact (homEquiv_app_pullbackUnit f _ α U _).trans
    ((h U.unop x y).trans (homEquiv_app_pullbackUnit f _ β U _).symm)

/-- The Tag 01CD comparison on the pullback-unit image of the sheafification-unit image of a
pure tensor: the pure tensor of the two pullback-unit images. -/
public theorem comparison_pullbackUnit_tensorSheafUnit (U : Opens Y.carrier)
    (x : P.val.obj (op U)) (y : Q.val.obj (op U)) :
    Hom.app ((DCAG.PullbackTensorIso.pullbackTensorIso f).hom.app (P, Q)).val
        (op ((opensMap f).obj U))
        (pullbackUnit f (((Functor.uncurry.obj
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨((Y)).presheaf, ((Y)).IsSheaf⟩))).obj (P, Q)) (op U)
          (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
            ⟨(Y).presheaf, (Y).IsSheaf⟩).unit.app
            (PresheafOfModules.tensorObj (O := (Y).presheaf) (P).val (Q).val)) (op U) (x ⊗ₜ y))) =
      Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
        ⟨(X).presheaf, (X).IsSheaf⟩).unit.app
        (PresheafOfModules.tensorObj (O := (X).presheaf) (((pullbackFunctor f).obj P)).val
        (((pullbackFunctor f).obj Q)).val))
        (op ((opensMap f).obj U))
        (pullbackUnit f P (op U) x ⊗ₜ pullbackUnit f Q (op U) y) :=
  (DCAG.PullbackTensorIso.comparison_val_app_pullbackUnit f P Q U _).trans
    (comparison_homEquiv_unit_tmul f P Q (op U) x y)

end Generic

end DCAG.AlgebraicGeometry.ProjMapCard

end
