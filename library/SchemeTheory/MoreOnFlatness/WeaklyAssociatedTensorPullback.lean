/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/WeaklyAssociatedTensorPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Weakly associated points of a flat tensor product over a general base

Let `f : X ⟶ S` be a morphism of schemes locally of finite type, let `F` be a finite-type
quasi-coherent `𝒪_X`-module which is flat over `S` at a point `x`, and let `G` be a
quasi-coherent `𝒪_S`-module. The point `x` is weakly associated to `F ⊗_{𝒪_X} f^*G` exactly
when `f x` is weakly associated to `G` and `x` lies in the relative assassin `Ass_{X/S}(F)`.

This file reduces that statement, at the level of the local rings at `x` and `f x`, to the
purely algebraic fibrewise description of the weakly associated primes of a flat tensor
product, which is Stacks tag 05II. That description is taken as an explicit hypothesis;
everything else is proved.

## Main results

* `DCAG.Divisors.mem_relativeAssassin_iff_isAssociatedPoint_asFiber` describes membership
  in the relative assassin by association on the one fibre through the point.
* `DCAG.Divisors.exists_tensorStalkLinearEquiv` and
  `DCAG.Divisors.exists_modulePullbackStalkLinearEquiv_of_eq` are the two stalk
  computations used: the stalk of a tensor product, and the stalk of a pullback at a point
  presented as an image.

## Implementation notes

The reduction is organized so that the mathematics happens in
`isWeaklyAssociatedPrime_iff_isAssociatedPrime_fiber_of_formula`, whose hypotheses are a
local homomorphism of local rings, a finite flat module, and three comparison equivalences.
Instantiating it is then pure bookkeeping, and no competing typeclass instance on a stalk can
interfere with the algebra, which is what goes wrong when such an assembly is carried out
directly on the scheme-level objects.

Both stalk computations are stated as `Nonempty` of a type of linear equivalences rather than
as data. This matters for the second one: the point `x` of `X` is the image `i z` of a point
of the fibre, and the comparison must be transported along that equality of points. Inside a
proof of a proposition the transport is a `subst` followed by the reduction of
`TopCat.Presheaf.stalkCongr` at a reflexivity witness; produced as data the same transport
does not typecheck at the ambient reducibility setting.

The module structure on a stalk that the associated- and weakly-associated-point predicates
are stated over is `AlgebraicGeometry.Scheme.Modules.moduleStalk`; the Tag 01CB stalk
isomorphism is stated over `DCAG.SheafOfModules.TensorStalkRingedSpace.stalkModule`, and the two
  are identified by
`DCAG.SheafOfModules.stalkModule_eq`.

## References

* [Stacks Project, Tag 05IH](https://stacks.math.columbia.edu/tag/05IH)
* [Stacks Project, Tag 05II](https://stacks.math.columbia.edu/tag/05II)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TensorProduct Opposite

universe u

namespace DCAG.Divisors

/-! ### Transport of the two prime conditions along a linear equivalence

The weakly associated case is `LinearEquiv.isWeaklyAssociatedPrime_iff`. -/

/-- Along a surjective ring map `R → S` association of an ideal of `S` to an `S`-module is
association of its contraction to the same module read over `R`: the two colon ideals
correspond under contraction, and a prime of `S` is recovered from its contraction. -/
alias isAssociatedPrimeStacks_comap_iff := isAssociatedPrimeStacks_comap_surjective_iff

/-! ### The two stalk computations -/

/-- **Stacks 01CB at Mathlib's stalk module structures.** The stalk of a tensor product of
two `𝒪_X`-modules is the tensor product of their stalks over the local ring. -/
theorem exists_tensorStalkLinearEquiv {X : Scheme.{u}} (F P : X.Modules) (x : X) :
    letI : Module (X.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := Ab.{u})
          ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X.toRingedSpace)).presheaf,
            ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (P))).val.presheaf x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) ((((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (P))).val x
    Nonempty (
      (TopCat.Presheaf.stalk (C := Ab.{u})
          ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X.toRingedSpace)).presheaf,
            ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj (P))).val.presheaf x)
        ≃ₗ[X.presheaf.stalk x]
        TensorProduct (X.presheaf.stalk x)
          (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x)
          (TopCat.Presheaf.stalk (C := Ab.{u}) P.val.presheaf x)) := by
  have e := DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso X.toRingedSpace x F P
  -- The first two rewrites land on `F.val` and `P.val`. The third one, on the stalk of the
  -- tensor product, has to be instantiated by hand: that object's type names its sheaf of
  -- rings as `DCAG.SheafOfModules.Tensor.ringSheaf`, a semireducible definition, so the
  -- implicit ringed space of `stalkModule` cannot be read off it while matching. Naming the
  -- same object over `structureSheafRing`, which is `instance_reducible`, supplies it.
  rw [DCAG.SheafOfModules.stalkModule_eq, DCAG.SheafOfModules.stalkModule_eq,
    DCAG.SheafOfModules.stalkModule_eq (X := X.toRingedSpace)
      (F := ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj F).obj P) :
          _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace)).val) (x := x)] at e
  exact ⟨e⟩

/-! ### The relative assassin at one point -/

/-- A point of `X` lies in the relative assassin `Ass_{X/S}(F)` exactly when the point it
determines on its own fibre is associated to the restriction of `F` to that fibre: a point of
`X` lies over only one point of `S`. -/
theorem mem_relativeAssassin_iff_isAssociatedPoint_asFiber {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) (x : X) :
    x ∈ relativeAssassin f F ↔
      IsAssociatedPoint ((Scheme.Modules.pullback (f.fiberι (f x))).obj F) (f.asFiber x) := by
  rw [mem_relativeAssassin]
  refine ⟨?_, fun h => ⟨f x, f.asFiber x, h, f.fiberι_asFiber x⟩⟩
  rintro ⟨s, w, hw, hx⟩
  obtain rfl : f x = s := by
    rw [← hx]
    exact Set.mem_preimage.mp ((f.range_fiberι s) ▸ Set.mem_range_self w)
  obtain rfl : w = f.asFiber x :=
    (f.fiberι (f x)).isEmbedding.injective (hx.trans (f.fiberι_asFiber x).symm)
  simpa only [mem_associatedPoints_iff] using hw

end DCAG.Divisors

end
