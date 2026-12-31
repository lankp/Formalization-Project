/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/WeaklyAssociatedTensorPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Weakly associated points of a tensor product with a pullback

Let $f : X → S$ be a morphism of schemes, let $F$ be an $\mathcal O_X$-module and let $G$ be an
$\mathcal O_S$-module. The stalk of $F ⊗ f^* G$ at $x$ is $F_x ⊗_{\mathcal O_{S, f(x)}} G_{f(x)}$,
so its weakly associated points are read there.

## Main results

* `DCAG.Divisors.exists_tensorStalkLinearEquiv`: the stalk of a tensor product
* `DCAG.Divisors.isWeaklyAssociatedPoint_tensorPullback_iff`: the weakly associated points of
  $F ⊗ f^* G$
* `DCAG.Divisors.mem_relativeAssassin_iff_isAssociatedPoint_asFiber`: the relative assassin is read
  on the fibre through the point

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 05IH](https://stacks.math.columbia.edu/tag/05IH)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TensorProduct Opposite

universe u

namespace DCAG.Divisors

/-- The stalk of a tensor product of two `𝒪_X`-modules is the tensor product of their stalks over
the local ring. -/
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
  rw [DCAG.SheafOfModules.stalkModule_eq, DCAG.SheafOfModules.stalkModule_eq,
    DCAG.SheafOfModules.stalkModule_eq (X := X.toRingedSpace)
      (F := ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj F).obj P) :
          _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace)).val) (x := x)] at e
  exact ⟨e⟩

/-- A point `x` is weakly associated to `F ⊗ f^* G` if and only if the maximal ideal of `𝒪_{X, x}`
is weakly associated to `F_x ⊗ G_{f x}`, the tensor product over `𝒪_{S, f x}`. -/
theorem isWeaklyAssociatedPoint_tensorPullback_iff {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) (G : S.Modules) (x : X) :
    letI : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    letI : Module (S.presheaf.stalk (f x))
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
      Module.compHom _ (f.stalkMap x).hom
    haveI : IsScalarTower (S.presheaf.stalk (f x)) (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x) :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    IsWeaklyAssociatedPoint
      (((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toLocallyRingedSpace.toRingedSpace)).presheaf,
          ((X.toLocallyRingedSpace.toRingedSpace)).IsSheaf⟩).obj (F)).obj
            (((Scheme.Modules.pullback f).obj G))))) x ↔
      IsWeaklyAssociatedPrime (X.presheaf.stalk x)
        (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x ⊗[S.presheaf.stalk (f x)]
          TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (f x))
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) := by
  let R := S.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  let N := TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf x
  let M := TopCat.Presheaf.stalk (C := Ab.{u}) G.val.presheaf (f x)
  let : Algebra R B := (f.stalkMap x).hom.toAlgebra
  let : Module R N := Module.compHom N (f.stalkMap x).hom
  have : IsScalarTower R B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let P := (Scheme.Modules.pullback f).obj G
  let T := ((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.toLocallyRingedSpace.toRingedSpace.presheaf,
      X.toLocallyRingedSpace.toRingedSpace.IsSheaf⟩).obj F).obj P
  let : Module B (TopCat.Presheaf.stalk (C := Ab.{u}) T.val.presheaf x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) T.val x
  obtain ⟨eT⟩ := exists_tensorStalkLinearEquiv F P x
  obtain ⟨eP, -⟩ := RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    f.toLRSHom.toShHom G x
  let eP' : TopCat.Presheaf.stalk (C := Ab.{u}) P.val.presheaf x ≃ₗ[B] TensorProduct R B M := eP
  exact LinearEquiv.isWeaklyAssociatedPrime_iff (eT.trans ((eP'.lTensor N).trans
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R B B N M))) _

/-- A point of `X` is in the relative assassin of `F` over `S` if and only if it is an associated
point of the restriction of `F` to the fibre through it. -/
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
