/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BidualitySameUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.Homothety

/-!
# Biduality for a dualizing complex, at the universe of the ring

## Main results

* `Dualizing.torAmplitude_derivedHomSelf_of_isDualizingComplex`: `RHom(ω, ω) ⊗ᴸ N[0]` has
  cohomology in degree zero only.
* `Dualizing.isIso_bidualityMor_of_isDualizingComplex`: `K ⟶ RHom(RHom(K, ω), ω)` is an
  isomorphism if `ω` is dualizing and `K` has finite cohomology modules.

## Implementation notes

`Dualizing.isIso_dualizingBidualityMor_of_finiteCohomology` is the statement for modules in any
universe, with the internal Hom over `ULift A`.  Here the internal Hom is that of
`DCAG.DerivedHom.derivedHomAdjunction`.

## References

* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0A7B](https://stacks.math.columbia.edu/tag/0A7B)
* [Stacks Project, Tag 0A69](https://stacks.math.columbia.edu/tag/0A69)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DCAG.DerivedHom

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- For a dualizing complex `ω` the tensor product of `RHom(ω, ω)` with a module in degree zero has
cohomology in degree zero only.  The tensor--Hom adjunction is arbitrary. -/
theorem torAmplitude_derivedHomSelf_of_isDualizingComplex (d : DerivedHomData A)
    (ω : DerivedCategory (ModuleCat.{u} A)) (hω : IsDualizingComplex ω) :
    ∃ a b : ℤ, ∀ (N : ModuleCat.{u} A) (i : ℤ), i ∉ Set.Icc a b →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj
        (d.tensor.obj (d.hom.obj (Opposite.op ω, ω),
          (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N))) := by
  have := isIso_derivedHomothety_of_isDualizingComplex d ω hω
  let e := asIso (derivedHomothety d.toDerivedHomAdjunction
    (DerivedCategory.Q.obj (𝟙_ (Model.Complex A))) d.tensorUnitLeft ω)
  refine ⟨0, 0, fun N i hi ↦ ?_⟩
  have hi' : i ≠ 0 := fun h ↦ hi (by simp [h])
  have hten : d.tensor.obj (d.hom.obj (Opposite.op ω, ω),
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N :=
    d.tensor.mapIso (Iso.prod e.symm (Iso.refl _)) ≪≫
      d.tensorUnitLeft ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N)
  refine IsZero.of_iso ?_
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).mapIso hten)
  rcases lt_or_gt_of_ne hi' with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 i h
  · exact DerivedCategory.isZero_of_isLE _ 0 i h

/-- **Biduality** ([Stacks, Tag 0A7C], [SGA, 6 III 4.9.2]): if `ω` is a dualizing complex and all
cohomology modules of `K` are finite, then `K ⟶ RHom(RHom(K, ω), ω)` is an isomorphism. -/
theorem isIso_bidualityMor_of_isDualizingComplex
    (ω K : DerivedCategory (ModuleCat.{u} A)) (hω : IsDualizingComplex ω)
    (hK : ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K)) :
    IsIso (bidualityMor (derivedHomAdjunction (R := A)).toDerivedHomAdjunction ω K) :=
  isIso_bidualityMor _ _ _
    (derivedHomAdjunction_isUnitorNatural (R := A))
    (derivedHomAdjunction_unitorTriangle (R := A)) ω K
    (isIso_derivedHomothety_of_isDualizingComplex (derivedHomAdjunction (R := A)) ω hω)
    (isIso_internalCurryMor_of_truncLE_pseudoCoherent K ω ω
      hω.finiteInjectiveDimension hω.finiteInjectiveDimension
      (torAmplitude_derivedHomSelf_of_isDualizingComplex (derivedHomAdjunction (R := A)) ω hω)
      (fun n ↦ isPseudoCoherent_truncLEObj K hK n))

end Dualizing
