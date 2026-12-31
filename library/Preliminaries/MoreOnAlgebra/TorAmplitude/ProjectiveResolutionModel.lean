/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/ProjectiveResolutionModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat

/-!
# The projective-resolution model of the derived tensor product

Let `P` be a bounded above complex of flat modules over a commutative ring `R`.  The Tor amplitude
of `P` by projective resolutions of the modules `M` is its Tor amplitude in `D(R)`.

## Main definitions

* `DCAG.TorAmplitude.tensorSwapIso`: the isomorphism `K ⊗ L ≅ L ⊗ K` of tensor products of
  cochain complexes of `R`-modules.

## Main results

* `DCAG.TorAmplitude.hasTorAmplitude_iff_hasTorAmplitude0DJF`: for a bounded above complex of flat
  modules, Tor amplitude `DCAG.TorAmplitude.HasTorAmplitude`, given by the derived tensor product
  with each module, is Tor amplitude `DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude`, given by
  projective resolutions of the modules.

## References

* [Stacks Project, Tag 0652](https://stacks.math.columbia.edu/tag/0652)
* [Stacks Project, Tag 0DJF](https://stacks.math.columbia.edu/tag/0DJF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
  CategoryTheory.MonoidalCategory HomologicalComplex

namespace DCAG.TorAmplitude

universe u

attribute [local instance] HasDerivedCategory.standard

section

/-! ### Exchanging the two factors of a tensor product of cochain complexes -/

variable {R : Type u} [CommRing R]

open CochainComplex.DerivedTensor in
/-- The two factors of a tensor product of cochain complexes of `R`-modules may be exchanged:
`K ⊗ L ≅ L ⊗ K`. -/
noncomputable def tensorSwapIso (K L : CochainComplex (ModuleCat.{u} R) ℤ) :
    (tensorLeft K).obj L ≅ (tensorRight K).obj L :=
  mapBifunctorIso (BraidedCategory.curriedBraidingNatIso (ModuleCat.{u} R)) K L ≪≫
    mapBifunctorFlipIso L K (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)

/-! ### The projective-resolution model at a K-flat complex -/

/-- For a K-flat complex `P`, the projective-resolution model
`DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomology P M i` of `H^i(P ⊗ᴸ_R M)` is the
degree-`i` cohomology of the termwise tensor product complex `P ⊗ M`. -/
private noncomputable def derivedTensorHomologyIsoTermwise
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (hP : P.KFlat) (M : ModuleCat.{u} R) (i : ℤ) :
    DCAG.TorAmplitude.FaithfullyFlat.derivedTensorHomology P M i ≅
      (DCAG.TorAmplitude.Termwise.tensorComplex P M).homology i := by
  have : QuasiIso ((tensorLeft P).map (ProjectiveResolution.of M).π') :=
    quasiIso_tensorLeft_map P hP _
  exact isoOfQuasiIsoAt ((tensorLeft P).map (ProjectiveResolution.of M).π') i ≪≫
    (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
      (tensorSwapIso P ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj M) ≪≫
        DCAG.TorAmplitude.FaithfullyFlat.singleTensorLeftMapHomologicalComplexIso M P ≪≫
        (NatIso.mapHomologicalComplex (BraidedCategory.tensorLeftIsoTensorRight M)
          (ComplexShape.up ℤ)).app P)

/-- For a K-flat, bounded above complex `P` of flat `R`-modules, Tor amplitude of `Q P` in
`[a, b]` for an arbitrary certified derived tensor product (Stacks 0652) is the
projective-resolution Tor amplitude of `P` in `[a, b]` (Stacks 0DJF). -/
theorem hasTorAmplitude_iff_hasTorAmplitude0DJF
    {derivedTensor : DerivedCategory (ModuleCat.{u} R) ⥤
      DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R)}
    (comparison : ∀ N : ModuleCat.{u} R,
      DerivedCategory.Q ⋙ derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N) ⟶
        (tensorModuleRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerived : ∀ N : ModuleCat.{u} R,
      (derivedTensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)).IsLeftDerivedFunctor
          (comparison N)
          (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (hKFlat : P.KFlat)
    (hbounded : ∃ n : ℤ, ∀ i : ℤ, n < i → IsZero (P.X i))
    (hflat : ∀ i : ℤ, Module.Flat R (P.X i)) (a b : ℤ) :
    HasTorAmplitude derivedTensor comparison isLeftDerived (DerivedCategory.Q.obj P) a b ↔
      DCAG.TorAmplitude.FaithfullyFlat.HasTorAmplitude P a b := by
  rw [hasTorAmplitude_iff_termwise_of_flat comparison isLeftDerived P hbounded hflat a b]
  exact ⟨fun h M i hi ↦ (derivedTensorHomologyIsoTermwise P hKFlat M i).isZero_iff.2 (h M i hi),
    fun h M i hi ↦ (derivedTensorHomologyIsoTermwise P hKFlat M i).isZero_iff.1 (h M i hi)⟩

end

end DCAG.TorAmplitude
