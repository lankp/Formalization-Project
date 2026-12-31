/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/PseudoCoherentMap/FiniteFreeDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.FinitePresentation.ColimitsII.QuasiFiniteFactorization
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlatComp
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.MoreOnAlgebra.Locality
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Finite
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Summand
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import SchemeTheory.Descent.MorphismProperty.FaithfullyFlatRing

/-!
# Descent of pseudo-coherence along a finite free algebra

Let `R → A → A'` be homomorphisms of commutative rings such that `A'` is a finite free `A`-module,
not zero. If `A'` is pseudo-coherent over `R`, so is `A`.

## Main results

* `Algebra.PseudoCoherent.of_linearEquiv_fin_succ`: the statement for `A'` of rank `r + 1`.
* `Algebra.PseudoCoherent.of_finite_free`: the statement above.
* `Algebra.PseudoCoherent.of_finite_free_faithfullyFlat`: the statement for faithfully flat `A'`.

## References

* [Stacks Project, Tag 0699](https://stacks.math.columbia.edu/tag/0699)
* [Stacks Project, Tag 0673](https://stacks.math.columbia.edu/tag/0673)
* [Stacks Project, Tag 0676](https://stacks.math.columbia.edu/tag/0676)
* [Stacks Project, Tag 0367](https://stacks.math.columbia.edu/tag/0367)
* [Stacks Project, Tag 067H](https://stacks.math.columbia.edu/tag/067H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.PseudoCoherent

/-- The `A`-module `A'` is the restriction of scalars of the ring `A'`. -/
private def restrictScalarsSelfEquiv {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] :
    A' ≃ₗ[A] (ModuleCat.restrictScalars.{u} (algebraMap A A')).obj (ModuleCat.of A' A') :=
  { AddEquiv.refl A' with map_smul' := fun a x ↦ Algebra.smul_def a x }

/-- If `A'` is free of rank `r + 1` over `A`, it is the direct sum of `A` and a free module of rank
`r`. -/
private def restrictScalarsSelfBiprodIso {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] {r : ℕ} (b : A' ≃ₗ[A] (Fin (r + 1) → A)) :
    (ModuleCat.restrictScalars.{u} (algebraMap A A')).obj (ModuleCat.of A' A') ≅
      ModuleCat.of A A ⊞ ModuleCat.of A (Fin r → A) :=
  LinearEquiv.toModuleIso
      (restrictScalarsSelfEquiv.symm.trans (b.trans (Fin.consLinearEquiv A fun _ ↦ A).symm)) ≪≫
    (ModuleCat.biprodIsoProd (ModuleCat.of A A) (ModuleCat.of A (Fin r → A))).symm

/-- If `A'` is free of rank `r + 1` over `A`, its restriction of scalars in `D(A)` is the direct sum
of `A` and a free module of rank `r`, in degree zero. -/
private def singleRestrictScalarsBiprodIso {A A' : Type u} [CommRing A] [CommRing A']
    [Algebra A A'] {r : ℕ} (b : A' ≃ₗ[A] (Fin (r + 1) → A)) :
    (ModuleCat.restrictScalars.{u} (algebraMap A A')).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A') 0).obj (ModuleCat.of A' A')) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⊞
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A (Fin r → A)) := by
  let G := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let : G.Additive := inferInstance
  let : PreservesFiniteBiproducts G := Functor.preservesFiniteBiproductsOfAdditive G
  let : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBiproducts G
  exact ((ModuleCat.restrictScalars.{u} (algebraMap A A')).mapDerivedCategorySingleFunctor
      0).app (ModuleCat.of A' A') ≪≫ G.mapIso (restrictScalarsSelfBiprodIso b) ≪≫
    G.mapBiprod (ModuleCat.of A A) (ModuleCat.of A (Fin r → A))

/-- If the finite free `A`-module `A'` of rank `r + 1` is an algebra of finite type over `R`, so is
`A`. -/
private theorem finiteType_of_linearEquiv_fin_succ {R A A' : Type u} [CommRing R] [CommRing A]
    [CommRing A'] [Algebra R A] [Algebra A A'] [Algebra R A'] [IsScalarTower R A A']
    [Algebra.PseudoCoherent R A'] {r : ℕ} (b : A' ≃ₗ[A] (Fin (r + 1) → A)) :
    Algebra.FiniteType R A := by
  have : Module.Free A A' := Module.Free.of_equiv b.symm
  have : Module.FinitePresentation A A' := Module.FinitePresentation.of_equiv b.symm
  have hafp : Algebra.FinitePresentation A A' := inferInstance
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Algebra.FiniteType.of_surjective (Algebra.ofId R A)
      fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  · have : Nontrivial A' := b.toEquiv.nontrivial
    have hc : ((algebraMap A A').comp (algebraMap R A)).FiniteType := by
      rw [← IsScalarTower.algebraMap_eq R A A']
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    exact RingHom.finiteType_algebraMap.mp
      (RingHom.finiteType_of_comp_of_faithfullyFlat_of_finitePresentation hc
        (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
        (RingHom.finitePresentation_algebraMap.mpr hafp))

/-- Let `A'` be an `A`-algebra that is free of rank `r + 1` as a module. If `A'` is pseudo-coherent
over `R`, so is `A`. -/
theorem _root_.Algebra.PseudoCoherent.of_linearEquiv_fin_succ
    {R A A' : Type u} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra A A'] [Algebra R A'] [IsScalarTower R A A']
    [h : Algebra.PseudoCoherent R A'] {r : ℕ} (b : A' ≃ₗ[A] (Fin (r + 1) → A)) :
    Algebra.PseudoCoherent R A := by
  have hmfp : Module.FinitePresentation A A' := Module.FinitePresentation.of_equiv b.symm
  have hfin : Module.Finite A A' := inferInstance
  have hft : Algebra.FiniteType R A := finiteType_of_linearEquiv_fin_succ b
  obtain ⟨_, hrel⟩ :=
    Algebra.pseudoCoherent_iff_exists_isModuleRelativelyPseudoCoherent.mp h
  refine Algebra.pseudoCoherent_iff_isModuleRelativelyPseudoCoherent.mpr ?_
  have hbip : IsRelativelyPseudoCoherent (R := R)
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⊞
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
          (ModuleCat.of A (Fin r → A))) := fun m ↦
    PseudoCoherence.IsRelativelyPseudoCoherentFrom.of_iso (singleRestrictScalarsBiprodIso b) m
      ((isRelativelyPseudoCoherentFrom_and_isRelativelyPseudoCoherent_iff_restrictScalars
        (R := R) (A := A) (B := A')
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A') 0).obj (ModuleCat.of A' A'))
        0).2.mp hrel m)
  exact (isRelativelyPseudoCoherentFrom_and_isRelativelyPseudoCoherent_of_biproduct
    (R := R) _ _ 0).2 hbip |>.1

/-- Let `A'` be an `A`-algebra that is finite free as a module, and not zero. If `A'` is
pseudo-coherent over `R`, so is `A`. -/
theorem _root_.Algebra.PseudoCoherent.of_finite_free
    {R A : Type u} (A' : Type u) [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra A A'] [Algebra R A'] [IsScalarTower R A A']
    [Module.Free A A'] [Module.Finite A A'] [Nontrivial A']
    [Algebra.PseudoCoherent R A'] : Algebra.PseudoCoherent R A := by
  classical
  let b : Module.Basis (Module.Free.ChooseBasisIndex A A') A A' := Module.Free.chooseBasis A A'
  have : Nonempty (Module.Free.ChooseBasisIndex A A') := b.index_nonempty
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := Module.Free.ChooseBasisIndex A A'))
  exact Algebra.PseudoCoherent.of_linearEquiv_fin_succ
    (b.reindex (Fintype.equivFinOfCardEq hr)).equivFun

/-- Let `A'` be an `A`-algebra that is finite free and faithfully flat as a module. If `A'` is
pseudo-coherent over `R`, so is `A`. -/
theorem _root_.Algebra.PseudoCoherent.of_finite_free_faithfullyFlat
    {R A : Type u} (A' : Type u) [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra A A'] [Algebra R A'] [IsScalarTower R A A']
    [Module.Free A A'] [Module.Finite A A'] [Module.FaithfullyFlat A A']
    [Algebra.PseudoCoherent R A'] : Algebra.PseudoCoherent R A := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have : Subsingleton A' := Module.subsingleton A A'
    exact Algebra.PseudoCoherent.of_linearEquiv_fin_succ (A' := A') (r := 0)
      (LinearEquiv.ofSubsingleton A' (Fin 1 → A))
  · have : Nontrivial A' := by
      rcases subsingleton_or_nontrivial A' with _ | hn
      · obtain ⟨m, hm⟩ := Ideal.exists_maximal A
        exact absurd (le_antisymm le_top fun x _ ↦ by
            rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
          (Module.FaithfullyFlat.submodule_ne_top (R := A) (M := A') hm)
      · exact hn
    exact Algebra.PseudoCoherent.of_finite_free A'

end DCAG.PseudoCoherent
