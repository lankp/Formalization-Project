/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/FpqcDescentKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.FpqcDescent
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.DerivedPullbackOfKFlat
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeConverse
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward

/-!
# Fpqc descent of pseudo-coherence for K-flat complexes

Let `{f_i : Y_i ⟶ X}` be an fpqc covering of schemes and `K` a K-flat complex of `𝒪_X`-modules with
quasi-coherent cohomology. If all `f_i^*K` are `m`-pseudo-coherent, then so is `K`.

## Main results

* `DCAG.Cohomology.PseudoCoherence.FpqcDescent.isPseudoCoherentComplexFrom_of_fpqc_kFlat`

## Implementation notes

The derived categories are the locally small ones of
`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`.

## References

* [Stacks Project, Tag 09UE](https://stacks.math.columbia.edu/tag/09UE)
-/

-- The locally small derived categories of modules, of sheaves of modules and of `𝒪_X`-modules.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace DCAG.Cohomology.PseudoCoherence.FpqcDescent

/-- Let `{f_i : Y_i ⟶ X}` be an fpqc covering of schemes and `K` a K-flat complex of `𝒪_X`-modules
with quasi-coherent cohomology. If every termwise pullback `f_i^*K` is `m`-pseudo-coherent, then so
is `K` ([Stacks, Tag 09UE]). -/
public theorem isPseudoCoherentComplexFrom_of_fpqc_kFlat {X : Scheme.{u}} {I : Type v}
    (Y : I → Scheme.{u}) (f : ∀ i, Y i ⟶ X)
    (hf : Presieve.ofArrows Y f ∈ Scheme.fpqcPrecoverage X)
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) ℤ)
    (hK : DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex X.toRingedSpace K)
    (hKq : ∀ i : ℤ, (K.homology i).IsQuasicoherent) (m : ℤ)
    (h : ∀ i, RingedSpace.IsPseudoCoherentComplexFrom (X := (Y i).toRingedSpace)
      (((RingedSpaceModuleAdjunction.modulePullback (f i).toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) m) :
    RingedSpace.IsPseudoCoherentComplexFrom (X := X.toRingedSpace) K m := by
  let E₀ : DCAG.Duality.quasiCoherentDerivedCategory X :=
    ⟨DerivedCategory.Q.obj K, fun i ↦ (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctorFactors _ i).app K).symm (hKq i)⟩
  exact @RingedSpace.isPseudoCoherentComplexFrom_of_iso X.toRingedSpace
    (Scheme.Modules.hasDerivedCategory X) E₀.obj m
    ((isPseudoCoherentFrom_iff_forall_fpqc Y f hf E₀ m).2 fun i ↦
      ⟨_, h i, ⟨(DCAG.Cohomology.derivedPullbackIsoPullbackOfKFlat
        (f i).toLRSHom.toShHom K hK).symm⟩⟩) K (Iso.refl E₀.obj)

end DCAG.Cohomology.PseudoCoherence.FpqcDescent
