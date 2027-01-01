/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/PerfectDualLeftDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.RigidJointlyFaithful
public import Preliminaries.CohomologyOfSheaves.InternalHom.CompositionApplicationLawGeneral
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationCompositionLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedApplicationRightUnitLaw
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedDualEvaluationAsApplication
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectCoevaluation

/-!
# The derived dual of a perfect object is a left dual

Let `K` be a perfect object of the derived category of a ringed space `(X, O_X)` with dual
`K^∨ = RSheafHom(K, O_X)`. The coevaluation `η : O_X ⟶ K ⊗^L K^∨` and the evaluation
`ε : K^∨ ⊗^L K ⟶ O_X` make `K^∨` a left dual of `K`. The first triangle identity follows from the
unit law of the evaluation and the evaluation of a composite. The second follows from the first,
since `ε` detects the identity of `K^∨`.

## Main definitions

* `DCAG.SheafOfModules.exactPairingDerivedDual`: the exact pairing of `K` and `K^∨`.

## Main results

* `DCAG.SheafOfModules.derivedDualCoevaluation_triangle`: the first triangle identity.

## References

* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 0A8V](https://stacks.math.columbia.edu/tag/0A8V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

/-- The composition morphism with middle object `O_X` is compatible with the evaluations
`RSheafHom(K, K) ⊗^L K ⟶ K` and `K^∨ ⊗^L K ⟶ O_X`. -/
theorem derivedSheafHomComposition_structureSheaf_whiskerRight_comp_derivedSheafHomCounit
    (K : DerivedCategory (StructureSheafModules Rc)) :
    (letI := derivedMonoidalStructure Rc
    derivedSheafHomComposition Rc K
          (RingedSite.derivedStructureSheaf (ringedSite Rc)) K ▷ K ≫
        derivedSheafHomCounit Rc K K =
      (α_ (((derivedSheafHom Rc).obj
            (op (RingedSite.derivedStructureSheaf (ringedSite Rc)))).obj K)
          (derivedDual Rc K) K).hom ≫
        (((derivedSheafHom Rc).obj
            (op (RingedSite.derivedStructureSheaf (ringedSite Rc)))).obj K ◁
          derivedDualEvaluation Rc K) ≫
          derivedSheafHomCounit Rc
            (RingedSite.derivedStructureSheaf (ringedSite Rc)) K) := by
  have h := derivedSheafHomComposition_whiskerRight_comp_derivedSheafHomCounit Rc K
    (RingedSite.derivedStructureSheaf (ringedSite Rc)) K
  rw [derivedSheafHomCounit_structureSheaf_eq_derivedDualEvaluation] at h
  exact h

variable (K : DerivedCategory (StructureSheafModules Rc))

/-- The canonical morphism `K ⊗^L K^∨ ⟶ RSheafHom(K, K)` is compatible with the evaluations. -/
theorem derivedTensorDualToSheafHom_whiskerRight_comp_derivedSheafHomCounit :
    (letI := derivedMonoidalStructure Rc
    derivedTensorDualToSheafHom Rc K K ▷ K ≫ derivedSheafHomCounit Rc K K =
      (α_ K (derivedDual Rc K) K).hom ≫ (K ◁ derivedDualEvaluation Rc K) ≫ (ρ_ K).hom) := by
  let := derivedMonoidalStructure Rc
  rw [derivedTensorDualToSheafHom_eq_whiskerRight_composition Rc K K]
  exact DCAG.Cohomology.DualityDescent.paste_composition_unit _ _ _ _ _
    (derivedSheafHomComposition_structureSheaf_whiskerRight_comp_derivedSheafHomCounit Rc K)
    (derivedStructureSheafHomIso_inv_whiskerRight_comp_derivedSheafHomCounit Rc K)

/-- The morphism `O_X ⟶ RSheafHom(K, K)` of the identity corresponds to the identity. -/
private lemma derivedSheafHomGlobalSectionsEquiv_symm_derivedIdentitySection :
    RingedSite.derivedSheafHomGlobalSectionsEquiv (ringedSite Rc) K K
        ((RingedSite.derivedStructureSheafGlobalSectionsEquiv (ringedSite Rc)
          (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op K)).obj K)).symm
            (RingedSite.derivedIdentitySection (ringedSite Rc) K)) =
      𝟙 K := by
  have key : ∀ L : DerivedCategory (SheafOfModules.{u} (Tensor.ringSheaf.{u, u, u} Rc)),
      RingedSite.derivedSheafHomGlobalSectionsEquiv (ringedSite Rc) L L
          ((RingedSite.derivedStructureSheafGlobalSectionsEquiv (ringedSite Rc)
            (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op L)).obj L)).symm
              (RingedSite.derivedIdentitySection (ringedSite Rc) L)) =
        𝟙 L := fun L ↦ by
    rw [RingedSite.derivedIdentitySection_eq (ringedSite Rc) L, AddEquiv.symm_apply_apply]
    exact AddEquiv.apply_symm_apply _ _
  exact key K

/-- The first triangle identity for the coevaluation and the evaluation of a perfect object `K`. -/
theorem derivedDualCoevaluation_triangle (hK : (ringedSite Rc).IsPerfect K) :
    letI := derivedMonoidalStructure Rc
    derivedDualCoevaluation Rc K hK ▷ K ≫ (α_ K (derivedDual Rc K) K).hom ≫
        K ◁ derivedDualEvaluation Rc K = (λ_ K).hom ≫ (ρ_ K).inv := by
  let := derivedMonoidalStructure Rc
  have hunit : ∀ y : 𝟙_ (DerivedCategory (StructureSheafModules Rc)) ⟶
        ((derivedSheafHom Rc).obj (op K)).obj K,
      y ▷ K ≫ derivedSheafHomCounit Rc K K =
        (λ_ K).hom ≫ RingedSite.derivedSheafHomGlobalSectionsEquiv (ringedSite Rc) K K
          ((RingedSite.derivedStructureSheafGlobalSectionsEquiv (ringedSite Rc)
            (((RingedSite.derivedSheafHomBifunctor (ringedSite Rc)).obj (op K)).obj
              K)).symm y) := fun y ↦
    (derivedSheafHomCounit_unit_law_monoidal' Rc K K y).trans
      (whisker_eq _ (DFunLike.congr_arg _ (DFunLike.congr rfl rfl)))
  have hι : (show 𝟙_ (DerivedCategory (StructureSheafModules Rc)) ⟶
        ((derivedSheafHom Rc).obj (op K)).obj K from
      RingedSite.derivedIdentitySection (ringedSite Rc) K) ▷ K ≫
      derivedSheafHomCounit Rc K K = (λ_ K).hom := by
    rw [hunit, derivedSheafHomGlobalSectionsEquiv_symm_derivedIdentitySection,
      Category.comp_id]
  rw [Iso.eq_comp_inv]
  simp only [Category.assoc]
  rw [← derivedTensorDualToSheafHom_whiskerRight_comp_derivedSheafHomCounit Rc K,
    ← Category.assoc, ← comp_whiskerRight, derivedDualCoevaluation_comp]
  exact hι

/-- For a perfect object `K` of `D(O_X)`, the coevaluation and the evaluation form an exact pairing
of `K` and `K^∨ = RSheafHom(K, O_X)`. -/
@[stacks 0FPC, instance_reducible]
def exactPairingDerivedDual (hK : (ringedSite Rc).IsPerfect K) :
    (letI := derivedMonoidalStructure Rc
    ExactPairing K (derivedDual Rc K)) :=
  letI := derivedMonoidalStructure Rc
  ExactPairing.ofEvaluationCoevaluation (derivedDualCoevaluation Rc K hK)
    (derivedDualEvaluation Rc K) (derivedDualCoevaluation_triangle Rc K hK) fun c hc ↦
      eq_id_of_whiskerRight_comp_derivedDualEvaluation Rc K c hc

end DCAG.SheafOfModules

end
