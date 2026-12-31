/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineOpensChaoticQuasicoherentEquality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineOpensChaoticPresheafBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineOpensZariskiDescent
import Preliminaries.Tags.StacksAttribute

/-!
# The right adjoint of `Rf_*` for a quasi-compact quasi-separated morphism

Let `X` be a scheme.  The quasi-coherent modules on its affine opens for the chaotic topology are
the images of those for the Zariski topology.  So `D_QCoh(𝒪_X)` is equivalent to the derived
category of modules on the affine opens with quasi-coherent cohomology, for the chaotic topology,
and has a generating family.  This gives the right adjoint of `Rf_*`.

## Main definitions

* `AlgebraicGeometry.Scheme.quasicoherentDerivedQcohCohomologyEquivalence`: the equivalence of
  `D_QCoh(𝒪_X)` with that derived category.

## Main results

* `AlgebraicGeometry.Scheme.imageOfLE_eq_isQuasicoherentOnSite_affineChaotic`: the equality of the
  two classes of modules.
* `AlgebraicGeometry.exists_generating_family_quasiCoherentDerivedCategory`: a family of objects of
  `D_QCoh(𝒪_X)` that detects zero objects and through whose sums every morphism from a member to a
  countable direct sum factors ([Stacks, Tag 0GYG]).
* `AlgebraicGeometry.isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward`: `Rf_*` has a right adjoint,
  for `f` quasi-compact and quasi-separated with quasi-compact target ([Stacks, Tag 0A9E]).

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0GZZ](https://stacks.math.columbia.edu/tag/0GZZ)
* [Stacks Project, Tag 0GYG](https://stacks.math.columbia.edu/tag/0GYG)
-/

-- `D(R)` for sheaves of modules on a small site and `D(𝒪_X)`, in the locally small models, which
-- are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.ModulesOnACategory.QuasiCoherentCohomology

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-! ### Quasi-coherent modules for the two topologies -/

/-- **A quasi-coherent module on the affine opens of a scheme for the chaotic topology is the image
of one for the Zariski topology.** -/
theorem Scheme.isQuasicoherentOnSite_le_imageOfLE_affineChaotic :
    SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O) ≤
      DCAG.Cohomology.CompareTopologies.imageOfLE
        (bot_le : (⊥ : GrothendieckTopology X.affineZariskiRingedSite.C) ≤
          X.affineZariskiRingedSite.J)
        (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)
        (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)) := by
  intro N hN
  have hcan := (DCAG.SheafOfModules.isQuasicoherent_iff_canonicalMap_isIso
    X.affineChaoticRingedSite N rfl).1 hN
  have hM : ∀ {A B : (X.affineOpens)ᵒᵖ} (k : A ⟶ B),
      IsIso (DCAG.PresheafOfModules.restrictionBaseChange
        (R := X.affineOpensToOpens.op ⋙ X.presheaf) N.val k) :=
    fun {_ _} k ↦ hcan k.unop
  refine ⟨⟨N.val, X.isSheaf_affineOpensTopology_of_cartesian N.val hM⟩, ?_, ⟨Iso.refl _⟩⟩
  exact DCAG.SheafOfModules.isQuasicoherentOnSite_of_canonicalMap_isIso
    X.affineZariskiRingedSite _ (fun {_ _} f ↦ hcan f)

/-- **The images of the quasi-coherent modules on the affine opens of a scheme for the Zariski
topology are the quasi-coherent modules for the chaotic topology.**  See also [Stacks, Tag 0GZZ]. -/
theorem Scheme.imageOfLE_eq_isQuasicoherentOnSite_affineChaotic :
    DCAG.Cohomology.CompareTopologies.imageOfLE
        (bot_le : (⊥ : GrothendieckTopology X.affineZariskiRingedSite.C) ≤
          X.affineZariskiRingedSite.J)
        (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)
        (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)) =
      SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf X.affineChaoticRingedSite.O) :=
  le_antisymm X.imageOfLE_le_isQuasicoherentOnSite_affineChaotic
    X.isQuasicoherentOnSite_le_imageOfLE_affineChaotic

/-! ### The equivalence with the modules for the chaotic topology -/

/-- The derived category cut out by the images of the quasi-coherent modules for the Zariski
topology is the derived category of presheaves of modules with quasi-coherent cohomology. -/
def Scheme.imageOfLEQcohCohomologyEquivalence :
    (DerivedCategoryB.derivedCategoryB
        (DCAG.Cohomology.CompareTopologies.imageOfLE
          (bot_le : (⊥ : GrothendieckTopology X.affineZariskiRingedSite.C) ≤
            X.affineZariskiRingedSite.J)
          (DCAG.SheafOfModules.Tensor.ringSheaf X.affineZariskiRingedSite.O)
          (SheafOfModules.isQuasicoherentOnSite.{u, u, u, u}
            (DCAG.SheafOfModules.Tensor.ringSheaf
              X.affineZariskiRingedSite.O)))).FullSubcategory ≌
      (qcohCohomologyProperty.{u} X.affineChaoticRingedSite).FullSubcategory :=
  X.imageOfLE_eq_isQuasicoherentOnSite_affineChaotic ▸ X.affineChaoticQcohCohomologyEquivalence

/-- **The equivalence of `D_QCoh(𝒪_X)` with the derived category of presheaves of modules on the
affine opens with quasi-coherent cohomology** ([Stacks, Tag 0GZZ], (1) and (4)). -/
def Scheme.quasicoherentDerivedQcohCohomologyEquivalence :
    DCAG.Duality.quasiCoherentDerivedCategory X ≌
      (qcohCohomologyProperty.{u} X.affineChaoticRingedSite).FullSubcategory :=
  X.quasicoherentDerivedAffineChaoticEquivalenceLocallySmall.trans
    X.imageOfLEQcohCohomologyEquivalence

/-! ### The right adjoint of the derived pushforward -/

/-- **A generating family of `D_QCoh(𝒪_X)`**, for an arbitrary scheme `X` and in the sense of
[Stacks, Tag 0GYG]: a small family `E` that detects nonzero objects and through which each morphism
from an `E i` to a countable direct sum factors. -/
theorem exists_generating_family_quasiCoherentDerivedCategory :
    ∃ (ι : Type u) (E : ι → DCAG.Duality.quasiCoherentDerivedCategory X),
      (∀ K : DCAG.Duality.quasiCoherentDerivedCategory X, ¬ IsZero K →
          ∃ (i : ι) (g : E i ⟶ K), g ≠ 0) ∧
        ∀ (K : ℕ → DCAG.Duality.quasiCoherentDerivedCategory X) (i : ι) (α : E i ⟶ ∐ K),
          ∃ (j : ℕ → ι) (β : ∀ n, E (j n) ⟶ K n) (γ : E i ⟶ ∐ fun n ↦ E (j n)),
            α = γ ≫ Limits.Sigma.map β := by
  obtain ⟨ι, E, hE, hE'⟩ := exists_generating_family_qcohCohomology_affineChaotic X
  obtain ⟨h1, h2⟩ := CategoryTheory.exists_generating_family_of_equivalence
    X.quasicoherentDerivedQcohCohomologyEquivalence.symm E hE hE'
  exact ⟨ι, _, h1, h2⟩

open DCAG.Duality.DerivedPushforward in
/-- **[Stacks, Tag 0A9E].**  Let `f : X ⟶ Y` be a quasi-compact quasi-separated morphism of schemes
with `Y` quasi-compact.  Then `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` has a right adjoint.  The source
takes `X` and `Y` quasi-compact and quasi-separated, which implies these hypotheses. -/
@[stacks 0A9E]
theorem isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y] :
    (DCAG.Duality.quasiCoherentDerivedPushforward f
      (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)).IsLeftAdjoint := by
  obtain ⟨ι, E, hE, hE'⟩ := exists_generating_family_quasiCoherentDerivedCategory X
  exact isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward_of_generating f E hE hE'

end AlgebraicGeometry

end
