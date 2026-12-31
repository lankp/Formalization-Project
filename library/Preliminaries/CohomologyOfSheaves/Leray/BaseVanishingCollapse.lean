/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/Leray/BaseVanishingCollapse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.CohomologyOfSheaves.LeraySectionsCollapse.Basic
public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
public import Preliminaries.DerivedCategories.AffineMorphismCohomology.AcyclicQuasiIso
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicPreservesHomology
public import Preliminaries.DerivedCategories.DerivedCategory.RightAcyclicComposition
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative

/-!
# Cohomology when the higher direct images have no higher cohomology

Let `f : X ⟶ Y` be a morphism of ringed spaces and `F` a sheaf of `𝒪_X`-modules with
`H^p(Y, R^q f_* F) = 0` for all `p > 0` and all `q`. Then the canonical map
`H^q(X, F) ⟶ Γ(Y, R^q f_* F)` is an isomorphism for all `q` ([Stacks, Tag 01F4], part (2)).

## Main definitions

* `DCAG.Cohomology.LerayModules.cohomologyToSectionsHigherDirectImage`: the canonical map, for every
  `F`.

## Main results

* `DCAG.Cohomology.LerayModules.isIso_cohomologyToSectionsHigherDirectImage_of_vanishing`: the
  statement above.
* `DCAG.Cohomology.LerayModules.nonempty_cohomology_iso_higherDirectImage_of_vanishing`: the
  existence of an isomorphism `H^q(X, F) ≅ H^0(Y, R^q f_* F)`.

## References

* [Stacks Project, Tag 01F4](https://stacks.math.columbia.edu/tag/01F4)
* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
* [Stacks Project, Tag 015D](https://stacks.math.columbia.edu/tag/015D)
* [Stacks Project, Tag 015C](https://stacks.math.columbia.edu/tag/015C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction

universe v v' u u'

namespace DCAG.Cohomology.LerayModules

attribute [local instance] HasDerivedCategory.standard

-- Otherwise instance search tries to prove that the terms of an unknown complex are injective.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### Reading the vanishing hypothesis as acyclicity -/

section Acyclic

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{max u v} C] [HasDerivedCategory.{max u' v'} D] [EnoughInjectives C]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]

/-- An object is right acyclic if and only if the values of Mathlib's higher right derived functors
at it are zero. -/
private lemma rightAcyclic_iff_isZero_rightDerived (A : C) :
    G.rightAcyclic A ↔ ∀ n : ℕ, 0 < n → IsZero ((G.rightDerived n).obj A) := by
  rw [DCAG.AcyclicQuasiIso.rightAcyclic_iff_isZero G A]
  refine ⟨fun h n hn ↦ (DCAG.DerivedIndexing.isZero_rightDerived_obj_iff G n A).2
    (h n (by exact_mod_cast hn)), fun h i hi ↦ ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = (n : ℤ) := ⟨i.toNat, (Int.toNat_of_nonneg hi.le).symm⟩
  exact (DCAG.DerivedIndexing.isZero_rightDerived_obj_iff G n A).1 (h n (by exact_mod_cast hi))

end Acyclic

/-! ### The collapse -/

section Collapse

attribute [local instance] DCAG.Cohomology.PushforwardAcyclic.sheafOfModules_abelian
  RingedSpaceModuleAdjunction.enoughInjectives_sheafOfModules
variable {X Y : RingedSpace.{u, u}}

/-- The direct image of the chosen injective resolution of `F`. -/
noncomputable abbrev pushforwardInjectiveResolution (f : X ⟶ Y)
    (F : SheafOfModules.{u} (structureSheafRing X)) :
    CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℕ :=
  ((modulePushforward f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (injectiveResolution F).cocomplex

/-- The canonical map `H^q(X, F) ⟶ Γ(Y, R^q f_* F)`: for an injective resolution `I` of `F`, the map
from the cohomology of `Γ(Y, f_* I)` to the sections of the cohomology of `f_* I`. -/
noncomputable def cohomologyToSectionsHigherDirectImage (f : X ⟶ Y)
    (F : SheafOfModules.{u} (structureSheafRing X)) (q : ℕ) :
    Hgroup (structureSheafRing X) ⊤ q F ⟶
      (secF (structureSheafRing Y) (⊤ : Opens Y.carrier)).obj
        (((modulePushforward f).rightDerived q).obj F) :=
  ((injectiveResolution F).isoRightDerivedObj
        (secF (structureSheafRing X) (⊤ : Opens X.carrier)) q).hom ≫
    RightDerivedCoEdge.homologyFunctorToMapHomology
        (secF (structureSheafRing Y) (⊤ : Opens Y.carrier)) (pushforwardInjectiveResolution f F) q ≫
      ((secF (structureSheafRing Y) (⊤ : Opens Y.carrier)).mapIso
        ((injectiveResolution F).isoRightDerivedObj (modulePushforward f) q).symm).hom

/-- Let `H^p(Y, R^q f_* F) = 0` for all `p > 0` and all `q`. Then the canonical map
`H^q(X, F) ⟶ Γ(Y, R^q f_* F)` is an isomorphism for all `q` ([Stacks, Tag 01F4], part (2)). -/
@[stacks 01F4 "part (2)"]
theorem isIso_cohomologyToSectionsHigherDirectImage_of_vanishing
    (f : X ⟶ Y) (F : SheafOfModules.{u} (structureSheafRing X))
    (hvan : ∀ (p q : ℕ), 0 < p →
      IsZero (Hgroup (structureSheafRing Y) ⊤ p (((modulePushforward f).rightDerived q).obj F)))
    (q : ℕ) :
    IsIso (cohomologyToSectionsHigherDirectImage f F q) := by
  have hX : ∀ n, DCAG.RightDerivedComp.acyclic
      (secF (structureSheafRing Y) (⊤ : Opens Y.carrier))
      ((pushforwardInjectiveResolution f F).X n) := fun n ↦
    (rightAcyclic_iff_isZero_rightDerived _ _).1
      (DCAG.LeraySections.rightAcyclic_secF_modulePushforward_obj f ⊤
        ((injectiveResolution F).cocomplex.X n) inferInstance)
  have hH : ∀ n, DCAG.RightDerivedComp.acyclic
      (secF (structureSheafRing Y) (⊤ : Opens Y.carrier))
      ((pushforwardInjectiveResolution f F).homology n) := fun n ↦
    RightDerivedCoEdge.acyclic_of_iso _
      ((injectiveResolution F).isoRightDerivedObj (modulePushforward f) n)
      fun p hp ↦ hvan p n hp
  have hmid' : IsIso (RightDerivedCoEdge.homologyFunctorToMapHomology
      (secF (structureSheafRing Y) (⊤ : Opens Y.carrier)) (pushforwardInjectiveResolution f F)
      q) :=
    RightDerivedCoEdge.isIso_homologyToMapHomology_of_acyclic _ _ hX hH q
  -- `Γ(X, -)` is `f_* ⋙ Γ(Y, -)` only after unfolding, so the instance is given by hand.
  unfold cohomologyToSectionsHigherDirectImage
  exact IsIso.comp_isIso' (Iso.isIso_hom _) (IsIso.comp_isIso' hmid' (Iso.isIso_hom _))

/-- Let `H^p(Y, R^q f_* F) = 0` for all `p > 0` and all `q`. Then `H^q(X, F)` and
`H^0(Y, R^q f_* F)` are isomorphic for all `q`. -/
theorem nonempty_cohomology_iso_higherDirectImage_of_vanishing
    (f : X ⟶ Y) (F : SheafOfModules.{u} (structureSheafRing X))
    (hvan : ∀ (p q : ℕ), 0 < p →
      IsZero (Hgroup (structureSheafRing Y) ⊤ p (((modulePushforward f).rightDerived q).obj F)))
    (q : ℕ) :
    Nonempty (Hgroup (structureSheafRing X) ⊤ q F ≅
      Hgroup (structureSheafRing Y) ⊤ 0 (((modulePushforward f).rightDerived q).obj F)) :=
  have := isIso_cohomologyToSectionsHigherDirectImage_of_vanishing f F hvan q
  ⟨asIso (cohomologyToSectionsHigherDirectImage f F q) ≪≫
    ((secF (structureSheafRing Y) (⊤ : Opens Y.carrier)).rightDerivedZeroIsoSelf.app _).symm⟩

end Collapse

end DCAG.Cohomology.LerayModules

end
