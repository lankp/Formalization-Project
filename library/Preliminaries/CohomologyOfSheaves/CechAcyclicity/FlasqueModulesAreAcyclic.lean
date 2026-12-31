/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/FlasqueModulesAreAcyclic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Topology.Sheaves.Flasque
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import Preliminaries.Tags.StacksAttribute
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Flasque sheaves of modules are acyclic

A flasque sheaf of modules on a ringed space is acyclic for the sections functor on every
open subset, including the whole space.

## Main results

* `rightAcyclic_evaluation_of_isFlasque`: a flasque sheaf of modules is right acyclic for
  evaluation on any open subset.

## References

* [Stacks Project, Tag 09SY](https://stacks.math.columbia.edu/tag/09SY)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u w w'

noncomputable section

namespace DCAG.Cohomology.FlasqueAcyclic

variable {X : Type u} [TopologicalSpace X]
variable (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

variable (F : SheafOfModules R) (U : Opens X)

/-- In a short exact sequence of sheaves of modules with flasque first two terms the third term is
flasque, and the sections over every open form a short exact sequence. -/
private lemma isFlasque_and_shortExact_map_evaluation {S : ShortComplex (SheafOfModules.{u} R)}
    (hS : S.ShortExact)
    (h₁ : TopCat.Presheaf.IsFlasque (X := TopCat.of X) ((SheafOfModules.toSheaf R).obj S.X₁).obj)
    (h₂ : TopCat.Presheaf.IsFlasque (X := TopCat.of X) ((SheafOfModules.toSheaf R).obj S.X₂).obj) :
    TopCat.Presheaf.IsFlasque (X := TopCat.of X) ((SheafOfModules.toSheaf R).obj S.X₃).obj ∧
      (S.map (SheafOfModules.evaluation R (op U))).ShortExact := by
  let T : SheafOfModules R ⥤ Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
    SheafOfModules.toSheaf R
  have : T.PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  let Ttop : SheafOfModules R ⥤ TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := T
  have : Ttop.PreservesZeroMorphisms := show T.PreservesZeroMorphisms from inferInstance
  have : Limits.PreservesFiniteLimits Ttop :=
    show Limits.PreservesFiniteLimits T from inferInstance
  have : Limits.PreservesFiniteColimits Ttop :=
    show Limits.PreservesFiniteColimits T from inferInstance
  let S' := S.map Ttop
  have hS' : S'.ShortExact := hS.map_of_exact Ttop
  let : S'.X₁.IsFlasque := h₁
  let : S'.X₂.IsFlasque := h₂
  have hMap := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono
    (SheafOfModules.evaluation R (op U))).mp inferInstance S hS
  refine ⟨(TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hS' : S'.X₃.IsFlasque),
    { exact := hMap.1, mono_f := hMap.2, epi_g := ?_ }⟩
  apply (ModuleCat.epi_iff_surjective _).2
  change Function.Surjective (S'.g.1.app (op U))
  exact (AddCommGrpCat.epi_iff_surjective _).1
    (TopCat.Sheaf.IsFlasque.epi_of_shortExact (U := U) hS')

variable [HasDerivedCategory.{w} (SheafOfModules R)]
variable [HasDerivedCategory.{w'} (ModuleCat (R.obj.obj (op U)))]
variable [((SheafOfModules.evaluation R (op U)).mapHomotopyCategoryPlus ⋙
    DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (SheafOfModules R))]

/-- **Stacks 09SY.** A flasque sheaf of modules is acyclic for the derived sections functor
on every open subset. Taking `U = ⊤` gives acyclicity for global sections. -/
@[stacks 09SY, sga "4 V 4.6" "special case"]
public lemma rightAcyclic_evaluation_of_isFlasque
    (hF : TopCat.Presheaf.IsFlasque (X := TopCat.of X)
      ((SheafOfModules.toSheaf R).obj F).obj) :
    (SheafOfModules.evaluation R (op U)).rightAcyclic F := by
  let I : ObjectProperty (SheafOfModules R) := fun G ↦
    TopCat.Presheaf.IsFlasque (X := TopCat.of X)
      ((SheafOfModules.toSheaf R).obj G).obj
  have hI₁ : ∀ G : SheafOfModules R, ∃ H, ∃ (_ : I H), ∃ i : G ⟶ H, Mono i := by
    intro G
    let : IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) := inferInstance
    obtain ⟨p⟩ := EnoughInjectives.presentation G
    let := p.injective
    exact ⟨p.J, ⟨fun i ↦ (AddCommGrpCat.epi_iff_surjective _).2
      (InjectiveRestriction.injective_restriction_surjective R p.J (leOfHom i.unop))⟩,
      p.f, p.mono⟩
  exact Functor.le_rightAcyclic (SheafOfModules.evaluation R (op U)) I hI₁
    (fun _ hS h₁ h₂ ↦ isFlasque_and_shortExact_map_evaluation R U hS h₁ h₂) F hF

end DCAG.Cohomology.FlasqueAcyclic

end

end
