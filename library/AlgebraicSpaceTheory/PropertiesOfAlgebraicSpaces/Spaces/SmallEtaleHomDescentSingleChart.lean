/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleHomDescentSingleChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleHomDescent
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf

/-!
# Glueing morphisms of modules from one covering chart

Let `W` be an étale chart of an algebraic space `F` that covers `F`. A morphism `M|_W ⟶ N|_W` of the
restrictions of two `𝒪_F`-modules extends to a morphism `M ⟶ N` if its two restrictions to `W ×_F W`
agree, and the extension is unique.

## Main results

* `AlgebraicGeometry.Space.existsUnique_hom_of_single_chart`: the statement for charts `p, q : R ⟶
  W` through which every pair of morphisms to `W` factors.
* `AlgebraicGeometry.Space.existsUnique_hom_of_single_chart_prod`: the statement for `R = W ×_F W`.

## References

* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open DCAG (ringPresheaf)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- Let `p, q : R ⟶ W` be morphisms of étale charts through which every pair of morphisms to `W`
factors. A morphism `M|_W ⟶ N|_W` whose restrictions along `p` and `q` agree is a compatible family
for the family with one member `W`. -/
theorem isCompatible_singleton_of_relocalization_eq
    (M N : PresheafOfModules.{u} (ringPresheaf (smallEtaleStructurePresheaf B S hS F hF)))
    (W R : SmallEtale B S hS F) (p q : R ⟶ W)
    (hdom : ∀ (Z : SmallEtale B S hS F) (f g : Z ⟶ W),
      ∃ h : Z ⟶ R, h ≫ p = f ∧ h ≫ q = g)
    (α : (restrFun (smallEtaleStructurePresheaf B S hS F hF) W).obj M ⟶
      (restrFun (smallEtaleStructurePresheaf B S hS F hF) W).obj N)
    (hpq : homRestr (smallEtaleStructurePresheaf B S hS F hF) M N p α =
      homRestr (smallEtaleStructurePresheaf B S hS F hF) M N q α) :
    Presheaf.FamilyOfElementsOnObjects.IsCompatible
      (F := (internalHom (smallEtaleStructurePresheaf B S hS F hF) M N).presheaf ⋙
        CategoryTheory.forget _)
      (fun _ : Unit ↦ α) := by
  intro Z _ _ f g
  obtain ⟨h, hf, hg⟩ := hdom Z f g
  rw [internalHomForget_map_apply, internalHomForget_map_apply, ← hf, ← hg,
    homRestr_comp, homRestr_comp, hpq]

/-- Let `W` be an étale chart that covers `F`, and let `p, q : R ⟶ W` be morphisms of étale charts
through which every pair of morphisms to `W` factors. A morphism `M|_W ⟶ N|_W` whose restrictions
along `p` and `q` agree is the restriction of a unique morphism `M ⟶ N`. -/
theorem existsUnique_hom_of_single_chart
    (M N : PresheafOfModules.{u} (ringPresheaf (smallEtaleStructurePresheaf B S hS F hF)))
    (hN : Presheaf.IsSheaf (SmallEtale.topology B S hS F) N.presheaf)
    (W : SmallEtale B S hS F)
    (hW : (SmallEtale.topology B S hS F).CoversTop (fun _ : Unit ↦ W))
    (R : SmallEtale B S hS F) (p q : R ⟶ W)
    (hdom : ∀ (Z : SmallEtale B S hS F) (f g : Z ⟶ W),
      ∃ h : Z ⟶ R, h ≫ p = f ∧ h ≫ q = g)
    (α : (restrFun (smallEtaleStructurePresheaf B S hS F hF) W).obj M ⟶
      (restrFun (smallEtaleStructurePresheaf B S hS F hF) W).obj N)
    (hpq : homRestr (smallEtaleStructurePresheaf B S hS F hF) M N p α =
      homRestr (smallEtaleStructurePresheaf B S hS F hF) M N q α) :
    ∃! φ : M ⟶ N,
      (restrFun (smallEtaleStructurePresheaf B S hS F hF) W).map φ = α := by
  obtain ⟨φ, hφ, huniq⟩ :=
    existsUnique_hom_of_isCompatible (smallEtaleStructurePresheaf B S hS F hF) M N hW
      (internalHom_isSheaf_forget (smallEtaleStructurePresheaf B S hS F hF) M N hN)
      (isCompatible_singleton_of_relocalization_eq B S hS F hF M N W R p q hdom α hpq)
  exact ⟨φ, hφ (), fun ψ hψ ↦ huniq ψ fun _ ↦ hψ⟩

/-- Every pair of morphisms `Z ⟶ W` factors through the product `W ⨯ W` of étale charts. -/
theorem exists_hom_prod (W : SmallEtale B S hS F) {Z : SmallEtale B S hS F} (f g : Z ⟶ W) :
    ∃ h : Z ⟶ (W ⨯ W : SmallEtale B S hS F),
      h ≫ Limits.prod.fst = f ∧ h ≫ Limits.prod.snd = g :=
  ⟨Limits.prod.lift f g, Limits.prod.lift_fst f g, Limits.prod.lift_snd f g⟩

/-- Let `W` be an étale chart that covers `F`. A morphism `M|_W ⟶ N|_W` whose restrictions along the
two projections of `W ⨯ W` agree is the restriction of a unique morphism `M ⟶ N`. -/
theorem existsUnique_hom_of_single_chart_prod
    (M N : PresheafOfModules.{u} (ringPresheaf (smallEtaleStructurePresheaf B S hS F hF)))
    (hN : Presheaf.IsSheaf (SmallEtale.topology B S hS F) N.presheaf)
    (W : SmallEtale B S hS F)
    (hW : (SmallEtale.topology B S hS F).CoversTop (fun _ : Unit ↦ W))
    (α : (restrFun (smallEtaleStructurePresheaf B S hS F hF) W).obj M ⟶
      (restrFun (smallEtaleStructurePresheaf B S hS F hF) W).obj N)
    (hpq : homRestr (smallEtaleStructurePresheaf B S hS F hF) M N
          (Limits.prod.fst : (W ⨯ W : SmallEtale B S hS F) ⟶ W) α =
        homRestr (smallEtaleStructurePresheaf B S hS F hF) M N
          (Limits.prod.snd : (W ⨯ W : SmallEtale B S hS F) ⟶ W) α) :
    ∃! φ : M ⟶ N,
      (restrFun (smallEtaleStructurePresheaf B S hS F hF) W).map φ = α :=
  existsUnique_hom_of_single_chart B S hS F hF M N hN W hW (W ⨯ W)
    Limits.prod.fst Limits.prod.snd (fun _ f g ↦ exists_hom_prod B S hS F W f g) α hpq

end AlgebraicGeometry.Space
