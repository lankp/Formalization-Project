/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPushforward/BilinearMultiplication.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushforward.Specification

/-!
# Pushforward of a graded algebra: the multiplication on local sections

Through the transposed description of local sections, the multiplication of the direct image of
a graded algebra is defined on local sections (`transposedMultiplicationAt`), shown to be
additive and linear in each argument, and assembled into a bilinear map of sheaves of modules
(`pushforwardBilinearMap`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open AlgebraicGeometry DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace DCAG.Sheaves.GradedAlgebraPushforward

universe u u' v v' w w' x x'

attribute [local instance] underlyingAdditiveSheafPreservesFiniteLimits

/-- Evaluating a composite of morphisms of sheaves of sets on a section. -/
lemma sheaf_comp_apply
    {C : Type u} [Category.{v, u} C] {J : GrothendieckTopology C}
    {M N P : Sheaf J (Type w)} (first : M ⟶ N) (second : N ⟶ P)
    (U : Cᵒᵖ) (element : M.obj.obj U) :
    (first ≫ second).hom.app U element = second.hom.app U (first.hom.app U element) := rfl

/-- The first component of `prod.lift` of morphisms of sheaves of sets, on a section. -/
lemma sheaf_lift_fst_apply
    {C : Type u} [Category.{v, u} C] {J : GrothendieckTopology C}
    {M N P : Sheaf J (Type w)} (left : M ⟶ N) (right : M ⟶ P)
    (U : Cᵒᵖ) (element : M.obj.obj U) :
    (prod.fst : N ⨯ P ⟶ N).hom.app U ((prod.lift left right).hom.app U element) =
      left.hom.app U element :=
  congrArg (fun morphism => morphism.hom.app U element) (prod.lift_fst left right)

/-- The second component of `prod.lift` of morphisms of sheaves of sets, on a section. -/
lemma sheaf_lift_snd_apply
    {C : Type u} [Category.{v, u} C] {J : GrothendieckTopology C}
    {M N P : Sheaf J (Type w)} (left : M ⟶ N) (right : M ⟶ P)
    (U : Cᵒᵖ) (element : M.obj.obj U) :
    (prod.snd : N ⨯ P ⟶ P).hom.app U ((prod.lift left right).hom.app U element) =
      right.hom.app U element :=
  congrArg (fun morphism => morphism.hom.app U element) (prod.lift_snd left right)

/-- The first component of `prod.map` of morphisms of sheaves of sets, on a section. -/
lemma prodMap_fst_apply
    {C : Type u} [Category.{v, u} C] {J : GrothendieckTopology C}
    {M N P Q : Sheaf J (Type w)} (leftMap : M ⟶ P) (rightMap : N ⟶ Q)
    (U : Cᵒᵖ) (element : (M ⨯ N).obj.obj U) :
    (prod.fst : P ⨯ Q ⟶ P).hom.app U ((prod.map leftMap rightMap).hom.app U element) =
      leftMap.hom.app U ((prod.fst : M ⨯ N ⟶ M).hom.app U element) := by
  have factored := congrArg (fun morphism => morphism.hom.app U element)
    (prod.map_fst leftMap rightMap)
  simpa only [sheaf_comp_apply] using factored

/-- The second component of `prod.map` of morphisms of sheaves of sets, on a section. -/
lemma prodMap_snd_apply
    {C : Type u} [Category.{v, u} C] {J : GrothendieckTopology C}
    {M N P Q : Sheaf J (Type w)} (leftMap : M ⟶ P) (rightMap : N ⟶ Q)
    (U : Cᵒᵖ) (element : (M ⨯ N).obj.obj U) :
    (prod.snd : P ⨯ Q ⟶ Q).hom.app U ((prod.map leftMap rightMap).hom.app U element) =
      rightMap.hom.app U ((prod.snd : M ⨯ N ⟶ N).hom.app U element) := by
  have factored := congrArg (fun morphism => morphism.hom.app U element)
    (prod.map_snd leftMap rightMap)
  simpa only [sheaf_comp_apply] using factored

end DCAG.Sheaves.GradedAlgebraPushforward
