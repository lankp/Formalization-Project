/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ShortExactSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData

/-!
# The support of the middle term of a short exact sequence

## Main results

* `AlgebraicGeometry.Space.supportOfSheaf_middle_subset_union`: for a short exact sequence $0 \to
  E_1 \to E_2 \to E_3 \to 0$ of modules on an algebraic space, the support of $E_2$ is contained in
  the union of the supports of $E_1$ and $E_3$.

## References

* [Stacks Project, Tag 04K1](https://stacks.math.columbia.edu/tag/04K1)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 04KB](https://stacks.math.columbia.edu/tag/04KB)
* [Stacks Project, Tag 08AN](https://stacks.math.columbia.edu/tag/08AN)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u w

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- If $A$ is the equalizer of two maps from $D$ to $E$, and $A$ and $E$ have at most one element,
so has $D$. -/
private theorem subsingleton_of_isLimit_fork {A D E : Type w} (left : A ⟶ D)
    (right zero : D ⟶ E) (comm : left ≫ right = left ≫ zero)
    (hlimit : IsLimit (Fork.ofι left comm)) (hA : Subsingleton A) (hE : Subsingleton E) :
    Subsingleton D := by
  have hfac := hlimit.fac (Fork.ofι (𝟙 D) (by ext; exact hE.elim _ _) : Fork right zero) .zero
  exact ⟨fun a b ↦ (congrArg (· a) hfac).symm.trans
    ((congrArg left (hA.elim _ _)).trans (congrArg (· b) hfac))⟩

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The support of the middle term of a short exact sequence of modules on an algebraic space is
contained in the union of the supports of the outer terms. -/
theorem supportOfSheaf_middle_subset_union (X : AlgebraicSpaces B S hS)
    (E : ShortComplex (Modules.{u, u} B S hS X.1 X.2)) (hE : E.ShortExact) :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj E.X₂) ⊆
      supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj E.X₁) ∪
        supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj E.X₃) := by
  let _ : Abelian (Modules.{u, u} B S hS X.1 X.2) := SheafOfModules.instAbelian _
  intro x hx
  by_contra hnot
  simp only [Set.mem_union, not_or] at hnot
  obtain ⟨p, hp, hnon⟩ := hx
  have h1 : Subsingleton (stalkSet p (E.X₁.val.presheaf ⋙ forget AddCommGrpCat.{u})) :=
    not_not.1 fun hs ↦ hnot.1 ⟨p, hp, hs⟩
  have h3 : Subsingleton (stalkSet p (E.X₃.val.presheaf ⋙ forget AddCommGrpCat.{u})) :=
    not_not.1 fun hs ↦ hnot.2 ⟨p, hp, hs⟩
  refine hnon ?_
  have _ := preservesFiniteLimits_moduleStalkSetFunctor.{u, u} B S hS X p
  set T := moduleStalkSetFunctor.{u, u} B S hS X p
  have hcomm : E.f ≫ E.g = E.f ≫ (0 : E.X₂ ⟶ E.X₃) := by rw [E.zero]; simp
  have hfork : IsLimit (Fork.ofι (f := T.map E.g) (g := T.map (0 : E.X₂ ⟶ E.X₃))
      (ι := T.map E.f) (by simpa only [Functor.map_comp] using congrArg T.map hcomm)) :=
    isLimitForkMapOfIsLimit T hcomm hE.fIsKernel
  exact subsingleton_of_isLimit_fork _ _ _ _ hfork h1 h3

end AlgebraicGeometry.Space
