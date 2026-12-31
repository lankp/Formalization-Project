/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoproductDisjointEtaleCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcMorphismDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# Disjoint unions of algebraic spaces and étale coverings

## Main results

* `AlgebraicGeometry.Space.isColimitCofanOfDisjointEtaleCovering`: an étale covering by
  monomorphisms with pairwise disjoint images exhibits the target as the disjoint union of the
  sources.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Two morphisms from an algebraic space without points are equal. -/
theorem hom_ext_of_isEmpty_points {P Q : AlgebraicSpaces B S hS}
    (hP : IsEmpty (points B S hS P.obj)) (a b : P ⟶ Q) : a = b := by
  let i (e : Empty) : (e.elim : AlgebraicSpaces B S hS) ⟶ P := e.elim
  have hc : IsEtaleCovering B S hS (fun e : Empty ↦ (e.elim : AlgebraicSpaces B S hS).obj)
      (fun e ↦ (i e).hom) :=
    ⟨P.property, fun e ↦ e.elim, fun e ↦ e.elim, Set.eq_univ_of_forall fun x ↦ (hP.false x).elim⟩
  exact (existsUnique_desc_of_fpqcCovering B S hS i
    (isFpqcCovering_of_isEtaleCovering B S hS _ _ hc)
    Q (fun e ↦ e.elim) (fun e ↦ e.elim)).unique (fun e ↦ e.elim) (fun e ↦ e.elim)

/-- An étale covering of an algebraic space by monomorphisms with pairwise disjoint images exhibits
it as the disjoint union of the sources. -/
def isColimitCofanOfDisjointEtaleCovering
    {I : Type v} {X : I → AlgebraicSpaces B S hS} {Y : AlgebraicSpaces B S hS}
    (f : ∀ i, X i ⟶ Y) (hm : ∀ i, Mono (f i).hom)
    (hc : IsEtaleCovering B S hS (fun i ↦ (X i).obj) (fun i ↦ (f i).hom))
    (hd : Pairwise fun i j ↦ Disjoint
      (Set.range (pointsMap B S hS (X i).obj (f i).hom))
      (Set.range (pointsMap B S hS (X j).obj (f j).hom))) :
    IsColimit (Cofan.mk Y f) := by
  have hdesc (s : Cofan X) : ∃! k : Y ⟶ s.pt, ∀ i, f i ≫ k = s.inj i := by
    refine existsUnique_desc_of_fpqcCovering B S hS f
      (isFpqcCovering_of_isEtaleCovering B S hS _ _ hc) s.pt s.inj fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      have := hm i
      exact ObjectProperty.hom_ext _ (congrArg (· ≫ (s.inj i).hom)
        ((cancel_mono (f i).hom).1 pullback.condition))
    · refine hom_ext_of_isEmpty_points B S hS ⟨fun x ↦ ?_⟩ _ _
      have hp := congrArg (fun k ↦ pointsMap B S hS (pullback (f i).hom (f j).hom) k x)
        (pullback.condition (f := (f i).hom) (g := (f j).hom))
      have e₁ := pointsMap_comp_apply B S hS (pullback.fst (f i).hom (f j).hom) (f i).hom x
      have e₂ := pointsMap_comp_apply B S hS (pullback.snd (f i).hom (f j).hom) (f j).hom x
      exact Set.disjoint_left.1 (hd hij) ⟨_, rfl⟩ ⟨_, e₂.symm.trans (hp.symm.trans e₁)⟩
  exact Cofan.IsColimit.mk _ (fun s ↦ (hdesc s).choose)
    (fun s ↦ (hdesc s).choose_spec.1) (fun s ↦ (hdesc s).choose_spec.2)

end AlgebraicGeometry.Space

end
