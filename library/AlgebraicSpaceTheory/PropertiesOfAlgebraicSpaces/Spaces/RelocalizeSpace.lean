/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelocalizeModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelocalizeModules

/-!
# Algebraic spaces under a change of the base scheme

## Main definitions

* `AlgebraicGeometry.Space.relocalizeSpace`: an algebraic space over $T$ as one over $S$, for a
  morphism of schemes $T \to S$.
* `AlgebraicGeometry.Space.relocalizeHom`: the same for morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) {T S : Scheme.{u}} (hT : B.Contains T) (hS : B.Contains S)
  (g : B.obj hT ⟶ B.obj hS)

/-- For a morphism of schemes $T \to S$ and an algebraic space $Y$ over $T$, the algebraic space
$\Lambda Y$ over $S$. -/
noncomputable abbrev relocalizeSpace (Y : AlgebraicSpaces B T hT) : AlgebraicSpaces B S hS :=
  ⟨(OverShriek.relocalizePresheafFunctor g).obj Y.1, isAlgebraicSpace_relocalize' B hT hS g Y.1 Y.2⟩

/-- For a morphism of schemes $T \to S$ and a morphism $\varphi$ of algebraic spaces over $T$, the
morphism $\Lambda\varphi$ over $S$. -/
noncomputable abbrev relocalizeHom {Y Z : AlgebraicSpaces B T hT} (φ : Y ⟶ Z) :
    relocalizeSpace B hT hS g Y ⟶ relocalizeSpace B hT hS g Z :=
  ObjectProperty.homMk ((OverShriek.relocalizePresheafFunctor g).map φ.hom)

/-- The structure morphism of an étale chart $A$ of $X$ over $S$ is $\Lambda$ of that over $T$,
under $h_A \cong \Lambda h_A$. -/
theorem relocalizeChart_hom_eq (X : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u)
    (A : CostructuredArrow yoneda X) :
    yonedaEquiv.symm (OverShriek.relocalizeChartSection g X A) =
      (OverShriek.relocalizeYonedaIso g).inv.app A.left ≫
        (OverShriek.relocalizePresheafFunctor g).map A.hom := by
  rw [OverShriek.relocalizeChart_hom, ← OverShriek.relocalizeYonedaFactorIso_hom]
  congr 1

end AlgebraicGeometry.Space
