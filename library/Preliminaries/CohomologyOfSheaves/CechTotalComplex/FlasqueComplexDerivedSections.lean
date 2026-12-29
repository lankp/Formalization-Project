/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechTotalComplex/FlasqueComplexDerivedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.AcyclicCoveringComputesDerivedSections
import Preliminaries.Tags.StacksAttribute

/-!
# A bounded below complex of flasque modules computes its derived global sections

Let `(X, O_X)` be a ringed space and let `U : I → Opens X` be an open covering of `X`. For a
bounded below complex `K^•` of flasque `O_X`-modules the three comparison maps

`Γ(X, K^•) ⟶ Tot(Č^•(U, K^•)) ⟶ RΓ(X, K^•)`

and their composite are all isomorphisms in `D(Ab)`.

## Main definitions

No new definitions are introduced.

## Main results

* `DCAG.Cech.Flasque.isZero_rightDerived_evaluation_of_isFlasque`: the higher derived sections
  of a flasque sheaf of modules vanish over every open subset.

## Implementation notes

Each step is an instance of a known result. Flasqueness gives right acyclicity for sections over
every open subset (Tag 09SY), which through Tag 015C is the vanishing of the higher derived
sections there; that vanishing is the hypothesis of Tag 0FLH for the intersections of the
covering, and it is also what makes each term of the complex right acyclic for global sections,
so Leray's acyclicity lemma (Tag 015E) applies to the complex. The third comparison is then not
proved separately: the comparison system of Tag 08BN carries the identity saying that the Čech
augmentation followed by the Čech comparison is the unit `Γ(X, K^•) ⟶ RΓ(X, K^•)`, so two of the
three isomorphisms give the remaining one.

The ordinary-to-derived comparison is written out as the composite of its five factors, four of
which are components of natural isomorphisms; this is the same factorisation that the injective
case uses, and only the right-acyclicity input changes.

Global sections are taken on the abelian sheaf underlying a sheaf of modules, as in the total
Čech complex API; the common universe is the one that API is stated at.

## References

* [Stacks Project, Tag 0FKV](https://stacks.math.columbia.edu/tag/0FKV)
* [Stacks Project, Tag 08BN](https://stacks.math.columbia.edu/tag/08BN)
* [Stacks Project, Tag 09SY](https://stacks.math.columbia.edu/tag/09SY)
* [Stacks Project, Tag 015C](https://stacks.math.columbia.edu/tag/015C)
* [Stacks Project, Tag 015E](https://stacks.math.columbia.edu/tag/015E)
* [Stacks Project, Tag 0FLH](https://stacks.math.columbia.edu/tag/0FLH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace

universe u

namespace DCAG.Cech.Flasque

variable (X : TopCat.{u})

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000]
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- **The higher derived sections of a flasque sheaf of modules vanish over every open subset.**
A flasque sheaf is right acyclic for sections (Tag 09SY), and for a left exact functor right
acyclicity is the vanishing of all higher right derived functors (Tag 015C). -/
@[ega "0 12.1.7" "partial", sga "2 I 2.12" "special case", sga "4 V 4.6" "special case"]
theorem isZero_rightDerived_evaluation_of_isFlasque
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (V : Opens X)
    (A : SheafOfModules.{u} R)
    (hA : TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf R).obj A))
    (i : ℕ) (hi : 0 < i) :
    IsZero (((SheafOfModules.evaluation.{u} R (op V)).rightDerived i).obj A) :=
  (DCAG.Cohomology.rightAcyclic_iff_isZero_rightDerived
    (SheafOfModules.evaluation.{u} R (op V)) A).1
    (DCAG.Cohomology.FlasqueAcyclic.rightAcyclic_evaluation_of_isFlasque R A V hA) i hi

end DCAG.Cech.Flasque

end
