/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/Etale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties

/-!
# Étale morphisms are syntomic

## Main results

* `AlgebraicGeometry.syntomic_of_etale`: an étale morphism is syntomic.
* `AlgebraicGeometry.syntomicAt_of_etaleAt`: the statement at a point.
* `AlgebraicGeometry.Scheme.etalePrecoverage_le_syntomicPrecoverage`: an étale covering is a
  syntomic covering.

## References

* [Stacks Project, Tag 02GQ](https://stacks.math.columbia.edu/tag/02GQ)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A morphism étale at a point is syntomic there. -/
lemma syntomicAt_of_etaleAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) (h : EtaleAt f x) :
    SyntomicAt f x := by
  obtain ⟨U, hU, hx, V, hV, hUV, hEtale⟩ := h
  refine ⟨⟨U, hU⟩, hx, ⟨V, hV⟩, hUV, ?_⟩
  let : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U hUV).hom.toAlgebra
  have : Algebra.Etale Γ(S, V) Γ(X, U) := hEtale
  exact Algebra.Smooth.syntomic _ _

/-- **Stacks 02GQ.** An étale morphism is syntomic. -/
@[stacks 02GQ]
lemma syntomic_of_etale {X S : Scheme.{u}} (f : X ⟶ S) [Etale f] : Syntomic f := fun x =>
  syntomicAt_of_etaleAt f x ((etale_iff_forall_etaleAt f).mp inferInstance x)

/-- An étale covering is a syntomic covering. -/
theorem Scheme.etalePrecoverage_le_syntomicPrecoverage :
    Scheme.etalePrecoverage.{u} ≤
      Scheme.precoverage (@Syntomic.{u} : MorphismProperty Scheme.{u}) :=
  Scheme.precoverage_mono fun _ _ f hf ↦
    have : Etale f := hf
    syntomic_of_etale f

end AlgebraicGeometry
