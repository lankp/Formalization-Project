/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BoundedAffineAlgebraAntiEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FreeModuleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraMap
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecDirectImage
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Algebra sheaves with sections below the cutoff

## Main definitions

* `AlgebraicGeometry.Space.AlgebraSheaf.SectionsBelowCutoff`: the sections over every étale chart
  are fewer than the cutoff of the big fppf site.

## Main results

* `AlgebraicGeometry.Space.isClosedUnderIsomorphisms_sectionsBelowCutoff`: the condition is
  invariant under isomorphisms of quasi-coherent algebras.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

@[expose] public noncomputable section

open CategoryTheory Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A sheaf of $\mathcal{O}_X$-algebras has sections below the cutoff if its ring of sections over
every étale chart of `X` has fewer elements than the cutoff of the big fppf site. -/
abbrev AlgebraSheaf.SectionsBelowCutoff {X : AlgebraicSpaces B S hS}
    (A : AlgebraSheaf.{u, u} B S hS X.1 X.2) : Prop :=
  ∀ V : SmallEtale B S hS X.1, #(A.right.obj.obj (op V)) < B.cutoff

/-- Isomorphic quasi-coherent algebras have equally many sections over every étale chart. -/
theorem mk_sections_eq_of_iso {X : AlgebraicSpaces B S hS}
    {A C : QuasicoherentAlgebra B S hS X} (i : A ≅ C) (V : SmallEtale B S hS X.1) :
    #(A.obj.right.obj.obj (op V)) = #(C.obj.right.obj.obj (op V)) :=
  mk_congr ((forget CommRingCat.{u}).mapIso
    ((quasicoherentAlgebraInclusion B S hS X ⋙
        AlgebraSheaf.forget (B := B) (S := S) (hS := hS) (F := X.1) (hF := X.2) ⋙
        sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)).mapIso i)).toEquiv

/-- Having sections below the cutoff is invariant under isomorphisms of quasi-coherent algebras. -/
instance isClosedUnderIsomorphisms_sectionsBelowCutoff (X : AlgebraicSpaces B S hS) :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun A : QuasicoherentAlgebra B S hS X ↦
        AlgebraSheaf.SectionsBelowCutoff B S hS A.obj) where
  of_iso i hA V := (mk_sections_eq_of_iso B S hS i V) ▸ hA V

end AlgebraicGeometry.Space

end
