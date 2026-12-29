/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BoundedAffineAlgebraAntiEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineAlgebraAntiEquivalenceObstruction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraMorphism
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasicoherentPushforwardQcqs
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecDirectImage
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The direct-image functor onto the bounded quasi-coherent algebras

Stacks 081V asserts an anti-equivalence between the algebraic spaces affine over an algebraic
space `X` and the quasi-coherent sheaves of commutative `𝒪_X`-algebras, sending `f : Y ⟶ X` to
`f_* 𝒪_Y`.  For `Y` affine over `X` the ring `f_* 𝒪_Y (V)` has fewer than `B.cutoff` elements at
every étale chart `V` of `X`, `B.cutoff` being the cardinal of the ambient big fppf site.  This
file takes as target the quasi-coherent algebras `𝒜` with fewer than `B.cutoff` sections at every
étale chart of `X`, shows that this size condition is satisfied exactly by the algebras the
direct image can produce, and reduces the anti-equivalence onto that target to statements about
the unrestricted direct-image functor.

## Main definitions

* `AlgebraicGeometry.Space.AlgebraSheaf.SectionsBelowCutoff`: the size condition
  `∀ V, #(𝒜(V)) < B.cutoff`, over the objects `V` of the small étale site of `X`.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 081W](https://stacks.math.columbia.edu/tag/081W)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
-/

@[expose] public noncomputable section

open CategoryTheory Cardinal Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The size condition and the category it cuts out -/

/-- A sheaf of `𝒪_X`-algebras has sections below the cutoff when at every étale chart `V` of `X`
the ring `𝒜(V)` has fewer than `B.cutoff` elements, `B.cutoff` being the single cardinal that
defines membership of the ambient big fppf site (`AlgebraicGeometry.BigFppfSite.Contains`). -/
abbrev AlgebraSheaf.SectionsBelowCutoff {X : AlgebraicSpaces B S hS}
    (A : AlgebraSheaf.{u, u} B S hS X.1 X.2) : Prop :=
  ∀ V : SmallEtale B S hS X.1, #(A.right.obj.obj (op V)) < B.cutoff

/-! ### The size condition is invariant, and is satisfied exactly by the direct images -/

/-- Isomorphic quasi-coherent algebras have equally many sections over every étale chart: the
isomorphism is read through the forgetful functors to the underlying sheaf of rings, to its
presheaf, to the ring of sections at the chart, and to types. -/
theorem mk_sections_eq_of_iso {X : AlgebraicSpaces B S hS}
    {A C : QuasicoherentAlgebra B S hS X} (i : A ≅ C) (V : SmallEtale B S hS X.1) :
    #(A.obj.right.obj.obj (op V)) = #(C.obj.right.obj.obj (op V)) :=
  mk_congr ((forget CommRingCat.{u}).mapIso
    ((quasicoherentAlgebraInclusion B S hS X ⋙
        AlgebraSheaf.forget (B := B) (S := S) (hS := hS) (F := X.1) (hF := X.2) ⋙
        sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)).mapIso i)).toEquiv

/-! ### The bounded form of Stacks 081V, reduced to the unrestricted functor -/

/-- The size condition is invariant under isomorphism of quasi-coherent algebras, so the bounded
algebras are a replete full subcategory. -/
instance isClosedUnderIsomorphisms_sectionsBelowCutoff (X : AlgebraicSpaces B S hS) :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun A : QuasicoherentAlgebra B S hS X =>
        AlgebraSheaf.SectionsBelowCutoff B S hS A.obj) where
  of_iso i hA V := (mk_sections_eq_of_iso B S hS i V) ▸ hA V

end AlgebraicGeometry.Space

end
