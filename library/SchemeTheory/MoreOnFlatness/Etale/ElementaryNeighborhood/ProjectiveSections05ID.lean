/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/ElementaryNeighborhood/ProjectiveSections05ID.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.EtaleMorphismsOfSchemes.ElementaryNeighborhood.FreeGlobalSections
public import SchemeTheory.MoreOnFlatness.Flat.EtaleNeighborhoodProjectiveSections

/-!
# Global functions on compatible étale neighbourhoods

## Main results

* `AlgebraicGeometry.EtaleNeighborhood.algebraFinitePresentation_globalSections`: for affine étale
  neighbourhoods $U$ of $x$ and $V$ of $f(x)$ with a morphism over a morphism $f$ locally of finite
  presentation, $Γ(U, \mathcal O_U)$ is a $Γ(V, \mathcal O_V)$-algebra of finite presentation
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace EtaleNeighborhood

variable {X S : Scheme.{u}} (f : X ⟶ S) {x : X}

/-- Let `f : X ⟶ S` be locally of finite presentation and let `U` and `V` be affine étale
neighbourhoods of `x` and `f x` with a morphism `U ⟶ V` over `f`. Then `Γ(U, ⊤)` is a
`Γ(V, ⊤)`-algebra of finite presentation. -/
theorem algebraFinitePresentation_globalSections [LocallyOfFinitePresentation f]
    (V : EtaleNeighborhood S (f x)) (U : EtaleNeighborhood X x) (h : U.scheme ⟶ V.scheme)
    (hover : h ≫ V.toBase = U.toBase ≫ f) [IsAffine U.scheme] [IsAffine V.scheme] :
    letI : Algebra Γ(V.scheme, ⊤) Γ(U.scheme, ⊤) := h.appTop.hom.toAlgebra
    Algebra.FinitePresentation Γ(V.scheme, ⊤) Γ(U.scheme, ⊤) :=
  HasRingHomProperty.appTop (@LocallyOfFinitePresentation) h
    (locallyOfFinitePresentation_of_liftBaseChange f V U h hover)

end EtaleNeighborhood

end AlgebraicGeometry

end
