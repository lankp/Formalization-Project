/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionModulePushforwardExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardRightExact
public import Preliminaries.ModulesOnSites.Sheaf.Abelian

/-!
# The direct image along a closed immersion preserves cokernels and short exact sequences

## Main definitions

* `AlgebraicGeometry.Space.modulePushforwardCokernelIso`: for a closed immersion `i`, the
  isomorphism `coker(i_* φ) ≅ i_*(coker φ)`.

## Main results

* `AlgebraicGeometry.Space.shortExact_map_modulePushforward_of_isClosedImmersion`: the direct image
  along a closed immersion preserves short exact sequences.

## References

* [Stacks Project, Tag 04BD](https://stacks.math.columbia.edu/tag/04BD)
* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Z : AlgebraicSpaces B S hS}

/-- For a closed immersion `i : Z ⟶ X` and a morphism `φ` of `𝒪_Z`-modules, the map
`coker(i_* φ) ⟶ i_*(coker φ)` is an isomorphism. -/
theorem isIso_cokernelComparison_modulePushforward_of_isClosedImmersion (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) {M N : Modules.{u, u} B S hS Z.1 Z.2} (φ : M ⟶ N) :
    IsIso (cokernelComparison (C := Modules.{u, u} B S hS Z.1 Z.2) φ
      (modulePushforward B S hS i)) := by
  have h := preservesFiniteColimits_modulePushforward_of_isClosedImmersion B S hS i hi
  have h2 : PreservesColimitsOfShape WalkingParallelPair (modulePushforward B S hS i) :=
    h.preservesFiniteColimits _
  infer_instance

/-- For a closed immersion `i : Z ⟶ X` and a morphism `φ` of `𝒪_Z`-modules, the isomorphism
`coker(i_* φ) ≅ i_*(coker φ)`. -/
def modulePushforwardCokernelIso (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    {M N : Modules.{u, u} B S hS Z.1 Z.2} (φ : M ⟶ N) :
    cokernel (C := Modules.{u, u} B S hS X.1 X.2) ((modulePushforward B S hS i).map φ) ≅
      (modulePushforward B S hS i).obj (cokernel (C := Modules.{u, u} B S hS Z.1 Z.2) φ) :=
  have := isIso_cokernelComparison_modulePushforward_of_isClosedImmersion B S hS i hi φ
  asIso (cokernelComparison (C := Modules.{u, u} B S hS Z.1 Z.2) φ (modulePushforward B S hS i))

/-- The direct image along a closed immersion maps short exact sequences of modules to short exact
sequences. -/
theorem shortExact_map_modulePushforward_of_isClosedImmersion (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom)
    (T : ShortComplex (Modules.{u, u} B S hS Z.1 Z.2)) (hT : T.ShortExact) :
    (T.map (modulePushforward B S hS i)).ShortExact := by
  have h2 : PreservesLimits (modulePushforward B S hS i) :=
    (modulePullbackAdjunction B S hS i).rightAdjoint_preservesLimits
  have h3 : PreservesFiniteLimits (modulePushforward B S hS i) := inferInstance
  have h4 := preservesFiniteColimits_modulePushforward_of_isClosedImmersion B S hS i hi
  exact hT.map_of_exact (modulePushforward B S hS i)

end AlgebraicGeometry.Space
