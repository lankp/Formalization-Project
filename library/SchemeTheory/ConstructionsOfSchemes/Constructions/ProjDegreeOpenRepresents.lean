/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjDegreeOpenRepresents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.ConstructionsOfSchemes.MorphismsIntoProj

/-!
# The universal invertible module on `U_d`

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring, `d` a natural number and
`U_d = ⋃_{f ∈ 𝒜 d} D₊(f) ⊆ Proj(A)`. For `d > 0`, a morphism `Y ⟶ U_d` is given by an invertible
module `L` on `Y` and a graded ring map `ψ` from `⨁ 𝒜 (nd)` to the global sections of the powers
`L^{⊗ n}`, such that the sections `ψ(f)`, `f ∈ 𝒜 d`, generate `L`. For the identity of `U_d` the
module is `𝒪_{U_d}(d)`, and `ψ` sends `f` of degree `nd` to the section `f` of `𝒪_{U_d}(d)^{⊗ n}`
([Stacks, Tag 01N9]).

## Main definitions

* `DCAG.AlgebraicGeometry.ProjDegreeOpenRepresents.universalTwist`: `𝒪_{U_d}(d)`, the invertible
  module that belongs to the identity of `U_d`.

## References

* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Equation 01N5](https://stacks.math.columbia.edu/tag/01N5)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Proj

universe u w

namespace DCAG.AlgebraicGeometry.ProjDegreeOpenRepresents

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- `𝒪_{U_d}(d)`, the invertible module that belongs to the identity of `U_d` ([Stacks, Tag 01N9]).
-/
abbrev universalTwist (d : ℕ) : (degreeOpen 𝒜 d).toScheme.Modules :=
  MorphismsIntoProj.pullbackTwist 𝒜 (𝟙 (degreeOpen 𝒜 d).toScheme) (d : ℤ)

end DCAG.AlgebraicGeometry.ProjDegreeOpenRepresents
