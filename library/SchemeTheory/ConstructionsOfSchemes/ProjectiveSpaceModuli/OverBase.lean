/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceModuli/OverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceModuli.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Morphism
import Preliminaries.Tags.StacksAttribute

/-!
# The morphism `φ_{(L, (s₀, …, sₙ))}` to `ℙⁿ_S` and its characterisation

Let `S` be a scheme and `Y` a scheme over `S`, let `L` be an invertible `𝒪_Y`-module and let
`s₀, …, sₙ` be global sections of `L` generating it. Section 27.13 of the Stacks project
(Tag 01ND) writes

`φ_{(L, (s₀, …, sₙ))} : Y ⟶ ℙⁿ_S`

for the morphism over `S` combining the morphism `Y ⟶ ℙⁿ_ℤ` attached to the pair by Tag 01NE with
the structure morphism `Y ⟶ S`, and characterises it as the unique `S`-morphism such that
`L ≅ φ^* 𝒪_{ℙⁿ_S}(1)` and `sᵢ = φ^* Tᵢ`.

The morphism is `DCAG.ProjectiveFromSections.toProjectiveSpaceOver`. This file proves the
characterisation.

## Main definitions

* `DCAG.ProjectiveSpaceModuli.projectiveSpaceCoordSection`: the homogeneous coordinate `Tᵢ` as
  a global section of `𝒪_{ℙⁿ_S}(1)`.
* `DCAG.ProjectiveSpaceModuli.universalTupleOver`: the pair `(𝒪_{ℙⁿ_S}(1), (T₀, …, Tₙ))` on
  `ℙⁿ_S`.

## Implementation notes

`ℙⁿ_S` is the fibre product `S ×_ℤ ℙⁿ_ℤ` (`AlgebraicGeometry.projectiveSpaceOver`, Tag 01NF), and
`𝒪_{ℙⁿ_S}(1)` is the pullback of `𝒪(1)` on `ℙⁿ_ℤ` along the projection
(`DCAG.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf`); the coordinate `Tᵢ` on `ℙⁿ_S`
is the pullback of the degree-one section `ψ(Tᵢ)` of `𝒪(1)` on `ℙⁿ_ℤ` (Tag 01NR). Under the
identification of `ℙⁿ_S` with the relative Proj of `𝒪_S[T₀, …, Tₙ]` of Tag 01O3, which is
compatible with the twisting sheaves, these are the sheaf and the sections the source refers to.

The proof reduces to the integral model: a morphism to the fibre product is determined by its two
projections, the pair pulled back along `g` is the tautological pair of `g` followed by the
projection (`DCAG.ProjectiveSpaceModuli.pointsOfHom_comp`), and the bijection of Tag 01NE
(`DCAG.ProjectiveSpaceModuli.pointsEquiv`) sends the class of `(L, s)` back to the glued morphism
`DCAG.ProjectiveFromSections.toProjectiveSpaceAtUniverse`, which it pins on every chart.

## References

* [Stacks Project, Tag 01ND](https://stacks.math.columbia.edu/tag/01ND)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AmpleProjectiveImmersion DCAG.ProjectiveFromSections DCAG.TwistPullbackPinned

universe u

namespace DCAG.ProjectiveSpaceModuli

/-- **The homogeneous coordinate `Tᵢ` as a global section of `𝒪_{ℙⁿ_S}(1)`**: the pullback along
`ℙⁿ_S ⟶ ℙⁿ_ℤ` of the degree-one section `Tᵢ` of `𝒪(1)` on the integral model. -/
def projectiveSpaceCoordSection (n : ℕ) (S : Scheme.{u}) (i : Fin (n + 1)) :
    Γ(projectiveSpaceTwistingSheaf n S, ⊤) :=
  pullbackCoordSection.{u} (projectiveSpaceOver.toIntegralAtUniverse n S) i

/-- **The pair `(𝒪_{ℙⁿ_S}(1), (T₀, …, Tₙ))` on `ℙⁿ_S`**: the tautological pair of the projection
`ℙⁿ_S ⟶ ℙⁿ_ℤ`. -/
def universalTupleOver (n : ℕ) (S : Scheme.{u}) : GeneratingTuple (projectiveSpaceOver n S) n :=
  tautological (projectiveSpaceOver.toIntegralAtUniverse n S)

variable {X S : Scheme.{u}} {n : ℕ}

/-- The pair `(L, (s₀, …, sₙ))` as a `DCAG.ProjectiveSpaceModuli.GeneratingTuple`. -/
abbrev GeneratingTuple.mk' (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]
    (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s) : GeneratingTuple X n :=
  ⟨L, inferInstance, s, hs⟩

variable {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L]
  (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)

/-- The morphism `X ⟶ ℙⁿ_ℤ` classifying `(L, (s₀, …, sₙ))` under the bijection of Tag 01NE is the
glued morphism `DCAG.ProjectiveFromSections.toProjectiveSpaceAtUniverse`. -/
theorem pointsEquiv_symm_mk' :
    (pointsEquiv X n).symm ⟦GeneratingTuple.mk' L s hs⟧ = toProjectiveSpaceAtUniverse s hs :=
  pointsEquiv_symm_eq fun i => ι_toProjectiveSpaceAtUniverse s hs i

end DCAG.ProjectiveSpaceModuli

end
