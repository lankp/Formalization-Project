/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceModuli/OverBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceModuli.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Morphism
import Preliminaries.Tags.StacksAttribute

/-!
# The coordinates of projective space over a scheme

The projective space `ℙⁿ_S` over a scheme `S` has the invertible sheaf `𝒪(1)` with the generating
sections `T₀, …, Tₙ`, the inverse images of those of `ℙⁿ` over `ℤ`.

## Main definitions

* `DCAG.ProjectiveSpaceModuli.projectiveSpaceCoordSection`: the section `Tᵢ` of `𝒪(1)`.
* `DCAG.ProjectiveSpaceModuli.universalTupleOver`: the pair `(𝒪(1), (T₀, …, Tₙ))` on `ℙⁿ_S`.

## Main results

* `DCAG.ProjectiveSpaceModuli.pointsEquiv_symm_mk'`: the morphism to `ℙⁿ` that corresponds to a pair
  is the one glued from the ratios.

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

/-- The coordinate `Tᵢ` as a global section of `𝒪(1)` on `ℙⁿ_S`. -/
def projectiveSpaceCoordSection (n : ℕ) (S : Scheme.{u}) (i : Fin (n + 1)) :
    Γ(projectiveSpaceTwistingSheaf n S, ⊤) :=
  pullbackCoordSection.{u} (projectiveSpaceOver.toIntegralAtUniverse n S) i

/-- The pair `(𝒪(1), (T₀, …, Tₙ))` on `ℙⁿ_S`. -/
def universalTupleOver (n : ℕ) (S : Scheme.{u}) : GeneratingTuple (projectiveSpaceOver n S) n :=
  tautological (projectiveSpaceOver.toIntegralAtUniverse n S)

variable {X S : Scheme.{u}} {n : ℕ}

/-- The pair given by an invertible sheaf with generating sections. -/
abbrev GeneratingTuple.mk' (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]
    (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s) : GeneratingTuple X n :=
  ⟨L, inferInstance, s, hs⟩

variable {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L]
  (s : Fin (n + 1) → Γ(L, ⊤)) (hs : GeneratesStalks s)

/-- The morphism that corresponds to the class of `(L, (s₀, …, sₙ))` is the one glued from the
ratios `s_k / s_i`. -/
theorem pointsEquiv_symm_mk' :
    (pointsEquiv X n).symm ⟦GeneratingTuple.mk' L s hs⟧ = toProjectiveSpaceAtUniverse s hs :=
  pointsEquiv_symm_eq fun i ↦ ι_toProjectiveSpaceAtUniverse s hs i

end DCAG.ProjectiveSpaceModuli

end
