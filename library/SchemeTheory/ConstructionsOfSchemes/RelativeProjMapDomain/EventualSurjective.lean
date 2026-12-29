/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjMapDomain/EventualSurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic
public import SchemeTheory.ConstructionsOfSchemes.Morphism.ChartPullback
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistEpi.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjBridge.GeneratedInDegreeOne
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Homomorphisms of graded algebras surjective in all large degrees

Let `S` be a scheme, let `A` and `B` be quasi-coherent graded `𝒪_S`-algebras and let
`ψ : A ⟶ B` be a homomorphism between them. Write `X = Proj_S(A)` and `Y = Proj_S(B)`, let
`U(ψ) ⊆ Y` be the open on which `ψ` induces a morphism and let `r_ψ : U(ψ) ⟶ X` be that
morphism.

This file proves Tags 07ZI and 07ZK: if `A_d → B_d` is surjective for every sufficiently large
`d`, then `U(ψ) = Y` and `r_ψ` is a closed immersion, and the comparison maps on the twists are
surjective; if moreover `A` is generated in degree one over `A_0` over every affine open of the
base, then those comparison maps are isomorphisms.

Everything is read in the charts. Over an affine open `V` of the base the two algebras have
graded rings of sections `Γ(V, A)` and `Γ(V, B)`, and `ψ` induces a homomorphism between them
which is again surjective in all large degrees, because `Γ(V, -)` is exact on quasi-coherent
modules over an affine open. The absolute statements of Tags 01N0 and 01N1 then apply to that
homomorphism, and the affine-local description of `U(ψ)` and of `r_ψ` globalizes them.

## Main definitions

Everything below lives in the namespace
`DCAG.AlgebraicGeometry.RelativeProjMapDomain`.

* `EventuallySurjectiveOnAffineSections`: the hypothesis read on sections — over every affine
  open of the base the induced maps on homogeneous sections are surjective in all sufficiently
  large degrees.

## Implementation notes

The hypothesis is stated as `∀ᶠ d : ℕ in atTop, Epi (ψ.app d)`, an epimorphism of sheaves of
modules in each large degree, which is the faithful reading of "`A_d → B_d` is surjective for
`d ≫ 0`". Its sections-level consequence needs quasi-coherence of the two pieces, which is part
of the data of a graded algebra, and is the content of
`DCAG.SectionEpiAffine.surjective_app_of_isAffineOpen`: on an affine open the global sections
functor is exact on quasi-coherent modules. There is no converse here, and none is needed: an
epimorphism of sheaves is only locally surjective, and it is the affine opens that repair this.

Assertion (3) of Tag 07ZI speaks of the maps `r_ψ^*𝒪_X(n) → 𝒪_{U(ψ)}(n)` between the twists of
the two relative projective spectra. Those maps exist —
`DCAG.AlgebraicGeometry.RelativeProjMapTwist.relativeTwistMap` — and they are glued from exactly the
comparison maps of Tag 01MY appearing below, one for each chart of the base, by
`DCAG.AlgebraicGeometry.RelativeProjMapTwist.relativeTwistMap_chart`. Assertion (3) is stated here
over
each chart of the base, which is the same content read chart by chart; the assertions about those
maps themselves are
`DCAG.AlgebraicGeometry.RelativeProjMapTwist.epi_relativeTwistMap_of_eventually_epi`
and `DCAG.AlgebraicGeometry.RelativeProjMapTwist.isIso_relativeTwistMap_of_generatedInDegreeOne`,
which
carry the chart-level statements below along the cover of `U(ψ)` by its pieces.

The parenthetical of Tag 07ZI — that the maps on twists are surjective but in general not
isomorphisms — is not proved here: its counterexample is
`DCAG.AlgebraicGeometry.Tag07ZGTwistCounterexample.exists_epi_not_isIso_relativeTwistMap`, and
the positive content of Tag 07ZK is the hypothesis under which those maps do become
isomorphisms.

## References

* [Stacks Project, Tag 07ZI](https://stacks.math.columbia.edu/tag/07ZI)
* [Stacks Project, Tag 07ZK](https://stacks.math.columbia.edu/tag/07ZK)
* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Filter
open DCAG.AlgebraicGeometry.ProjShared
open DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.RelativeProjMapDomain

universe u

variable {S : Scheme.{u}} {A B : SheafGradedAlgebra S}

/-! ### The hypothesis on sections -/

/-- **The hypothesis of Tag 07ZI, read on sections.** Over every affine open of the base and in
all sufficiently large degrees, every homogeneous section of the target is the image of one of
the source. -/
public def EventuallySurjectiveOnAffineSections (ψ : SheafGradedAlgebraHom A B) : Prop :=
  ∀ U : S.Opens, IsAffineOpen U →
    ∀ᶠ d : ℕ in atTop, Function.Surjective (ψ.sectionPieceHom U d)

variable (ψ : SheafGradedAlgebraHom A B)

/-- Surjectivity on homogeneous sections in a single degree gives surjectivity of that graded
component of the induced homomorphism of section rings. -/
public theorem surjective_gradedAddHom_of_surjective_sectionPieceHom {U : S.Opens} {d : ℕ}
    (h : Function.Surjective (ψ.sectionPieceHom U d)) :
    Function.Surjective (GradedRingHom.gradedAddHom (ψ.sectionHom U) d) := by
  rintro ⟨_, b, rfl⟩
  obtain ⟨a, rfl⟩ := h b
  exact ⟨⟨_, A.of_mem_grading U a⟩, Subtype.ext (ψ.sectionHom_of U a)⟩

end DCAG.AlgebraicGeometry.RelativeProjMapDomain

end
