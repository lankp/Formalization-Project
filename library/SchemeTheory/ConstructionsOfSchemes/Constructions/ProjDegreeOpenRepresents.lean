/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjDegreeOpenRepresents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjUniversal

/-!
# `U_d` represents the functor of triples, and its universal family

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring, `X = Proj(A)`, let `d ≥ 1` and let
`U_d = ⋃_{f ∈ 𝒜 d} D₊(f) ⊆ X` be the open of Equation 27.12.0.1. Section 27.12 attaches to a
scheme `Y` the set `F_d(Y)` of strict equivalence classes of triples `(d, L, ψ)` — an invertible
`𝒪_Y`-module `L` together with a graded ring map `ψ : A^{(d)} ⟶ Γ_*(Y, L)` whose degree-`d` part
generates `L` — and [Stacks, Tag 01N9] states that `U_d` represents `F_d`, with
`(d, 𝒪_{U_d}(d), ψ^d)` the universal family. Its proof is the one sentence *"this is a
reformulation of Lemma 27.12.1"*, i.e. of [Stacks, Tag 01N8].

This file carries out that reformulation and puts the universal family on `U_d`.

* **Representability.** Unwinding "`U_d` represents `F_d` with universal family
  `(d, 𝒪_{U_d}(d), ψ^d)`" gives: for every scheme `Y` and every triple `(L, ψ)` over `Y` there is
  **one and only one** morphism `φ : Y ⟶ U_d` whose pullback of the universal family is strictly
  equivalent to `(L, ψ)` — that is, for which *some* isomorphism
  `α : φ⁎𝒪_{U_d}(d) ≅ L` identifies `ψ^d_φ` with `ψ`. Surjectivity of
  `Mor(Y, U_d) → F_d(Y)` is the existence of `φ`, injectivity is its uniqueness. [Stacks, Tag
  01N8] gives the unique *pair* `(φ, α)`; the morphism alone is then unique because a pair is
  determined by its first component together with the compatibility.
* **The universal family.** `𝒪_{U_d}(d)` is an invertible `𝒪_{U_d}`-module and the degree-one
  values `ψ^d(f)`, `f ∈ 𝒜 d`, generate it: their nonvanishing opens cover `U_d`. So
  `(d, 𝒪_{U_d}(d), ψ^d)` is a family of the kind `F_d` classifies, which is what makes the
  statement above a statement about pulling the universal family back.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjDegreeOpenRepresents.universalTwist` — **`𝒪_{U_d}(d)`**, the
  invertible module of the universal family, as the value at `φ = 𝟙` of the family `φ⁎𝒪_{U_d}(d)`
  whose pullbacks the representability statement compares against.

## Main results

* `DCAG.AlgebraicGeometry.ProjDegreeOpenRepresents.iSup_nonvanishingOpen_universalSection_eq_top`
  — **the universal family of [Stacks, Tag 01N9]**: `𝒪_{U_d}(d)` is invertible on `U_d` and its
  degree-one sections generate it. Invertibility is the instance
  `DCAG.AlgebraicGeometry.ProjChartAlphaInstance.isInvertibleModule_pullbackTwist` at `φ = 𝟙`.

## Implementation notes

**Why the statement quantifies over triples and not over their classes.** `F_d(Y)` is the set of
strict equivalence classes, and representability says that `Mor(Y, U_d) → F_d(Y)` is bijective.
The statement `existsUnique_hom` quantifies over a *representative* `(L, ψ)` instead, which is
the stronger reading: it asserts a unique `φ` for each triple, hence in particular for each
class. No quotient is formed, and no choice of representative is made.

**What "the pullback of the universal family is strictly equivalent to `(L, ψ)`" is.** It is
`DCAG.AlgebraicGeometry.MorphismToProjUniversal.IsCompatible`, the condition of [Stacks, Tag
01N8] that `α` identify `ψ^d_φ` with `ψ`; `ψ^d_φ` is by construction the pullback along `φ` of
`ψ^d`, so a compatible `α` is exactly a strict equivalence between `φ⁎(d, 𝒪_{U_d}(d), ψ^d)` and
`(d, L, ψ)`. `IsCompatible` writes that square degreewise, in degree one as it stands and in
higher degrees in the local form `ψ(a)|_V = φ^♯(a/f^n) · ψ(f)^n|_V` the source's own proof
establishes; see the implementation notes of
`library/SchemeTheory/ConstructionsOfSchemes/Constructions/MorphismToProjUniversal.lean` for why,
and the
attribute below for the resulting caveat, which is inherited verbatim from [Stacks, Tag 01N8].

**Why the universal family is written at `φ = 𝟙`.** The triple whose pullbacks the
representability statement compares against is the family `(φ⁎𝒪_{U_d}(d), ψ^d_φ)`; at `φ = 𝟙`
that family *is* `(𝒪_{U_d}(d), ψ^d)`, because `ψ^d_φ` is defined as the pullback along
`φ ≫ U_d.ι` of the canonical graded map and `𝟙 ≫ U_d.ι = U_d.ι`. Writing the universal family
this way rather than through a second restriction functor keeps the two clauses below literally
about the objects the representability statement mentions, with `toProj_id` the only
bookkeeping.

**What is not here.** The graded ring map `ψ^d : A^{(d)} ⟶ Γ_*(U_d, 𝒪_{U_d}(d))` itself, as a
single map into the graded section ring of the *tensor powers* of `𝒪_{U_d}(d)`, is not available:
`DCAG.AlgebraicGeometry.ProjDegreeOpenSections.psi` is the same map with `⨁_n Γ(U_d, 𝒪(nd))` as
its target, and identifying the two needs the graded-*ring* upgrade of
`DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen.thetaNat`. **That upgrade is available**,
since it rests on associativity of the canonical twist multiplication maps at the level of
sheaves of modules: the sheaf-level associativity is
`DCAG.AlgebraicGeometry.ThetaMul.twistMulIso_assoc`, hypothesis-free for arbitrary integers, and
the multiplicativity of `thetaNat` in every bidegree of natural numbers is
`DCAG.AlgebraicGeometry.ThetaMul.thetaNat_mul`. The identification of the two targets is
therefore within reach, and the corresponding identification on the *abstract* tensor powers
— `(L ^⊗ d) ^⊗ n ≅ L ^⊗ (n d)` together with its multiplicativity — is
`DCAG.GradedSections.powPowIso` and `DCAG.GradedSections.ofPowPow_mul`, out of which
`DCAG.AlgebraicGeometry.ProjChartFromRatios.sectionRingVeronese` builds the first
`VeroneseSections` datum in this development. Assembling `ψ^d` itself is still not done here. The
clauses below therefore record the universal family through its degree-one data —
the invertibility of `𝒪_{U_d}(d)` and the generation by the sections `ψ^d(f)`, `f ∈ 𝒜 d` — which
is exactly the data the triple's generation condition is about, and the comparison with a general
triple is made by `IsCompatible` degreewise rather than through that single graded map.

## References

* [Stacks Project, Tag 01N9](https://stacks.math.columbia.edu/tag/01N9)
* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Equation 01N5](https://stacks.math.columbia.edu/tag/01N5)
* [Stacks Project, Tag 01MU](https://stacks.math.columbia.edu/tag/01MU)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Proj (degreeOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.MorphismToProjUniversal
open DCAG.AlgebraicGeometry.ProjChartAlphaInstance
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u w

namespace DCAG.AlgebraicGeometry.ProjDegreeOpenRepresents

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-! ### The universal family on `U_d` -/

section UniversalFamily

variable (d : ℕ)

/-- **`𝒪_{U_d}(d)`, the invertible module of the universal family of [Stacks, Tag 01N9].** It is
written as the value at the identity of `φ ↦ φ⁎𝒪_{U_d}(d)`, the family whose pullbacks the
representability statement compares a triple against. -/
abbrev universalTwist : (degreeOpen 𝒜 d).toScheme.Modules :=
  pullbackTwist 𝒜 (𝟙 (degreeOpen 𝒜 d).toScheme) (d : ℤ)

end UniversalFamily

end DCAG.AlgebraicGeometry.ProjDegreeOpenRepresents

end
