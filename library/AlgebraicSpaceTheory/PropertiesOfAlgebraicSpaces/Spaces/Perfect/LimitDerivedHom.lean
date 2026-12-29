/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/LimitDerivedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.Perfect.Limits
public import Preliminaries.CohomologyOnSites.Perfect.PerfectObjects
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import Preliminaries.CohomologyOnSites.TorAmplitude.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Module.FinitePresentation
public import Preliminaries.Tags.StacksAttribute

/-!
# Homomorphisms in the derived category along a limit of algebraic spaces

In Situation 09RH — a directed inverse system `i ↦ X_i` of quasi-compact and quasi-separated
algebraic spaces over a scheme `S` with affine transition morphisms, a chosen limit `X` and a
chosen index `0` — let `E₀` and `K₀` be objects of `D(𝒪_{X₀})`.  Put `E_i = Lf_{i0}^*E₀` and
`K_i = Lf_{i0}^*K₀` for `i ≥ 0`, and `E = Lf_0^*E₀`, `K = Lf_0^*K₀`.  Stacks 09RI asserts that

`colim_{i ≥ 0} Hom_{D(𝒪_{X_i})}(E_i, K_i) ⟶ Hom_{D(𝒪_X)}(E, K)`

is an isomorphism if either `E₀` is perfect and `K₀` lies in `D_QCoh(𝒪_{X₀})`, or `E₀` is
pseudo-coherent and `K₀` lies in `D_QCoh(𝒪_{X₀})` and has finite Tor dimension.

This file states that assertion for the real objects — the derived pullback of `𝒪`-modules on
the small étale site of an algebraic space — and proves it.  Bijectivity of a map out of a
filtered colimit of sets is `DCAG.IsStagesColimit`, the elementwise form already used for
Stacks 07SI in `library/AlgebraicSpaceTheory/LimitsOfAlgebraicSpaces/SectionsColimitDescent.lean`:
the
maps to the vertex form a cocone, they are jointly surjective, and two elements of one stage
with the same image agree at a later stage.  For a directed index those three clauses are
exactly the assertion that the comparison out of the colimit is a bijection, so nothing weaker
than the tag's "is an isomorphism" is stated.

## Main definitions

* `AlgebraicGeometry.Space.DerivedModulePullback` is a derived pullback of `𝒪`-modules along a
  morphism of algebraic spaces: a functor between the unbounded derived categories together
  with the counit exhibiting it as a total left derived functor of the inverse image of
  Stacks 03LU.
* `AlgebraicGeometry.Space.DescentSituation.stage`, `limitSpace`, `transition` and `projection`
  read Situation 09RH in the category of algebraic spaces over the base.
* `AlgebraicGeometry.Space.DescentSituation.stageObj` and `limitObj` are the objects `E_i` and
  `E` of the tag, and `homTransition` and `homProjection` are the maps
  `Hom(E_i, K_i) → Hom(E_j, K_j)` and `Hom(E_i, K_i) → Hom(E, K)` of its directed system.

## The ring-level model

The source proves 09RI by the induction principle of Stacks 08GP, using Mayer–Vietoris for
homomorphisms in the derived category (Stacks 08H9) at the union step, and reducing the affine
case to the scheme-level Stacks 09RE through the comparison of the small étale and the Zariski
site (Stacks 071Q, 08HE, 08HF, 08HG).  That route is carried out in
`StacksFrontier/AlgebraicGeometry/Spaces/Perfect/LimitDerivedHomPerfectQcohLeaf.lean`.

The theorem of this file instead starts from the *dictionary* that the affine case of the
source's proof produces, `AlgebraicGeometry.Space.DescentSituation.RingModel`: a ring `R`, a bounded
complex
`cx` of finitely presented projective `R`-modules, a directed system `N` of complexes of
`R`-modules whose degreewise filtered colimit is a complex `P`, and bijections

`Hom_{D(𝒪_{X_i})}(E_i, K_i) ≃ Hom_{D(R)}(cx, N i)`, `Hom_{D(𝒪_X)}(E, K) ≃ Hom_{D(R)}(cx, P)`

compatible with the transition maps and with the maps to the limit.  This is the same shape of
hypothesis as `AlgebraicGeometry.RelativeDescentSituation.AffineRingTranslation` of
`Scheme/DerivedCategoriesOfSchemes/RelativeDescentAffineBase.lean`, carried by the tagged
theorem of `StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentCapstone.lean` for Stacks 0DI7,
the relative scheme-level analogue of this tag.

Starting from it does not turn the statement into a restatement of its own conclusion.  A
`RingModel`
asserts no colimit property of any system of homomorphism groups.  Its colimit clauses, `hsurj`
and `hzero`, are assertions about the *modules* in each single degree — every element of `P.X n`
comes from some `N i` and an element of `N i` dying in `P` dies at a later stage — which is the
statement that `𝒪_X = colim f_i^{-1}𝒪_{X_i}` read through the dictionary, and they say nothing
about homomorphisms in a derived category.  Passing from them to the colimit property of the
hom-groups is precisely the content of Stacks 09RE, and it is what
`DCAG.FilteredColimitHom.exists_descends_derived` and `exists_le_eq_of_eq_derived` supply and
what this file's proof does.

The hypotheses of the tag itself — `E₀` perfect, or pseudo-coherent, with `K₀` in
`D_QCoh(𝒪_{X₀})` of finite Tor dimension — are stated as the disjunction `hcase` and are what
makes such a dictionary exist in the source's proof; they are not consumed again by the
assembly below.

## Implementation notes

The derived pullback of `𝒪`-modules along a morphism of algebraic spaces enters the statement
through a `AlgebraicGeometry.Space.DescentSituation.DerivedPullbackSystem`, which supplies the
functors — each pinned by `Functor.IsLeftDerivedFunctor` to be a total left derived functor of the
inverse image of Stacks 03LU, hence `Lf^*` and not an arbitrary functor — and two comparisons.
The system with the canonical comparisons is
`AlgebraicGeometry.Space.DescentSituation.canonicalDerivedPullbackSystem` of
`StacksFrontier/AlgebraicGeometry/Spaces/Perfect/LimitDerivedHom/CanonicalSystem.lean`, built from
the coherent pseudofunctor of derived pullbacks of Stacks 06YY and 0D6D.

The derived categories are those of `AlgebraicGeometry.Space.Modules`, the `𝒪`-modules of the
small étale *ringed site* of Stacks 04KH, because that is the spelling at which perfectness and
pseudo-coherence are stated (`AlgebraicGeometry.RingedSite.IsPerfect` and
`AlgebraicGeometry.RingedSite.IsPseudoCoherent`), and the derived category model is
`CategoryTheory.HasDerivedCategory.standard`.

Quasi-coherence of the cohomology is spelled out degreewise as
`SheafOfModules.IsQuasicoherentOnSite` of each cohomology sheaf, which is the definition of
`AlgebraicGeometry.Space.QuasicoherentDerivedCategory` (Stacks 071X) unfolded, and finite Tor
dimension is `DCAG.SheafOfModules.DerivedTensorProduct.HasFiniteTorDimension` for a derived
tensor product `T` on the site, taken as an argument exactly as
`AlgebraicGeometry.Space.IsPerfectRelativeTo` of
`library/AlgebraicSpaceTheory/MoreOnMorphismsOfSpaces/Spaces/Perfect/Relative.lean` takes its own.

The index of the system of hom-groups is `AlgebraicGeometry.Space.DescentSituation.Stages`, the
stages at or beyond the chosen index, which is the source's `i ≥ 0`; it is directed because the
ambient index is.

## References

* [Stacks Project, Tag 09RI](https://stacks.math.columbia.edu/tag/09RI)
* [Stacks Project, Tag 09RH](https://stacks.math.columbia.edu/tag/09RH)
* [Stacks Project, Tag 09RE](https://stacks.math.columbia.edu/tag/09RE)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 08H9](https://stacks.math.columbia.edu/tag/08H9)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Situation 09RH in the category of algebraic spaces -/

namespace DescentSituation

variable {B S hS} {hZ : B.Contains (⊤_ Scheme.{u})} {I : Type v} [Preorder I]
  [IsDirected I (· ≤ ·)] (D : DescentSituation B S hS hZ I)

/-- The stage `X_i` of Situation 09RH, as an object of the category of algebraic spaces over the
base. -/
def stage (i : I) : AlgebraicSpaces B S hS := ⟨D.system.obj (op i), D.algebraicSpace i⟩

/-- The limit `X` of Situation 09RH, as an object of the category of algebraic spaces over the
base. -/
def limitSpace : AlgebraicSpaces B S hS := ⟨D.limitCone.pt, D.limitAlgebraicSpace⟩

/-- The transition morphism `f_{ji} : X_j ⟶ X_i` of Situation 09RH, for `i ≤ j`. -/
def transition {i j : I} (h : i ≤ j) : D.stage j ⟶ D.stage i :=
  ObjectProperty.homMk (D.system.map (homOfLE h).op)

/-- The projection `f_i : X ⟶ X_i` from the limit of Situation 09RH to one of its stages. -/
def projection (i : I) : D.limitSpace ⟶ D.stage i :=
  ObjectProperty.homMk (D.limitCone.π.app (op i))

/-- **The transition morphisms of Situation 09RH compose**: `f_{kj} ≫ f_{ji} = f_{ki}`.  The
proof `hik` is an argument rather than `hij.trans hjk` so that the equation is available for
whichever proof of `i ≤ k` is at hand. -/
theorem transition_comp {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k) :
    D.transition hjk ≫ D.transition hij = D.transition hik := by
  apply ObjectProperty.hom_ext
  change D.system.map (homOfLE hjk).op ≫ D.system.map (homOfLE hij).op
      = D.system.map (homOfLE hik).op
  rw [← D.system.map_comp]
  rfl

/-- **A projection of Situation 09RH followed by a transition morphism is a projection**:
`f_j ≫ f_{ji} = f_i`.  This is the naturality of the chosen limiting cone. -/
theorem projection_comp_transition {i j : I} (h : i ≤ j) :
    D.projection j ≫ D.transition h = D.projection i := by
  apply ObjectProperty.hom_ext
  change D.limitCone.π.app (op j) ≫ D.system.map (homOfLE h).op = D.limitCone.π.app (op i)
  exact D.limitCone.w (homOfLE h).op

end DescentSituation

end AlgebraicGeometry.Space

end
