/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistCompFunctoriality/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.TwistBaseChange.General
public import SchemeTheory.ConstructionsOfSchemes.ProjMapComposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.TwistSectionOn

/-!
# Functoriality of Tag 01MY's comparison on twists: the inputs, and where the kernel stops

Tag 01MZ has three assertions about a composite `ψ ∘ φ` of homomorphisms of nonnegatively
graded rings: that the domain of definition of the composite is the image under `U(ψ).ι` of
`V = r_ψ⁻¹(U(φ))`, that the induced scheme morphisms compose, and that the comparison maps `θ`
on every twist compose. The first two are proved and tagged
(`DCAG.AlgebraicGeometry.ProjTwistChain.mapDomain_comp` and
`DCAG.AlgebraicGeometry.ProjTwistChain.mapHom_comp`). The third is the subject of this file,
and it is **not** proved here: what is proved is the composition law on *fibres*, together with
the generic machinery any route to the sheaf-level statement needs, and the obstruction that
stops the sheaf-level statement is recorded below.

That third assertion is also the input `DCAG.AlgebraicGeometry.NestedCocycleTail.IsChartCocycle`
needs — the owning file says so at `NestedCocycleTail/Basic.lean:56-59`, where the chart cocycle
is described as this functoriality "transported across six pullback factors". The two statements
are **not** the same statement: `IsChartCocycle` is a cocycle for
`DCAG.AlgebraicGeometry.ChartTransRelativeProj.restrictTwistIso` over a chain `W ⊆ W' ⊆ U` of
affine opens of a base scheme, read on sections, while Tag 01MZ's assertion is a composition law
for `DCAG.AlgebraicGeometry.ProjTwistCompare.twistMap` over composable graded ring maps.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistCompFunctoriality.fibreMap_apply_congr`: **the transport
  that identifies the two readings of a section at two equal points**, which is what composing
  two comparisons on sections needs.

## What this file does not carry, and the measurement that shaped the route

**No `stacks` attribute is attached to any declaration in this file. Nothing here is a covering
set for any label.** Tag 01MZ's `the maps on all twists of the composite` is an equation between
a three-factor and a nine-factor composite of components of the pseudofunctoriality isomorphisms
of the inverse image, and only its innermost factor is supplied here; the assertion itself is
discharged in `StacksFrontier/AlgebraicGeometry/ProjTwistCompTwistMap/Comp.lean`, as
`DCAG.AlgebraicGeometry.ProjTwistCompTwistMap.twistMap_comp`, by the cure this file's last
paragraph proposes — every step pushed to the level of variables, with
`twistFibreMap_eq_comp`'s free intermediate prime as the model.

The statement itself is affordable — it elaborates and type-checks with the two proved assertions of
Tag 01MZ supplying its `hq` and `hm`, and `compIso_hom_comp_ι` its `ht`. What the direct routes
cannot take is one step inside, and it is a **kernel** cost rather than a missing input:

> `((⟨w.1, h⟩ : (mapDomain ℬ 𝒞 ψ).toScheme).1 : AlgebraicGeometry.Proj 𝒞) = w.1`,
> a single projection on a structure literal, is a **`(kernel) deterministic timeout`** when
> `w` ranges over `(mapDomain 𝒜 𝒞 (ψ.comp φ)).toScheme`.

The reason is that the kernel must put `↥((mapDomain ℬ 𝒞 ψ).toScheme)` in weak head normal form
before it can project, and that unfolds the open-subscheme construction over `Proj 𝒞`. With the
graded rings as variables it is still too expensive, and the composite `ψ.comp φ` inside the
other open makes it worse. Every such step in this file is therefore routed through a lemma
proved **at the level of variable opens** — `inclPt_val`, `projInclPt_val`, `ambientPoint_val`,
`projMk_val` — where the same `rfl` costs nothing, and instantiating those lemmas performs
substitution and demands no reduction. That technique is what makes the declarations below
possible at all, and it is the same discipline `ProjInclusionTwist.projInclusionTwistMap_eq` and
`PullbackUnit.pullbackCongr_refl_inv_app` were forced into.

It does not suffice by itself for the step above the fibre level, and the
residue is stated exactly: the two sides of Tag 01MZ's assertion read the section at the two
points `basePoint 𝒜 ℬ φ (innerPt w)` and `basePoint 𝒜 𝒞 (ψ.comp φ) w` of `Proj 𝒜`, which
`basePoint_innerPt` shows are equal but not definitionally so, and the fibre a section takes its
value in depends on the point. So composing the comparison on sections of `φ` with that of `ψ`
produces a value whose type is indexed by one spelling of a point of `Proj 𝒞` while the
composite's value is indexed by another, and making those two types meet is the projection the
kernel refuses. The free-intermediate-point form `twistFibreMap_eq_comp` and the transport
`fibreMap_apply_congr` are how this file keeps that identification out of every type it writes.

**That residue yields to the same cure.** Pushing the whole comparison-on-sections
composition into statements at the level of variable schemes, variable opens and variable
sheaves — so that the concrete `mapDomain`s enter only by substitution — is what
`DCAG.AlgebraicGeometry.TwistMultCompat` did for the companion label of Tag 01NO, whose
residue had been recorded in the same terms, and it is what
`library/SchemeTheory/ConstructionsOfSchemes/ProjTwistCompTwistMap/` does for this one: the nine
factors are
evaluated on a pulled-back section with every scheme and every open a variable, and the three
morphisms out of `r_ψ⁻¹(U(φ))` are universally quantified and instantiated only in the last
statement.

## References

* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousIdeal HomogeneousLocalization TopologicalSpace CategoryTheory
open Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare
open DCAG.AlgebraicGeometry.PullbackUnit
open DCAG.AlgebraicGeometry.TwistBaseChange

namespace DCAG.AlgebraicGeometry.ProjTwistCompFunctoriality

universe u w w' w''

/-! ### Generic lemmas about points of opens and about pulled-back sections

Every `rfl` in this file is taken here, with the scheme and the opens variables. At a concrete
`DCAG.AlgebraicGeometry.ProjShared.mapDomain` the same `rfl` is a kernel timeout; see the
module docstring. -/

/-! ### The same, at a projective spectrum

`DCAG.AlgebraicGeometry.ProjTwistCompare.ambientPoint` reads the underlying point of a point
of a domain of definition as a relevant homogeneous prime, and that identification is not free
to the kernel either at a concrete open. The two lemmas below take it once, with the graded ring
and the opens variables. -/

section AmbientPoint

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

/-- **The value of a section of a twisting sheaf read at two equal points, compared through the
fibre comparison.** The fibre a section takes its value in depends on the point, so reading one
section at two equal-but-not-definitionally-equal points of an open produces values in two
different types; this is the transport that identifies them, and it is stated with both points
and both local-fraction witnesses as variables, which is the only place it is affordable. The
two hypotheses relating the points to `y` are propositions, so which one is supplied does not
matter.

Both readings occur in Tag 01MZ's assertion about the maps on all twists: its two sides read the
section at `basePoint 𝒜 ℬ φ (innerPt w)` and at `basePoint 𝒜 𝒞 (ψ.comp φ) w`, which
`DCAG.AlgebraicGeometry.ProjTwistCompFunctoriality.basePoint_innerPt` shows are the same
point. -/
public theorem fibreMap_apply_congr (ξ : 𝒜 →+*ᵍ ℬ) (n : ℤ)
    {T : (AlgebraicGeometry.Proj 𝒜).Opens} (a : (twistingSheaf 𝒜 n).val.obj (op T))
    (x x' : ProjectiveSpectrum 𝒜) (hx : x ∈ T) (hx' : x' ∈ T) (h : x = x')
    (y : ProjectiveSpectrum ℬ)
    (e : x.asHomogeneousIdeal = y.asHomogeneousIdeal.comap ξ)
    (e' : x'.asHomogeneousIdeal = y.asHomogeneousIdeal.comap ξ) :
    fibreMap 𝒜 ℬ ξ x y e (a.1 ⟨x, hx⟩) = fibreMap 𝒜 ℬ ξ x' y e' (a.1 ⟨x', hx'⟩) := by
  subst h
  rfl

end AmbientPoint

end DCAG.AlgebraicGeometry.ProjTwistCompFunctoriality

end
