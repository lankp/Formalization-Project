/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/FlatFiniteTypeModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhoodFlatness
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.StalkFinitePresentation
public import SchemeTheory.MorphismsOfSchemes.Flat.Module
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PullbackFlatness

/-!
# Openness in a fibre of the flat locus of a finite type module

Let `f : X ⟶ S` be a morphism of schemes and let `F` be a quasi-coherent `𝒪_X`-module of finite
type. For a point `s` of `S`, the locus in the fibre `X_s` where `F` is flat over `S` is open.

Stacks 05I5 produces, at a point `x` where `F` is flat over `S`, an elementary étale
neighbourhood `(S', s')` of `(S, s)` and an open `V ⊆ X ×_S Spec 𝒪_{S', s'}` containing the
unique point over `x` on which the pullback of `F` is flat over `𝒪_{S', s'}`. Two steps turn
that into openness in the fibre. First, because `(S', s')` is elementary the residue fields
`κ(s)` and `κ(s')` agree, so the fibre of `X ×_S Spec 𝒪_{S', s'} ⟶ Spec 𝒪_{S', s'}` over the
point lying over `s'` is `X_s` itself; pulling `V` back along that identification gives an open
neighbourhood of `x` in `X_s`. Second, at every point of `V` the pullback of `F` is flat over
`𝒪_{S', s'}`, hence over `S`, and the projection `X ×_S Spec 𝒪_{S', s'} ⟶ X` is flat, so Stacks
02JZ returns flatness of `F` over `S` at the corresponding point of `X_s`.

## Main results

* `AlgebraicGeometry.eq_of_pullback_fst_eq` and `AlgebraicGeometry.exists_pullback_fst_eq` say
  that over an elementary étale neighbourhood of `(S, s)` there is exactly one point of
  `X ×_S Spec 𝒪_{S', s'}` above each point of `X` over `s`.
* `AlgebraicGeometry.exists_elementaryEtaleNeighborhood_isFlatOverAt_nhds` reads the conclusion
  of Stacks 05KT at a point of `X_s` uniformly over a neighbourhood of that point in `X_s`: the
  open `V` it produces contains the point over every point of that neighbourhood. This is the
  form in which Stacks 05I5 enters the proofs of both Stacks 05M9 and Stacks 05KU.
* `AlgebraicGeometry.isOpen_isFlatOverAt_fiber` is **Stacks 05M9** for `f` locally of finite
  presentation, and `AlgebraicGeometry.isOpen_isFlatOverAt_fiber_of_exists` is Stacks 05M9 for
  `f` locally of finite type, granted Stacks 05KT.

## Implementation notes

The fibre is the scheme-theoretic fibre `Scheme.Hom.fiber`, and the flat locus is a set of its
points pulled back along `Scheme.Hom.fiberι`. This is the source's `{x ∈ X_s | …}`: the fibre
`X_s` is homeomorphic to the subspace `f ⁻¹' {s}` of `X` by `Scheme.Hom.fiberHomeo`, because
`Scheme.Hom.fiberι` is a preimmersion with range `f ⁻¹' {s}`.

Stacks 05M9 is stated in the source for `f` locally of finite type, but its proof cites Stacks
05I5, which assumes locally of finite presentation; the finite type statement needs Stacks 05KT
instead. Only the finite presentation case is proved outright here. The finite type case is
`AlgebraicGeometry.isOpen_isFlatOverAt_fiber_of_exists`, which takes the statement of Stacks
05KT as a hypothesis.

The point of `Spec 𝒪_{U, u}` lying over `u` is handled through a variable `y` together with the
hypothesis `U.scheme.fromSpecStalk U.point y = U.point`, rather than by writing
`IsLocalRing.closedPoint` into the statements: that term inhabits the carrier of
`Spec 𝒪_{U, u}` only up to unfolding `Spec`, so goals mentioning it are not type-correct at
`implicit` transparency.

## References

* [Stacks Project, Tag 05M9](https://stacks.math.columbia.edu/tag/05M9)
* [Stacks Project, Tag 05KT](https://stacks.math.columbia.edu/tag/05KT)
* [Stacks Project, Tag 05KU](https://stacks.math.columbia.edu/tag/05KU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Flatness over the base of the restriction of a module to an open subscheme is flatness of
the module itself at the corresponding point: an open immersion is flat, so Tag 02JZ applies. -/
theorem isFlatOverAt_pullback_ι_iff {P T : Scheme.{u}} (h : P ⟶ T) (V : P.Opens)
    (G : P.Modules) (p : V) :
    IsFlatOverAt (V.ι ≫ h).toLRSHom.toShHom ((Scheme.Modules.pullback V.ι).obj G) p ↔
      IsFlatOverAt h.toLRSHom.toShHom G (V.ι p) :=
  (isFlatOverAt_iff_modulePullback_isFlatOverAt V.ι h G p (Flat.stalkMap V.ι p)).symm

end AlgebraicGeometry

end
