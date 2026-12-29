/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.FlatteningInjectiveBaseChange
public import SchemeTheory.MoreOnFlatness.FlatteningInjectiveCriterion
public import SchemeTheory.MoreOnFlatness.FlatteningInjectiveTensorUnit
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullbackFibre

/-!
# Flattening a map: a flat morphism whose image carries the relative assassin is separating

Let `S` be a scheme, let `g : X' ⟶ X` be a flat morphism of schemes over `S` with `X` locally of
finite type over `S`, and let `F` be a finite type quasi-coherent `𝒪_X`-module which is flat
over `S`. If `Ass_{X/S}(F) ⊆ g(X')` then the canonical map `F ⟶ g_* g^* F` is injective, and
remains injective after any base change on `S`.

## Main results

* `AlgebraicGeometry.mono_pullbackPushforwardUnit_of_relativeAssassin_subset_range`:
  **Stacks tag 05PD**, the injectivity.
* `AlgebraicGeometry.weaklyAssociatedPoints_subset_relativeAssassin`: the inclusion
  `WeakAss_X(F) ⊆ Ass_{X/S}(F)` which the proof rests on, the case `G = 𝒪_S` of Stacks tag
  05IJ.

## Implementation notes

Injectivity of a morphism of sheaves of modules is the categorical predicate
`CategoryTheory.Mono`; the canonical map is the unit of the adjunction
`Scheme.Modules.pullbackPushforwardAdjunction`. No quasi-coherence of `g_* g^* F` is used: it
would need `g` quasi-compact and quasi-separated, which the source does not assume.

The proof is the source's. The kernel of the map has no weakly associated point, because at a
weakly associated point `x` of `F` one has `x ∈ Ass_{X/S}(F) ⊆ g(X')` — this is the case
`G = 𝒪_S` of Stacks tag 05IJ, through the fibre clause of Stacks tag 05IH — and then
`𝒪_{X, x} ⟶ 𝒪_{X', x'}` is a flat local homomorphism, hence faithfully flat, so the stalk of
the map at `x` is injective by Stacks tag 05CK. The three steps are
`AlgebraicGeometry.weaklyAssociatedPoints_subset_relativeAssassin`,
`AlgebraicGeometry.stalk_pullbackPushforwardUnit_injective_of_flat` and
`AlgebraicGeometry.mono_of_stalk_injective_on_weaklyAssociatedPoints_of_source_quasicoherent`.

For the second assertion the base-changed situation is the chosen categorical pullback
`X ×_S T`, with the base-changed morphism `AlgebraicGeometry.compBaseChangeMap f g h`; flatness,
local finite type, finite type, flatness over the base and the containment of the relative
assassin are all stable under base change, the last by Stacks tag 05KL
(`AlgebraicGeometry.relativeAssassin_baseChange_subset_range`), so the first assertion applies
verbatim.

## References

* [Stacks Project, Tag 05PD](https://stacks.math.columbia.edu/tag/05PD)
* [Stacks Project, Tag 05IJ](https://stacks.math.columbia.edu/tag/05IJ)
* [Stacks Project, Tag 05IH](https://stacks.math.columbia.edu/tag/05IH)
* [Stacks Project, Tag 05CK](https://stacks.math.columbia.edu/tag/05CK)
* [Stacks Project, Tag 05KL](https://stacks.math.columbia.edu/tag/05KL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.RingedSpace

universe u

namespace AlgebraicGeometry

/-- **The case `G = 𝒪_S` of Stacks Project, Tag 05IJ.** For `f : X ⟶ S` locally of finite type
and `F` a finite type quasi-coherent `𝒪_X`-module flat over `S`, every weakly associated point
of `F` lies in the relative assassin `Ass_{X/S}(F)`.

Tensoring `F` with the pullback of the structure sheaf of `S` changes nothing
(`AlgebraicGeometry.isWeaklyAssociatedPoint_tensorPullback_structureSheaf_iff`), so this is the
fibre clause of the forward implication of Stacks tag 05IH, which assumes nothing beyond the
hypotheses here. -/
theorem weaklyAssociatedPoints_subset_relativeAssassin {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hF : IsFlatOver f.toLRSHom.toShHom F) :
    DCAG.Divisors.weaklyAssociatedPoints F ⊆ DCAG.Divisors.relativeAssassin f F := fun x hx =>
  DCAG.Divisors.mem_relativeAssassin_of_isWeaklyAssociatedPoint_tensorPullback_of_finiteType
    f F (structureSheafModule S) x (hF x)
    ((isWeaklyAssociatedPoint_tensorPullback_structureSheaf_iff f F x).mpr hx)

/-- **Stacks Project, Tag 05PD.** Let `S` be a scheme, let `g : X' ⟶ X` be a flat morphism of
schemes over `S` with `X` locally of finite type over `S`, and let `F` be a finite type
quasi-coherent `𝒪_X`-module which is flat over `S`. If `Ass_{X/S}(F) ⊆ g(X')`, then the
canonical map `F ⟶ g_* g^* F` is injective. -/
@[stacks 05PD "injectivity"]
theorem mono_pullbackPushforwardUnit_of_relativeAssassin_subset_range
    {X' X S : Scheme.{u}} (f : X ⟶ S) (g : X' ⟶ X)
    [LocallyOfFiniteType f] [Flat g]
    (F : X.Modules) [F.IsQuasicoherent] [F.IsFiniteType]
    (hF : IsFlatOver f.toLRSHom.toShHom F)
    (hAss : DCAG.Divisors.relativeAssassin f F ⊆ Set.range g.base) :
    Mono ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F) :=
  mono_pullbackPushforwardUnit_of_weaklyAssociatedPoints_subset_range g F
    fun _ hx => hAss (weaklyAssociatedPoints_subset_relativeAssassin f F hF hx)

end AlgebraicGeometry

end
