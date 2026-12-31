/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistPullbackChart/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Basic

/-!
# The pullback of `𝒪(1)`, without a base scheme

`DCAG.AmpleImmersionReduction.TwistPullback f` states for morphisms `X ⟶ ℙⁿ_S` over `S` that the
pullback of `𝒪(1)` is the given invertible module ([Stacks, Tag 01NE]). It follows from the same
statement for morphisms `X ⟶ ℙⁿ_ℤ`.

## Main definitions

* `DCAG.TwistPullbackChart.TwistPullbackAtUniverse`: Let `s` be a family of global sections that
  generates an invertible module `M` on `X`, and let `g : X ⟶ ℙⁿ_ℤ` restrict on each open `X_{sᵢ}`
  to the morphism of the ratios `sₖ/sᵢ`.

## Main results

* `DCAG.TwistPullbackChart.twistPullback_of_atUniverse`: `DCAG.AmpleImmersionReduction.TwistPullback
  f` holds for every `f : X ⟶ S`.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Ample DCAG.ProjectiveFromSections DCAG.AmpleProjectiveImmersion
open DCAG.SectionsToProjectiveSpace

universe u

namespace DCAG.TwistPullbackChart

/-- Let `s` be a family of global sections that generates an invertible module `M` on `X`, and let
`g : X ⟶ ℙⁿ_ℤ` restrict on each open `X_{sᵢ}` to the morphism of the ratios `sₖ/sᵢ`. Then the
inverse image of `𝒪(1)` under `g` is isomorphic to `M` ([Stacks, Tag 01NE]). -/
def TwistPullbackAtUniverse : Prop :=
  ∀ {X : Scheme.{u}} (M : X.Modules) [DCAG.Ample.IsInvertibleModule X M] (n : ℕ)
    (s : Fin (n + 1) → Γ(M, ⊤)), GeneratesStalks s →
      ∀ g : X ⟶ projectiveSpaceAtUniverse.{u} n,
        (∀ i, (nvCover s i).ι ≫ g =
          toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i)) →
          Nonempty (M ≅ (Scheme.Modules.pullback g).obj (twistingSheafAtUniverse n))

/-- `DCAG.AmpleImmersionReduction.TwistPullback f` holds for every `f : X ⟶ S`. -/
theorem twistPullback_of_atUniverse (h : TwistPullbackAtUniverse.{u}) {X S : Scheme.{u}}
    (f : X ⟶ S) : DCAG.AmpleImmersionReduction.TwistPullback f := by
  intro M _ n s hgen p hpf hchart
  obtain ⟨e⟩ := h M n s hgen (p ≫ projectiveSpaceOver.toIntegralAtUniverse n S) hchart
  have hp : liftOver f (p ≫ projectiveSpaceOver.toIntegralAtUniverse n S) = p :=
    liftOver_eq f p hpf
  exact ⟨e ≪≫ (liftOverTwistIso f (p ≫ projectiveSpaceOver.toIntegralAtUniverse n S)).symm ≪≫
    eqToIso (by rw [hp])⟩

end DCAG.TwistPullbackChart
