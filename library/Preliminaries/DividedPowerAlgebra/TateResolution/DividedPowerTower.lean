/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/DividedPowerTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.ChainColimit
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableDerivation
public import Preliminaries.Tags.StacksAttribute

/-! # The `ω`-tower of set-variable divided power extensions

Tag 0F4I adjoins to a graded divided power algebra a set of variables of a *single* positive
degree. A divided power polynomial algebra has variables in every positive degree, so it is
obtained by iterating that construction: one step for each degree, the step at `n + 1`
adjoining a prescribed set `Jdx n` of variables of degree `n + 1`, and the whole algebra being
the colimit of the resulting `ω`-chain.

This file performs that iteration. Each step produces a *fresh* carrier with fresh `Ring`,
`Algebra`, `GradedAlgebra`, `IsStrictlyGradedComm` and `DividedPowerStructure` structures, which
is why the stages are carried as `DividedPowers.TateResolution.GradedDPAlgebra` bundles: the
instances depend on the stage index and so cannot be supplied by the ambient instance cache.

## Main results

* `DividedPowers.TateResolution.exists_setVariableExtension_bundled` — the construction of
  Tag 0F4I restated for `GradedDPAlgebra` bundles, with its output packaged as an
  `DividedPowers.TateResolution.IsSetVariableExtension` and its universal property as a
  statement about `GradedDPAlgebra` morphisms.

## Implementation notes

The universal property of one step is available only for targets in a *fixed* universe, because
`DividedPowers.TateResolution.exists_setVariableDividedPowerExtension` quantifies the target
universe inside the existential, so the stage chosen from it depends on that universe. The
tower is therefore stated with the target universe `z` appearing in the universe of its stages,
`max u v z`: that way `z` is visible in the type of `towerStage` and two occurrences of the
tower in one development cannot silently pick different stages. The cost is one `ULift` on the
index types at the point of application, which is harmless — the application wants a bijection
of index sets anyway.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
* [Stacks Project, Tag 09PS](https://stacks.math.columbia.edu/tag/09PS)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v z

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

section Bundled

variable {R : Type u} [CommRing R]

/-- The set-variable divided power extension of Tag 0F4I, restated for `GradedDPAlgebra`
bundles: adjoining a set `J` of variables of a single positive degree `d` to `A` produces a
graded divided power algebra `C`, a coefficient morphism, and a family of homogeneous variables
presenting `C` as a set-variable extension of `A`, with the universal property that a morphism
out of `A` together with a homogeneous value for each variable extends uniquely.

The universe of `C` is inflated to include the universe `z` of the targets of the universal
property. That is not needed for the construction — `C` could be built in `max u v w` — but it
makes `z` visible in the statement, which is what lets the stage be *chosen* from this
existential and still be independent of how the universal property is later used. -/
public theorem exists_setVariableExtension_bundled
    (A : GradedDPAlgebra.{u, max u v z} R) (J : Type v) (d : ℕ) (hd : 0 < d) :
    ∃ (C : GradedDPAlgebra.{u, max u v z} R) (ι : GradedDPHom A C) (T : J → C.carrier),
      IsSetVariableExtension A.grade A.gamma C.grade C.gamma ι.hom T d hd ∧
      ∀ (D : GradedDPAlgebra.{u, z} R) (g : GradedDPHom A D) (t : J → D.carrier),
        (∀ j : J, t j ∈ D.grade d) →
        ∃! F : GradedDPHom C D,
          (∀ a : A.carrier, F.hom (ι.hom a) = g.hom a) ∧ (∀ j : J, F.hom (T j) = t j) := by
  obtain ⟨C, ringC, algebraC, Cᵢ, gradedC, strictC, δ, ι, T, hinj, hgrade, hdpow, hgen,
    hfin, hsucc, hup⟩ :=
    exists_setVariableDividedPowerExtension.{u, max u v z, v, z} A.grade A.gamma J
      (fun _ => d) (fun _ => hd)
  let _ : Ring C := ringC
  let _ : Algebra R C := algebraC
  let _ : GradedAlgebra Cᵢ := gradedC
  let _ : IsStrictlyGradedComm Cᵢ := strictC
  let C₀ : GradedDPAlgebra.{u, max u v z} R := ⟨C, ringC, algebraC, Cᵢ, gradedC, strictC, δ⟩
  refine ⟨C₀, ⟨ι, hgrade, hdpow⟩, T, ⟨hinj, hgrade, hdpow, hgen, hfin, ?_⟩, ?_⟩
  · -- The successor clause of `exists_setVariableDividedPowerExtension` additionally records
    -- that the algebra structure on a finite stage restricts the one on `C`.
    -- `IsSetVariableExtension.successor` does not ask for that, so it is discarded here.
    intro S j hj
    obtain ⟨aS, -, Sᵢ, gS, cS, δS, hstage⟩ := hsucc S j hj
    exact ⟨aS, Sᵢ, gS, cS, δS, hstage⟩
  intro D g t ht
  obtain ⟨F, hF, hFuniq⟩ := hup (D := D.carrier) D.grade D.gamma g.hom t g.map_grade
    g.map_dpow ht
  refine ⟨⟨F, hF.2.2.1, hF.2.2.2⟩, ⟨hF.1, hF.2.1⟩, ?_⟩
  intro F' hF'
  exact GradedDPHom.ext (hFuniq F'.hom ⟨hF'.1, hF'.2, F'.map_grade, F'.map_dpow⟩)

end Bundled

end DividedPowers.TateResolution

end
