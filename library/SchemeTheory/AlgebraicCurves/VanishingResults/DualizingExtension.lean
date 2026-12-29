/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/DualizingExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.KrullDimension
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic
public import SchemeTheory.Varieties.EulerChar.CohomologyComparison
public import Preliminaries.SitesAndSheaves.GlobalSections.CohomologyAtTheTerminalObject
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.CohomologyPresheafComparison
public import Preliminaries.CohomologyOfSheaves.Vanishing.SpectralSpaces
public import Preliminaries.HomologicalAlgebra.Homology.ShortComplex.ShortExact

/-!
# Extensions of the dualizing sheaf on a proper curve

In Situation [Stacks, Tag 0B5D] — a field `k` and a proper one-dimensional `k`-scheme `X` with
`H⁰(X, 𝒪_X) = k` — let `ω` be the dualizing sheaf of `X` and consider an exact sequence
`ω ⟶ ℱ ⟶ 𝒬 ⟶ 0` of coherent `𝒪_X`-modules. [Stacks, Tag 0B5E] asserts that if
`H¹(X, 𝒬) = 0` then either `H¹(X, ℱ) = 0` or `ℱ ≅ ω ⊕ 𝒬`.

## Main definitions

* `AlgebraicGeometry.CohenMacaulayCurveSituation.FirstCohomologyDuality` is the
  representability of the functor `ℱ ↦ Hom_k(H¹(X, ℱ), k)` by the dualizing sheaf, together
  with its naturality: clause (5) of [Stacks, Tag 0BS2].
* `AlgebraicGeometry.CohenMacaulayCurveSituation.SecondCohomologyVanishing` is the vanishing of
  `H²(X, -)`, which holds on a one-dimensional scheme by [Stacks, Tag 02UZ].

## Main results

* `AlgebraicGeometry.isZero_cohomologyOverField_of_topologicalKrullDim_le`: **[Stacks, Tag 02UZ]**
  for the modules on a scheme proper over a field — `Hⁱ(X, ℱ) = 0` above the dimension of `X`.

## Implementation notes

Cohomology over the base field is `AlgebraicGeometry.cohomologyOverField`, and its
functoriality in the module is `AlgebraicGeometry.cohomologyOverFieldMap`; the exact sequence
`ω ⟶ ℱ ⟶ 𝒬 ⟶ 0` is recorded as exactness of the short complex `ω ⟶ ℱ ⟶ 𝒬` together with
`Epi` for the second arrow, and the splitting alternative as an isomorphism `ℱ ≅ ω ⊞ 𝒬`
identifying the two arrows with `biprod.inl` and `biprod.snd`.

*Vanishing of `H²`.* The source's "`H¹(X, 𝒬) = 0` makes `H¹(X, ω) ⟶ H¹(X, ℱ)` an isomorphism"
also uses that `H²` vanishes on `X`, because `ω ⟶ ℱ` need not be injective: the surjection
factors through the image of `ω`, and only `H²` of the kernel being zero makes the first factor
surjective. That vanishing is [Stacks, Tag 02UZ], and it is **proved here**, as
`AlgebraicGeometry.isZero_cohomologyOverField_of_topologicalKrullDim_le`: Grothendieck's
vanishing theorem is available for abelian sheaves on a Noetherian space
(`DCAG.CohomologyVanishing.subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le`), and the
three comparisons needed to read it in the `AlgebraicGeometry.cohomologyOverField` spelling are
available too; see the implementation note on the proof.

**Two hypotheses are carried.**

*Duality.* `FirstCohomologyDuality ω` is clause (5) of [Stacks, Tag 0BS2]: for every
quasi-coherent `ℱ` the group `Hom(ℱ, ω)` is the `k`-linear dual of `H¹(X, ℱ)`, naturally in
`ℱ`. It is a hypothesis **here** because `ω` is an arbitrary module at this point in the chapter:
the statement is about whichever `ω` the consumer supplies, and nothing constrains it. It is not
a hypothesis in the development as a whole — at the canonical dualizing sheaf
`ω_X = H^{-1}(f^×(𝒪_{Spec k}))` it is discharged by
`AlgebraicGeometry.CohenMacaulayCurveSituation.firstCohomologyDuality_dualizingSheafOverField` of
`Curves/VanishingResults/DualizingSheafClauseFive.lean`, which is clause (5) of
[Stacks, Tag 0BS2] proved with nothing carried. [Stacks, Tag 0AWP], the form the source cites, is
proved over a field in `Curves/VanishingResults/DualizingModuleRepresentability.lean` and has
that clause as its `d = 1` case. The naturality clause is what the source's "the composition
`ω ⟶ ℱ ⟶ ω` is the identity by the universal property" consumes, and the pointwise bijection
alone does not prove the tag.

*One-dimensionality of `H¹(X, ω)`.* The source gets `dim_k H¹(X, ω) = 1` from the duality of
`H⁰(X, 𝒪_X) = k` with `H¹(X, ω)` of Section [Stacks, Tag 0B5B], which is not in this
development either; it is the hypothesis `hone`. That duality is clause (4) of
[Stacks, Tag 0BS2] at `K = 𝒪_X` and `i = 0`, read in the Cohen--Macaulay case `ω^• = ω[1]` of
[Stacks, Tag 0BS3] — a *different* clause from the `FirstCohomologyDuality` above, and not a
consequence of it: at `ℱ = ω` clause (5) says only that `H¹(X, ω)^∨` is `End(ω)`, and
`End(ω) = k[t]/(t²)` with `H¹(X, ω)` its dual is a model of clause (5), with its naturality, in
which `dim_k H¹(X, ω) = 2`. Given the clause-(4) pairing,
`AlgebraicGeometry.CohenMacaulayCurveSituation.finrank_cohomologyOverField_one_eq_one_of_unitDual`
of `Curves/VanishingResults/DualizingRiemannRoch.lean` discharges `hone` from the
`H⁰(X, 𝒪_X) = k` of Situation [Stacks, Tag 0B5D].

**How [Stacks, Tag 02UZ] is read in the `cohomologyOverField` spelling.** Grothendieck's
vanishing theorem is available for an abelian sheaf on a Noetherian topological space, in the
`CategoryTheory.Sheaf.H` spelling. Three existing comparisons carry it over, in this order:
`AlgebraicGeometry.isZero_cohomologyOverField_iff_isZero_hgroup` ([Stacks, Tag 01F1] (1)) to the
abelian-group-valued cohomology of the underlying sheaf;
`DCAG.Cohomology.ModuleComparison.isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf`
([Stacks, Tag 03FD]) to the value at `⊤` of Mathlib's cohomology presheaf; and
`DCAG.Cohomology.TerminalCohomology.subsingleton_H_iff_subsingleton_H'_top` from that value to
`CategoryTheory.Sheaf.H`, the whole space being the terminal open. The Noetherian space is
produced from properness alone: a proper morphism is locally of finite type, so `X` is locally
Noetherian over the spectrum of a field, and it is quasi-compact, so `X` is a Noetherian scheme.

## References

* [Stacks Project, Tag 0B5E](https://stacks.math.columbia.edu/tag/0B5E)
* [Stacks Project, Tag 0B5D](https://stacks.math.columbia.edu/tag/0B5D)
* [Stacks Project, Tag 0BS2](https://stacks.math.columbia.edu/tag/0BS2)
* [Stacks Project, Tag 0AWP](https://stacks.math.columbia.edu/tag/0AWP)
* [Stacks Project, Tag 0B5B](https://stacks.math.columbia.edu/tag/0B5B)
* [Stacks Project, Tag 02UZ](https://stacks.math.columbia.edu/tag/02UZ)
* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.ModuleComparison
  (isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf)
open DCAG.Cohomology.TerminalCohomology (subsingleton_H_iff_subsingleton_H'_top)
open DCAG.CohomologyVanishing (subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le)

universe u

namespace AlgebraicGeometry

/-! ### Grothendieck vanishing above the dimension -/

/-- **Stacks Project, Tag 02UZ.** For `f : X ⟶ Spec k` proper and `X` of topological Krull
dimension at most `d`, the cohomology `Hⁱ(X, ℱ)` of every `𝒪_X`-module vanishes for `i > d`.

Properness makes `X` a Noetherian scheme, hence a Noetherian space, where Grothendieck's theorem
is `DCAG.CohomologyVanishing.subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le`; the
three comparisons listed in the module documentation read that vanishing in the
`AlgebraicGeometry.cohomologyOverField` spelling. -/
@[stacks 02UZ "the vanishing Hⁱ(X, ℱ) = 0 for i above the dimension, for the modules on a \
scheme proper over a field, read through the comparison of Tag 01F1 (1) with the cohomology of \
the underlying abelian sheaf"]
public theorem isZero_cohomologyOverField_of_topologicalKrullDim_le (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (F : X.Modules) {d i : ℕ}
    (hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞)) (hi : d < i) :
    IsZero (cohomologyOverField k f F i) := by
  have hln : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hcs : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hnoeth : IsNoetherian X := { }
  refine (isZero_cohomologyOverField_iff_isZero_hgroup k f F i).mpr ?_
  refine (isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf
    (J := Opens.grothendieckTopology (X : Type u)) (R := X.ringCatSheaf)
    (U := (⊤ : Opens (X : Type u))) (n := i) (F := F)).mpr ?_
  have hsub := (subsingleton_H_iff_subsingleton_H'_top
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) i).mp
    (subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le (d := d) hdim hi _)
  exact @AddCommGrpCat.isZero_of_subsingleton _ hsub

end AlgebraicGeometry

end
