/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineVanishingUnbounded/Tower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import SchemeTheory.CohomologyOfSchemes.AffineVanishingBoundedBelow

/-!
# Unbounded affine vanishing from the derived limit of the truncations

Let `R` be a commutative ring and `M^\bullet` a cochain complex of `R`-modules, and write
`E = Q(\widetilde{M}^\bullet)` for the object of `D(\mathcal{O}_{\operatorname{Spec} R})`
represented by its degreewise sheafification. The last input of the derived Spec–Γ equivalence
(Stacks 06Z0) is that the comparison
`AlgebraicGeometry.globalSectionsComplexComparison`
$$ Q(\Gamma(\operatorname{Spec} R, \widetilde{M}^\bullet)) \longrightarrow R\Gamma(E) $$
is invertible for *every* `M^\bullet`, which is the affine case of Stacks 08D4.

This file runs the `E = R\lim \tau_{\geq -n}E` argument of that tag over an affine base, granted
its geometric input: that `E` *is* the derived limit of the tower of its truncations. More
precisely the input is taken in the shape Stacks 070F and 070M deliver it — a tower `𝓘` of
bounded below complexes with `Γ`-acyclic terms, maps `g_n` resolving the sheafified truncations
`\widetilde{(\tau_{\geq -n}M)}^\bullet`, and a distinguished triangle exhibiting `E` as the
derived limit of `𝓘` through the canonical cone — and the conclusion is the affine vanishing.

Everything after that input happens on the algebra side, in `D(R)`, and that is the point: the
`ℕ`-indexed products of `R`-modules are exact, so `D(R)` has the countable products and the
Mittag-Leffler argument of Stacks 090Y available, while the countable products of
`\mathcal{O}_X`-modules are *not* exact (a product of local surjections need not be locally
surjective), so the same argument is not available in `D(\mathcal{O}_X)`.

The three steps are these.

1. **Interchange.** `R\Gamma` carries the derived-limit triangle of `𝓘` to a derived-limit
   triangle in `D(R)`, by Stacks 08U1 — `DCAG.Injectives.isDerivedLimit_map_rightDerivedFunctor`
   in the pinned form, whose structural map is the image of the given cone, so that its
   projections are `R\Gamma` of the canonical maps `E ⟶ Q(𝓘_n)`.
2. **The tower is eventually constant.** Each `𝓘_n` is bounded below with `Γ`-acyclic terms, so
   Leray's acyclicity lemma identifies `R\Gamma(Q(𝓘_n))` with `Q(\Gamma(𝓘_n))`; that complex is
   strictly `≥ -n`, which kills `H^r` for `r < -n`, and in degrees `r ≥ -n` the cone map is an
   isomorphism on `H^r` because `Γ(g_n)` is a quasi-isomorphism (Leray again, the terms of
   `\widetilde{(\tau_{\geq -n}M)}^\bullet` being quasi-coherent) and
   `Γ(\widetilde{\pi}) = \pi_{\tau_{\geq -n}}` is one in those degrees (`Γ ∘ {}^\sim` is the
   identity).
3. **Conclusion.** `CochainComplex.isIso_of_isDerivedLimit_of_eventually_isIso_homologyMap`, the
   content of Stacks 090Y, applied to that triangle and that cone, says the comparison is
   invertible.

## Main results

The limit argument itself needs neither affineness nor quasi-coherence: it is stated for a scheme
`X` over `A` and a complex `K` of `𝒪_X`-modules, the geometry entering only through the
hypotheses that the tower has `Γ`-acyclic terms and that `K` is the derived limit. Affineness is
used in the final corollary, through Serre vanishing, to see that the sheafified truncations have
`Γ`-acyclic terms.

## What is not done

The hypothesis of the main theorem is the affine case of Stacks 08D3, `E = R\lim \tau_{\geq -n}E`
for `E ∈ D_{QCoh}(\mathcal{O}_{\operatorname{Spec} R})`, and it is *not* proved here. It is not a
missing instance: products in `D(\mathcal{O}_X)` do exist, by
`DCAG.Injectives.hasProducts_derivedCategory` for a Grothendieck abelian category, and the
derived limit of the tower therefore exists. What is needed is that the canonical map into it is
an isomorphism, i.e. that `H^r` commutes with the countable product of the tower — exactly the
step the inexactness of products of sheaves of modules blocks. Stacks proves it by descending to
a basis of affine opens (Cohomology, Lemma 20.37.9, resting on Spaltenstein's local criterion
0D63).

That statement *is* formalized: it is `AlgebraicGeometry.isIso_to_isDerivedLimit_truncGETower`
(`Duality/SpaltensteinCriterion/QuasicoherentTruncationConvergence.lean`, carrying
`@[stacks 08D3]`), with the derived-limit repackaging
`AlgebraicGeometry.isDerivedLimit_truncGETower` in
`Duality/AffineVanishing/UpperBounds.lean`. What still separates it from the hypothesis below is
only the model: both of those are stated at `CategoryTheory.HasDerivedCategory.standard`, which is
the model the local convergence criterion of Stacks 0D6P is available at, whereas everything in this
file is at the locally small `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory`, and
`HasDerivedCategory` carries the localized category as data, so the two are different types.
Re-binding the convergence chain at a free `[HasDerivedCategory.{w}]` binder — or re-proving 0D6P
there — is what remains.

No `@[stacks 08D4]` attribute appears below, for the reason recorded in
`library/Preliminaries/DerivedCategories/AffineVanishingUnbounded.lean`: that tag's covering set is
complete in `library/Preliminaries/DerivedCategories/Duality/AffineVanishing/DerivedBounds.lean` and
`library/Preliminaries/DerivedCategories/Duality/DerivedAmplitude/UpperBounds.lean`, and what is
proved
here is an implication from Stacks 08D3 rather than one of its clauses. Nor is `@[stacks 08D3]`
placed, which stays on `AlgebraicGeometry.isIso_to_isDerivedLimit_truncGETower` in
`Duality/SpaltensteinCriterion/QuasicoherentTruncationConvergence.lean` and is the hypothesis
taken here, nor `@[stacks 090Y]`, which stays on
`CochainComplex.exists_quasiIso_isKInjective` and
`CochainComplex.isIso_of_isDerivedLimit_of_eventually_isIso_homologyMap`.

## Implementation notes

The tower of truncations is presented through a tower of resolutions `𝓘` of the *sheafified*
algebraic truncations `\widetilde{(\tau_{\geq -n}M)}^\bullet` rather than through the truncations
`\tau_{\geq -n}(\widetilde{M}^\bullet)` of the sheafification. The two are isomorphic — `{}^\sim`
is exact — but the first spelling is the one that needs no compatibility of
`Functor.mapHomologicalComplex` with `HomologicalComplex.truncGE`, which Mathlib does not have:
the cone maps are then `{}^\sim` applied to the algebraic `πTruncGE`, and termwise global
sections carries them to the algebraic `πTruncGE` itself by naturality of
`AlgebraicGeometry.tildeGlobalSectionsComplexUnit`.

## References

* [Stacks Project, Tag 08D3](https://stacks.math.columbia.edu/tag/08D3)
* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 08U1](https://stacks.math.columbia.edu/tag/08U1)
* [Stacks Project, Tag 090Y](https://stacks.math.columbia.edu/tag/090Y)
* [Stacks Project, Tag 070M](https://stacks.math.columbia.edu/tag/070M)
* [Stacks Project, Tag 015E](https://stacks.math.columbia.edu/tag/015E)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
  DerivedCategory

universe u

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-! ### The complexes `M̃^•` and their truncations -/

variable (R : CommRingCat.{u})

/-- **Termwise global sections of the sheafified canonical map to a truncation.** For a cochain
complex `M^•` of `R`-modules, `Γ(Spec R, (π : M^• ⟶ τ_{≥ m}M^•)^\sim)` is a quasi-isomorphism in
every degree `r ≥ m`: it *is* the canonical map `π` itself, up to the isomorphism
`𝟭 ≅ (-)^\sim ⋙ Γ(Spec R, -)` of `AlgebraicGeometry.tildeGlobalSectionsComplexUnit`. -/
theorem quasiIsoAt_globalSectionsOver_map_tilde_map_πTruncGE
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (m r : ℤ) (hr : m ≤ r) :
    QuasiIsoAt (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (M.πTruncGE m))) r := by
  have hnat := (tildeGlobalSectionsComplexUnit R).naturality (M.πTruncGE m)
  dsimp only [Functor.id_map, Functor.comp_map] at hnat
  have : IsIso ((tildeGlobalSectionsComplexUnit R).app M) :=
    NatIso.isIso_app_of_isIso _ _
  have : IsIso ((tildeGlobalSectionsComplexUnit R).app (M.truncGE m)) :=
    NatIso.isIso_app_of_isIso _ _
  have := M.quasiIsoAt_πTruncGE m r hr
  have : QuasiIsoAt ((tildeGlobalSectionsComplexUnit R).app M ≫
      ((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (M.πTruncGE m))) r := by
    rw [← hnat]
    infer_instance
  exact quasiIsoAt_of_comp_left ((tildeGlobalSectionsComplexUnit R).app M) _ r

end AlgebraicGeometry

end
