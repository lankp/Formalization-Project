/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/BasicOpenLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.Schemes.Zariski.StandardOpenCover

/-!
# Standard affine open covers and relative pseudo-coherence

Stacks 09VE says that, for a finite-type morphism of affine schemes `f : X ⟶ S`, the condition of
Stacks 09VC holds for `(X ⟶ S, E)` if and only if it holds for `(U ⟶ S, E|_U)` for every member
`U` of a standard affine open cover of `X`. This file collects the part of that statement which
is independent of pseudo-coherence: the dictionary between a standard open cover of
`Spec Γ(X, ⊤)` and a cover of `X` by basic opens, the partition of unity it provides, and the
presentations of `X` and of the members of the cover by closed immersions into affine spaces over
`S`, in the shapes the source's argument uses.

## Main results

* `AlgebraicGeometry.Scheme.isStandardOpenCoverOfSpectrum_iff_iSup_basicOpen_eq_top`: for an
  affine scheme `X`, a finite family of global sections is a standard open cover of
  `Spec Γ(X, ⊤)` exactly when the basic opens it defines cover `X`.

## Implementation notes

The dictionary is proved by routing both sides through the unit ideal: a family of standard opens
covers `Spec R` exactly when the family generates the unit ideal
(`PrimeSpectrum.iSup_basicOpen_eq_top_iff`), and the same holds for the basic opens of an affine
scheme (`AlgebraicGeometry.IsAffineOpen.iSup_basicOpen_eq_self_iff` at the top open). No
homeomorphism between `X` and `Spec Γ(X, ⊤)` has to be exhibited.

The basic opens of an affine scheme are affine opens, so the members of the cover are affine and
`AlgebraicGeometry.exists_isClosedImmersion_affineSpace_ι_comp` applies to them directly.

What remains for Stacks 09VE itself is the mathematical content of the source's argument: the
intermediate scheme `T = Spec R[xᵢ, yᵢ, zᵢ]/(∑ yᵢzᵢ - 1)` through which the presentation above
factors, pseudo-coherence of that quotient as a module over the polynomial ring, the cover of `T`
by the opens `D(y_{i₀})` — each isomorphic to an affine space over `S` — and the transport of
`m`-pseudo-coherence along the closed immersion `X ⟶ T` (Stacks 09VA). The last of those rests on
the theory of pseudo-coherent complexes on a ringed space (Stacks 08CD, 08DN, 08E7), of which
this library currently has only the definitions, in
`library/Preliminaries/CohomologyOfSheaves/SheafLevel.lean`. The implication (2) ⇒ (1) of
Stacks 09VE is Stacks 09VD, which is blocked on the same lemma.

## References

* [The Stacks Project, Lemma 36.61.5 (09VE)](https://stacks.math.columbia.edu/tag/09VE)
* [The Stacks Project, Lemma 36.61.4 (09VD)](https://stacks.math.columbia.edu/tag/09VD)
* [The Stacks Project, Lemma 36.60.9 (09VA)](https://stacks.math.columbia.edu/tag/09VA)
* [The Stacks Project, Lemma 10.17.2 (01HT)](https://stacks.math.columbia.edu/tag/01HT)
-/

@[expose] public noncomputable section

open CategoryTheory MvPolynomial TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- For an affine scheme `X`, a finite family of global sections is a standard open cover of
`Spec Γ(X, ⊤)` exactly when the basic opens it defines cover `X`. Both sides say that the family
generates the unit ideal of `Γ(X, ⊤)`. -/
public theorem Scheme.isStandardOpenCoverOfSpectrum_iff_iSup_basicOpen_eq_top
    {X : Scheme.{u}} [IsAffine X] {n : ℕ} (g : Fin n → Γ(X, ⊤)) :
    PrimeSpectrum.IsStandardOpenCoverOfSpectrum g ↔ (⨆ j, X.basicOpen (g j)) = ⊤ := by
  rw [PrimeSpectrum.IsStandardOpenCoverOfSpectrum, PrimeSpectrum.IsStandardOpenCover,
    PrimeSpectrum.basicOpen_one, PrimeSpectrum.iSup_basicOpen_eq_top_iff,
    ← (isAffineOpen_top X).iSup_basicOpen_eq_self_iff (s := Set.range g), iSup_range']

end AlgebraicGeometry

end
