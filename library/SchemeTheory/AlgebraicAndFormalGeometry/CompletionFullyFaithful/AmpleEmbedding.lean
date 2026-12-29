/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CompletionFullyFaithful/AmpleEmbedding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualFiniteLocallyFree
public import SchemeTheory.Divisors.Reflexive.DualMap
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk
public import Preliminaries.SheavesOfModules.ReflexiveHull.LocalKernelPresentation
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFirstVariable
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import SchemeTheory.PropertiesOfSchemes.AmpleLocalGeneration.FromExtension
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleDualEvaluation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import Preliminaries.SheavesOfModules.InvertibleBridge.Basic
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.PushforwardCoherent
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.StalkTensorRing
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat

/-!
# A finite locally free module embeds in a complex of high twists of an ample module

Let `X` be a locally Noetherian scheme carrying an ample invertible module `L`, and let `ℰ` be a
finite locally free `𝒪_X`-module. For every bound `N` there are degrees `p, q ≥ N`, finite index
sets, and an exact sequence

`0 → ℰ → ((L^{⊗ -p})^{⊕ ιp})^∨ → ((L^{⊗ -q})^{⊕ ιq})^∨`

whose first map is moreover *universally* injective: it stays a monomorphism after pullback along
any morphism of schemes. The two duals are finite direct sums of `L^{⊗ p}` and of `L^{⊗ q}`.

This is the claim made, and left to the reader, in the proof of the implication (2) ⇒ (3) of
[Stacks, Tag 0EKP].

## Implementation notes

The source dualises a surjection `(L^{⊗ -p})^{⊕ r} ↠ ℰ^∨` and repeats the construction on the
cokernel. Here the second step is taken on the *kernel* `𝒦` of that surjection instead, which
avoids having to know that the cokernel of the dualised map is finite locally free: a surjection
`(L^{⊗ -q})^{⊕ s} ↠ 𝒦` makes the three-term complex
`(L^{⊗ -q})^{⊕ s} → (L^{⊗ -p})^{⊕ r} → ℰ^∨` exact at the middle, and left exactness of
`SheafHom(-, 𝒪_X)` on a right exact sequence — [Stacks, Tag 0GMY], available as
`DCAG.SheafOfModules.InternalHom.ringedSite_sheafInternalHomMapLeft_exact_of_exact_epi` — gives
the displayed sequence without any finiteness hypothesis on `𝒦` beyond the quasi-coherence and
finite type needed to apply ampleness to it, which hold because `𝒦` is coherent.

Exactness of the middle term is read off the kernel sequence of the surjection: precomposing the
kernel inclusion with an epimorphism does not change exactness, by
`CategoryTheory.ShortComplex.exact_iff_of_epi_of_isIso_of_mono`.

The first map of the displayed sequence is `ℰ ⟶ ℰ^∨∨ ⟶ ((L^{⊗ -p})^{⊕ r})^∨`, whose first leg is
invertible because a coherent finite locally free module on a locally Noetherian scheme is
reflexive.

## References

* [Stacks Project, Tag 0EKP](https://stacks.math.columbia.edu/tag/0EKP)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 0GMY](https://stacks.math.columbia.edu/tag/0GMY)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Ample DCAG.AlgebraicGeometry.ReflexiveModules

noncomputable section

universe u

namespace DCAG.Algebraization

attribute [local instance] DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {X : Scheme.{u}}

/-! ### Finite local freeness of a finite direct sum of twists -/

/-- A tensor power of an ample invertible module is finite locally free. -/
public theorem isFiniteLocallyFree_tensorPowModule (L : X.Modules) [IsInvertibleModule X L]
    (n : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf)
      (tensorPowModule X L n) :=
  have : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2
      (tensorPowModule X L n) :=
    DCAG.InvertibleBridge.algebraicGeometryIsInvertible_of_stacksIsInvertible
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (R := X.ringCatSheaf) (tensorPowModule X L n) 1 :=
    DCAG.SheafRankOne.isFiniteLocallyFreeOfRank_one_of_isInvertible_scheme X _
  AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ 1

end DCAG.Algebraization

end

end
