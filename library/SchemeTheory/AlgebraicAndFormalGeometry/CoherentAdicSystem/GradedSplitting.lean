/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/GradedSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Data.Finsupp.Weight
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.SubmoduleKernel
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.SingleHomology
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Shrink
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import Mathlib.RingTheory.ReesAlgebra
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The graded splitting of a coherent adic system

Let `I = (f₁, …, f_r)` be an ideal of a Noetherian ring `A` with `cd(A, I) = 1`, let `c ≥ 1` and
let `φ_j : I ^ c ⟶ A` split the inclusion of `I ^ c` into `I` against the generators, as supplied
by [Stacks, Tag 0EIA]. Let `X` be a Noetherian scheme over `Spec A`, let `(F_n)` be a coherent
adic system along `I · 𝒪_X` and let `F = lim F_n`. [Stacks, Tag 0EH6] produces, after enlarging
`c`, a unique graded `𝒪_X`-module map

`Φ_F : ⨁_{n ≥ 0} I ^ (n c) F ⟶ F[T₁, …, T_r]`

characterized by `Φ_F (g s) = Φ(g) s` for `g ∈ I ^ (n c)` and `s` a local section of `F`, where
`Φ` is the graded algebra map of [Stacks, Tag 0EIB].

This file states that characterization — `DCAG.Coherent.IsGradedSplitting` — and proves that it
determines `Φ_F` completely.

## Main definitions

* `DCAG.Coherent.baseSectionHom` — the ring map `A ⟶ Γ(X, U)` induced by `X ⟶ Spec A`.

## The unrestricted `@[stacks 0EH6]` is in `GradedSplittingCharts`

Only the uniqueness half of [Stacks, Tag 0EH6] is carried here, and the two tag attributes below
say so. The *existence* of `Φ_F` — with the enlargement of `c` it requires, and the identity that
`Φ_F` followed by `T_j ↦ f_j` is the inclusion `⨁ I ^ (n d) F ⟶ ⨁ I ^ n F` — is proved in
`StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicSystem/GradedSplittingCharts.lean`.
There
`DCAG.Coherent.exists_gradedSplitting` builds the map, and
`DCAG.Coherent.existsUnique_gradedSplitting` states the tag without restriction, combining that
existence with `gradedSplitting_unique` below.

The route taken there is the source's: reduce to an affine `X`, where [Stacks, Tag 087W] turns
`(F_n)` into a finite module `N` over the `I`-adic completion of `Γ(X, 𝒪_X)`, apply
[Stacks, Tag 0EIC] to `N` — available here as
`DCAG.ReesAlgebra.exists_unique_extendLinearMaps_module` — and glue the affine-local maps over
the charts of a finite affine cover, a single exponent `d` serving all of them.

## Implementation notes

The subsheaf `I ^ k F` is `DCAG.Algebraization.idealPowerMultiple`, the least subsheaf of `F`
containing `(I · 𝒪_X)(V) ^ k · Γ(F, V)` over every affine open `V`; this is the spelling the rest
of the coherent-adic-system material uses, and it does not need `F` to be quasi-coherent, which
matters because `F = lim F_n` is not.

Uniqueness is therefore *not* proved by computing the sections of `I ^ k F` over an affine open:
that computation (`DCAG.Algebraization.idealPowerMultiple_toSubmodule_obj_affine`) needs
quasi-coherence. Instead the locus where two maps `q, q' : I ^ k F ⟶ G` agree is turned into a
subsheaf of `F` — the pushforward `pushSubmodule` along the inclusion of the sectionwise kernel
of `q - q'` — and the affine-local universal property of `I ^ k F` is applied to that subsheaf.
This is why the hypothesis only has to mention products over affine opens.

A graded map is recorded by its component at each monomial `σ` of `T₁, …, T_r`, that component
being defined on the piece `I ^ (σ.degree · d) F`; the grading condition is then built into the
indexing instead of being a separate clause.

`AlgebraicGeometry.Scheme.Modules` is a `def`, so instance search does not unfold it to
`SheafOfModules X.ringCatSheaf` and the additive structure on morphisms is invisible at the
latter spelling. `asModules` names the sheaf of modules underlying a submodule at the
`X.Modules` spelling, which is what makes `q - q'` elaborate.

## References

* [Stacks Project, Tag 0EH6](https://stacks.math.columbia.edu/tag/0EH6)
* [Stacks Project, Tag 0EIA](https://stacks.math.columbia.edu/tag/0EIA)
* [Stacks Project, Tag 0EIB](https://stacks.math.columbia.edu/tag/0EIB)
* [Stacks Project, Tag 0EIC](https://stacks.math.columbia.edu/tag/0EIC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open DCAG.Algebraization DCAG.Cohomology.FormalFunctions
open scoped AlgebraicGeometry
open AlgebraicGeometry.SheafOfModules.Submodule (asModules)

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Coherent

/-! ### Sections and ideals coming from the base -/

/-- The ring map `A ⟶ Γ(X, U)` induced by a morphism `X ⟶ Spec A`. -/
public def baseSectionHom (A : Type u) [CommRing A] {X : Scheme.{u}}
    (fX : X ⟶ Spec (.of A)) (U : X.Opens) : A →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE (le_top (a := U))).op).hom.comp
    ((Scheme.ΓSpecIso (.of A)).inv ≫ fX.appTop).hom

/-- Over an affine open, the ideal of `I · 𝒪_X` is the ideal generated by the image of `I`. -/
public lemma baseIdealSheaf_ideal_eq_map (A : Type u) [CommRing A] (J : Ideal A)
    {X : Scheme.{u}} (fX : X ⟶ Spec (.of A)) (V : X.affineOpens) :
    (baseIdealSheaf A J fX).ideal V = Ideal.map (baseSectionHom A fX V.1) J := by
  rw [baseIdealSheaf_ideal, baseIdeal, Ideal.map_map]
  rfl

end DCAG.Coherent

end
