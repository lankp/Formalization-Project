/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentAdicExactnessLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoherentAdicSystem
public import Mathlib.CategoryTheory.Limits.Shapes.NormalMono.Basic

/-!
# Exactness of coherent adic systems on an algebraic space is étale local at the lowest level

Let `F` be an algebraic space over a scheme `S` and let `𝓘 ⊆ 𝒪_F` be a sheaf of ideals on its
small étale ringed site.  This file reduces exactness in the category `Coh(F, 𝓘)` of coherent
adic systems of `AlgebraicGeometry.Space.CoherentAdicSystems` to a condition on an étale
covering, at the single lowest level of the systems.

The reduction has two steps.  Exactness of a short complex is the vanishing of the homology
object of any of its left homology data, equivalently the surjectivity of the induced morphism
from the first term onto the cycles.  That is a surjectivity statement in `Coh(F, 𝓘)`, so
`AlgebraicGeometry.Space.epi_iff_epi_app_zero` — Stacks 08B3 — turns it into surjectivity of a
single morphism of `𝒪_F`-modules, the component at the lowest level.  Surjectivity of a morphism
of `𝒪_F`-modules is in turn local surjectivity for the small étale topology
(`DCAG.SheafOfModules.EpiMono.epi_iff_isLocallySurjective`): every section of the target over
an étale chart is, after restriction along the arrows of some étale covering of that chart, in
the image.

## Implementation notes

The system is indexed by `ℕᵒᵖ` and is zero-indexed, as in
`AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoherentAdicSystem`: the term at `n` is the
Stacks source's
`E_{n + 1}`, so the "lowest level" below is `Opposite.op 0`.

### Where the tag for Stacks 089P sits, and what the hypotheses are

Part (2) of Stacks 089P asserts that exactness in `Coh(X, 𝓘)` may be checked étale locally, for
`X` a Noetherian algebraic space, meaning that a short complex whose restriction to each member
of an étale covering is exact is itself exact.  **That part is not proved here**: it is
`AlgebraicGeometry.Space.exact_iff_forall_exact_coherentAdicRestrictToChart` of
`StacksFrontier.AlgebraicGeometry.Spaces.CoherentAdicEtaleExactnessReflection`, and carries the tag
in the form
`AlgebraicGeometry.Space.exact_iff_forall_exact_coherentAdicChartRestriction` of
`StacksFrontier.AlgebraicGeometry.Spaces.CoherentAdicInverseImageIdeal`.  What is proved here is the
criteria below; with the Noetherian data supplied they become
`AlgebraicGeometry.Space.exact_iff_isLocallySurjective_coherentAdicCycleLift_app_zero` and
`AlgebraicGeometry.Space.exact_iff_exists_covering_coherentAdicCycleLift_app_zero` of
`StacksFrontier.AlgebraicGeometry.Spaces.CoherentAdicEtaleLocalExactness`: a different test, local
surjectivity of the morphism onto the kernel taken in `Coh(X, 𝓘)`, which is étale local but is
not the reflection statement.  Part (1) of 089P, that `Coh(X, 𝓘)` is abelian, is
`AlgebraicGeometry.Space.abelian_coherentAdicSystems`.

The criteria below are stated with the short complex *having homology*, and with a left homology
datum, as hypotheses.  Neither is a gap: on a Noetherian algebraic space with `𝓘` quasi-coherent
`Coh(F, 𝓘)` is abelian, by
`AlgebraicGeometry.Space.abelian_coherentAdicSystems` in
`StacksFrontier.AlgebraicGeometry.Spaces.CoherentAdicAbelian`, and in a
`CategoryTheory.Abelian` category `CategoryTheory.ShortComplex.HasHomology` is automatic and the
kernel of the second morphism provides the datum.  They are kept as hypotheses here so that the
criteria themselves carry no Noetherian data; discharging them is what the file named above does.
The same remark applies to
`AlgebraicGeometry.Space.leftHomologyDataOfIsCoherentAdicSystemKernel`, which was the only source
of a homology datum before the kernel of
`StacksFrontier.AlgebraicGeometry.Spaces.CoherentAdicKernelObject` existed.

The hypothesis is absent at the right end, where exactness of `E ⟶ G ⟶ 0` is surjectivity of the
first morphism and no kernel is involved.  At the left end exactness of `0 ⟶ G ⟶ H` is
injectivity of the second morphism, and a monomorphism of `Coh(F, 𝓘)` is still not known to be
injective level by level — the abelian structure does not make it so, and the implementation
notes of `StacksFrontier.AlgebraicGeometry.Spaces.CoherentAdicNormalMono` say why — so only the
implication from a levelwise condition is available there.

The local condition is not the restriction of the complex to an étale chart.  The restriction
functor is `AlgebraicGeometry.Space.restrictToChartSchemeFunctor`, and nothing here says it is
exact or that it reflects exactness jointly over a covering family; the reflection, at the level
of `Coh` and over affine charts, is the business of
`StacksFrontier.AlgebraicGeometry.Spaces.CoherentAdicEtaleExactnessReflection` and not of this file.
What replaces it is local surjectivity of one morphism of `𝒪_F`-modules, which is the content of
surjectivity on the small étale site and needs no comparison of sites at all: the objects of the
small étale site of `F` *are* its étale charts, so a condition quantified over them and over
covering sieves of them is already an étale local condition.  Only the lowest level of the
systems is tested.  But this is a different statement from the source's, not a reformulation of
it: the test is local surjectivity of a morphism onto the cycles rather than exactness of a
restricted complex, and neither is known here to imply the other.

Vanishing of a morphism, by contrast, is chartwise with no hypothesis whatever: the objects of the
small étale site *are* the charts, so a morphism of `𝒪_F`-modules is zero as soon as it kills
every section over every chart.  This is what the scheme-level
`DCAG.Coherent.hom_eq_zero_of_restrictFunctor_map_eq_zero_system` has to prove from an open
covering.

## References

* [Stacks Project, Tag 089P](https://stacks.math.columbia.edu/tag/089P)
* [Stacks Project, Tag 08B3](https://stacks.math.columbia.edu/tag/08B3)
* [Stacks Project, Tag 087X](https://stacks.math.columbia.edu/tag/087X)
* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (𝓘 : (SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).Submodule)

/-! ### Surjectivity in `Coh(F, 𝓘)` is étale local -/

/-- A morphism of `𝒪_F`-modules is surjective exactly when every section of its target over an
étale chart lifts along the arrows of some étale covering of that chart. -/
theorem modules_epi_iff_exists_covering {M N : Modules.{u, u} B S hS F hF} (φ : M ⟶ N) :
    Epi φ ↔ ∀ (U : SmallEtale B S hS F) (s : N.val.obj (op U)),
      ∃ T : Sieve U, T ∈ SmallEtale.topology B S hS F U ∧
        ∀ ⦃V : SmallEtale B S hS F⦄ (g : V ⟶ U), T g →
          ∃ t : M.val.obj (op V), φ.val.app (op V) t = N.val.map g.op s := by
  refine ⟨fun _ U s => DCAG.SheafOfModules.EpiMono.exists_covering_of_epi φ s, fun h =>
    DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective φ ⟨fun {U} s => ?_⟩⟩
  obtain ⟨T, hT, hlift⟩ := h U s
  exact (SmallEtale.topology B S hS F).superset_covering (fun _ g hg => hlift g hg) hT

end AlgebraicGeometry.Space

end
