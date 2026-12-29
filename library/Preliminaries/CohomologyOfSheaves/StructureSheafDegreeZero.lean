/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/StructureSheafDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Homology.SingleHomology
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectLocalRep
public import Preliminaries.CohomologyOfSheaves.TriangleLemmas
public import Preliminaries.CohomologyOfSheaves.TrivialRange
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism

/-!
# The structure sheaf is relatively `0`-pseudo-coherent

Let `f : X ⟶ S` be a morphism of schemes locally of finite type. This file proves that `𝒪_X` is
relatively `0`-pseudo-coherent over `S` in the sense of Stacks 09UI, and deduces that the
comparison of Stacks 09VF and Stacks 09UJ at the structure sheaf —
`AlgebraicGeometry.RelativeStructureSheafComparison`, the comparison from which
`AlgebraicGeometry.pseudoCoherent_tfae_of_relativeComparison` derives the three-condition form of
Stacks 067Y — follows from its restriction to the *strictly negative* degrees, where
`AlgebraicGeometry.relativeStructureSheafComparison_of_nonpos` needs the degrees `m ≤ 0`.

That comparison is itself proved, with no hypotheses, in
`Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.StructureSheafComparison`, so Stacks 067Y is
unconditional and the reductions below locate the content of the comparison rather than reducing
an open problem.

The argument is local on the base and on the source, as the definition of Stacks 09UI is: over a
compatible pair of affine opens `U ⊆ f ⁻¹ᵁ V` one chooses a closed immersion `i : U ⟶ 𝔸ⁿ_V`, and
what has to be seen is that `Ri_*𝒪_U` is `0`-pseudo-coherent on `𝔸ⁿ_V`. Since `i` is a closed
immersion, `i_*` is exact, so `Ri_*𝒪_U` is the sheaf `i_*𝒪_U` placed in degree zero; and the
comorphism `𝒪_{𝔸ⁿ_V} ⟶ i_*𝒪_U` of a closed immersion is surjective, so that sheaf receives an
epimorphism from `𝒪_{𝔸ⁿ_V}` itself. A module which receives an epimorphism from a direct summand
of a finite free module is `0`-pseudo-coherent, the approximating strictly perfect complex being
the source of that epimorphism in degree zero.

## Main results

* `HomologicalComplex.epi_homologyMap_single_map`: the degree-`j` homology of the map of complexes
  concentrated in degree `j` induced by an epimorphism is an epimorphism.
* `StrictlyPerfect.isStrictlyPerfect_single`: a direct summand of a finite free module, placed in
  a single degree, is a strictly perfect complex.
* `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_singleFunctor_zero_of_exists_epi`: a sheaf
  of `𝒪_X`-modules which, locally on `X`, receives an epimorphism from a direct summand of a
  finite free module is `0`-pseudo-coherent as an object of the derived category.
* `AlgebraicGeometry.Scheme.Modules.epi_unitToPushforwardObjUnit`: for a closed immersion of
  schemes `i : Z ⟶ Y` the comorphism `𝒪_Y ⟶ i_*𝒪_Z` is an epimorphism of sheaves of modules.

## Implementation notes

The approximating complex required by Stacks 08CB lives on the open subspace produced by the
local condition, so the epimorphism it is built from is asked for on that subspace as well: the
hypothesis of
`AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_single_zero_of_exists_epi` quantifies
over points of `X` and produces, near each, a direct summand of a finite free module on the
restricted ringed space together with an epimorphism onto the restriction of the given module.
The comparison between "the complex concentrated in degree zero, restricted" and "the restriction,
placed in degree zero" is `HomologicalComplex.singleMapHomologicalComplex`; it is introduced
through a `have` carrying the reduced type, because the natural isomorphism's own type is phrased
with composites of functors and a goal mentioning it is then not type-correct at `implicit`
transparency, which makes `rw` fail.

Epimorphy of the comorphism of a closed immersion is not reproved here. Local surjectivity of the
comorphism as a map of sheaves of commutative rings is
`DCAG.ClosedImmersion.isLocallySurjective_c_toShHom`, and what is added is the passage to the
category of sheaves of modules: `SheafOfModules.unitToPushforwardObjUnit_val_app_apply` makes the
map on sections of `SheafOfModules.unitToPushforwardObjUnit` literally the map on sections of the
comorphism, so the two image sieves of `CategoryTheory.Presheaf.imageSieve` coincide and the
covering condition transfers unchanged; `DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective`
then gives the epimorphism.

All the ringed-space statements are at the `StrictlyPerfect.OXMod` spelling of the category of
modules, and `AlgebraicGeometry.Scheme.Modules.pushforward i` is definitionally
`SheafOfModules.pushforward i.toRingCatSheafHom`, so the structure-sheaf comorphism can be handed
directly to them. Writing the binders at that spelling, rather than at
`AlgebraicGeometry.Scheme.Modules`, is what lets instance synthesis for `HasDerivedCategory`
succeed here.

What the comparison asserts is exactly its negative range. In the degrees `m ≥ 0` both sides of
the comparison hold outright — the right-hand side by
`AlgebraicGeometry.isModuleRelativelyPseudoCoherentFrom_appLE_of_nonneg` and the left-hand side by
`AlgebraicGeometry.Scheme.Hom.isModulePseudoCoherentFrom_of_pos` together with
`AlgebraicGeometry.Scheme.Hom.isModulePseudoCoherentFrom_unit_zero` below — so the equivalence
there has no content, and each of the two implications between conditions (2) and (3) of
Stacks 067Y uses the comparison only in the degrees `m < 0`. No declaration here carries a
`stacks` tag: the statements about Stacks 067Y below are conditional, and the `067Y` tag sits on
the unconditional `AlgebraicGeometry.pseudoCoherent_tfae_three`.

## References

* [The Stacks Project, Lemma 36.60.1 (067Y)](https://stacks.math.columbia.edu/tag/067Y)
* [The Stacks Project, Definition 36.61.1 (09UI)](https://stacks.math.columbia.edu/tag/09UI)
* [The Stacks Project, Lemma 36.61.5 (09UJ)](https://stacks.math.columbia.edu/tag/09UJ)
* [The Stacks Project, Lemma 36.61.8 (09VF)](https://stacks.math.columbia.edu/tag/09VF)
* [The Stacks Project, Definition 20.46.4 (08CB)](https://stacks.math.columbia.edu/tag/08CB)
* [The Stacks Project, Definition 20.46.1 (08C4)](https://stacks.math.columbia.edu/tag/08C4)
* [The Stacks Project, Lemma 36.37.3 (0E2K)](https://stacks.math.columbia.edu/tag/0E2K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe v u d

namespace HomologicalComplex

/-- The map on degree-`j` homology induced by `g` placed in degree `j` is an epimorphism whenever
`g` is: the composite of `HomologicalComplex.single` with homology in degree `j` is isomorphic to
the identity functor, by `HomologicalComplex.homologyFunctorSingleIso`, and a functor isomorphic
to one preserving epimorphisms preserves them. -/
public theorem epi_homologyMap_single_map {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] [CategoryWithHomology C] {ι : Type*} [DecidableEq ι] (c : ComplexShape ι)
    (j : ι) {A B : C} (g : A ⟶ B) [Epi g] :
    Epi (homologyMap ((single C c j).map g) j) :=
  have : (single C c j ⋙ homologyFunctor C c j).PreservesEpimorphisms :=
    Functor.PreservesEpimorphisms.of_iso (homologyFunctorSingleIso C c j).symm
  Functor.map_epi (single C c j ⋙ homologyFunctor C c j) g

end HomologicalComplex

namespace StrictlyPerfect

/-- A direct summand of a finite free `𝒪_X`-module, placed in a single degree, is a strictly
perfect complex: its only possibly nonzero term is in that degree, and that term is the given
module. -/
public theorem isStrictlyPerfect_single {X : AlgebraicGeometry.RingedSpace.{u, u}}
    {D : OXMod.{u, u} X} (hD : IsDirectSummandOfFiniteFree D) (j : ℤ) :
    IsStrictlyPerfect
      ((HomologicalComplex.single (OXMod.{u, u} X) (ComplexShape.up ℤ) j).obj D) where
  bounded := Set.Finite.subset (Set.finite_singleton j) fun i hi =>
    Classical.byContradiction fun h => hi (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)
  directSummand i := by
    by_cases h : i = j
    · subst h
      exact isDirectSummandOfFiniteFree_of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i D) hD
    · exact isDirectSummandOfFiniteFree_of_isZero
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)

/-- The structure sheaf, as a module over itself, is a direct summand of a finite free module: it
is a retract of `𝒪_X^{⊕1}` through the inclusion of and the projection onto the single summand. -/
public theorem isDirectSummandOfFiniteFree_structureModule
    (X : AlgebraicGeometry.RingedSpace.{u, u}) : IsDirectSummandOfFiniteFree (structureModule X) :=
  (isDirectSummandOfFiniteFree_iff_retract _).mpr
    ⟨1, ⟨⟨biproduct.ι (fun _ : Fin 1 => structureModule X) 0,
      biproduct.π (fun _ : Fin 1 => structureModule X) 0,
      biproduct.ι_π_self (fun _ : Fin 1 => structureModule X) 0⟩⟩⟩

end StrictlyPerfect

namespace AlgebraicGeometry.RingedSpace

open StrictlyPerfect

/-- A sheaf of `𝒪_X`-modules which, locally on `X`, receives an epimorphism from a direct summand
of a finite free module is `0`-pseudo-coherent in degree zero: as a complex concentrated in degree
zero it satisfies the local condition of Stacks 08CB for `m = 0`.

Near a point, the source of the given epimorphism placed in degree zero is the strictly perfect
approximation. Above degree zero both complexes vanish, so the map on homology there is an
isomorphism between zero objects; in degree zero the map on homology is the given epimorphism, by
`HomologicalComplex.epi_homologyMap_single_map`, followed by the identification of the restriction
of a complex concentrated in degree zero with the restriction placed in degree zero. -/
public theorem isPseudoCoherentComplexFrom_single_zero_of_exists_epi
    {X : RingedSpace.{u, u}} (B : OXMod.{u, u} X)
    (h : ∀ x : X.carrier, ∃ W : Opens X.carrier, x ∈ W ∧
      ∃ A : OXMod.{u, u} (X.restrict W.isOpenEmbedding), IsDirectSummandOfFiniteFree A ∧
        ∃ q : A ⟶ (restrictModules X W).obj B, Epi q) :
    IsPseudoCoherentComplexFrom
      ((HomologicalComplex.single (OXMod.{u, u} X) (ComplexShape.up ℤ) 0).obj B) 0 := by
  intro x
  obtain ⟨W, hxW, A, hA, q, hq⟩ := h x
  have hiso : (HomologicalComplex.single (OXMod.{u, u} (X.restrict W.isOpenEmbedding))
        (ComplexShape.up ℤ) 0).obj ((restrictModules X W).obj B) ≅
      restrictComplex
        ((HomologicalComplex.single (OXMod.{u, u} X) (ComplexShape.up ℤ) 0).obj B) W :=
    ((HomologicalComplex.singleMapHomologicalComplex (restrictModules X W)
      (ComplexShape.up ℤ) 0).app B).symm
  refine ⟨W, hxW, (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj A,
    isStrictlyPerfect_single hA 0,
    (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map q ≫ hiso.hom, ?_, ?_⟩
  · intro j hj
    refine (HomologicalComplex.isZero_single_obj_homology _ _ _ _ (by lia)).isIso ?_ _
    exact HomologicalComplex.isZero_homology_of_isZero_X _ _
      ((restrictModules X W).isZero_obj
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by lia)))
  · rw [HomologicalComplex.homologyMap_comp]
    have := HomologicalComplex.epi_homologyMap_single_map (ComplexShape.up ℤ) 0 q
    exact epi_comp _ _

/-- An object of the derived category of `𝒪_X`-modules concentrated in degree zero is
`0`-pseudo-coherent as soon as the sheaf it is concentrated at receives, locally on `X`, an
epimorphism from a direct summand of a finite free module.

The representing complex is the sheaf placed in degree zero, which
`AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_single_zero_of_exists_epi` shows is
`0`-pseudo-coherent as a complex. -/
public theorem isPseudoCoherentFrom_singleFunctor_zero_of_exists_epi
    {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u, u} X)] (B : OXMod.{u, u} X)
    (h : ∀ x : X.carrier, ∃ W : Opens X.carrier, x ∈ W ∧
      ∃ A : OXMod.{u, u} (X.restrict W.isOpenEmbedding), IsDirectSummandOfFiniteFree A ∧
        ∃ q : A ⟶ (restrictModules X W).obj B, Epi q) :
    IsPseudoCoherentFrom ((DerivedCategory.singleFunctor (OXMod.{u, u} X) 0).obj B) 0 :=
  ⟨(HomologicalComplex.single (OXMod.{u, u} X) (ComplexShape.up ℤ) 0).obj B,
    isPseudoCoherentComplexFrom_single_zero_of_exists_epi B h,
    ⟨eqToIso (DerivedCategory.Q_obj_single_obj (OXMod.{u, u} X) 0 B)⟩⟩

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] HasDerivedCategory.standard

/-- **The comorphism of a closed immersion of schemes is surjective, in the category of sheaves of
modules.** For a closed immersion `i : Z ⟶ Y` the canonical map `𝒪_Y ⟶ i_*𝒪_Z` is an
epimorphism of `𝒪_Y`-modules.

An epimorphism of sheaves of modules is a locally surjective morphism of the underlying presheaves
of abelian groups, and the map on sections of `SheafOfModules.unitToPushforwardObjUnit` is the map
on sections of the comorphism, whose local surjectivity is
`DCAG.ClosedImmersion.isLocallySurjective_c_toShHom`; the image sieves of
`CategoryTheory.Presheaf.imageSieve` are therefore the same sieves and the covering condition
transfers. -/
public theorem epi_unitToPushforwardObjUnit {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] :
    Epi (SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom) :=
  DCAG.SheafOfModules.EpiMono.epi_of_isLocallySurjective _
    ⟨fun {V} s ↦ (DCAG.ClosedImmersion.isLocallySurjective_c_toShHom i).imageSieve_mem (U := V) s⟩

end AlgebraicGeometry.Scheme.Modules

end
