/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/SpectralSpaceLimit/CohomologyOnACofilteredLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Geometry.RingedSpace.SheafedSpace
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.Hom
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Cohomology on a cofiltered limit of spectral spaces: the encoding

For a compatible system of abelian sheaves on a cofiltered system of spectral spaces,
cohomology on the inverse limit should be the filtered colimit of cohomology at the stages,
both over the inverse image of a quasi-compact open at a fixed stage and globally.

This file sets up the statement of that assertion and proves the first inputs to it.  The
assertion itself is `SpectralAbelianSheafSystem.isIso_comparison` and
`SpectralAbelianSheafSystem.isIso_comparison_global`
(`Topology/Sheaves/Cohomology/SpectralSpaceLimit/ComparisonInEveryDegree.lean`).

## Main results

* `InjectiveResolution.descToComplex`: a map from an object into the zeroth term of a cochain
  complex of injective objects, killed by the first differential, extends to a map of complexes
  out of any injective resolution of that object.

## Implementation notes

A functor into abelian sheafed spaces encodes the additive transition maps and their identity
and composition laws.  A limiting cone in this category encodes both the inverse limit of
spaces and the sheaf `colim pᵢ⁻¹ Fᵢ`: a morphism over a projection is adjoint to a morphism
from the corresponding inverse-image sheaf, and the limit universal property is the colimit
universal property for these sheaves.

Cohomology is Mathlib's native `Sheaf.H'` on the original sheaf.  The hypotheses needed to
form it — `HasSheafify` for the site of opens and `HasExt` for the category of abelian sheaves
on it — are available from Mathlib: the site of opens of a topological space is small, so the
category of abelian sheaves on it is a Grothendieck abelian category, hence has enough
injectives and a well-behaved `Ext`.  No additional input about injectives of abelian sheaves
is required, and in particular nothing is taken from the statement of Tag 01DG.

`IsCohomologyMap` requires an actual lift to injective resolutions and an identification with
right-derived evaluation.  That specification is shown here to be satisfiable
(`exists_isCohomologyMap`), using that the pushforward of abelian sheaves preserves injective
objects, which in turn follows from left exactness of the inverse-image functor.

The identification `Sheaf.H' F p U ≅ ((sections X U).rightDerived p).obj F` of the native
`Ext`-valued cohomology with right-derived evaluation is
`DCAG.Cohomology.SpectralLimit.cohomologyIsoRightDerivedSections`
(in `StacksFrontier.Topology.Sheaves.Cohomology.SpectralSpaceLimit.NativeCohomologyCocones`), and
the uniqueness of the map specified by `IsCohomologyMap` is `IsCohomologyMap.eq`
(in `StacksFrontier.Topology.Sheaves.Cohomology.SpectralSpaceLimit.CohomologyMapUniqueness`), from
the homotopy uniqueness `CategoryTheory.InjectiveResolution.descHomotopy'` of a lift of an
injective resolution into a complex of injective objects.

## References

* [Stacks Project, Tag 0A37](https://stacks.math.columbia.edu/tag/0A37)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

universe u w v v'

namespace DCAG.Cohomology.SpectralLimit

/-! ### Lifting an injective resolution into a complex of injective objects -/

section Desc

/-- The degree-zero term of an injective resolution of `G`, as the target of the resolution
map `I.ι.f 0` out of the single complex.  Writing the source of `I.ι.f 0` in this shape is what
lets the `Mono (I.ι.f 0)` instance apply. -/
abbrev single₀X {C : Type u} [Category.{v} C] [Abelian C] (G : C) : C :=
  ((CochainComplex.single₀ C).obj G).X 0

/-- Auxiliary construction for `descToComplex`: the degree-zero component, obtained by
extending `g` along the monomorphism `I.ι.f 0`. -/
def descToComplexZero {C : Type u} [Category.{v} C] [Abelian C] {G : C}
    (I : InjectiveResolution G) (T : CochainComplex C ℕ) (hT : ∀ n, Injective (T.X n))
    (g : G ⟶ T.X 0) : I.cocomplex.X 0 ⟶ T.X 0 :=
  letI := hT 0
  Injective.factorThru (show single₀X G ⟶ T.X 0 from g) (I.ι.f 0)

/-- The degree-zero component of the lift extends `g` along the resolution. -/
@[reassoc]
theorem ι_comp_descToComplexZero {C : Type u} [Category.{v} C] [Abelian C] {G : C}
    (I : InjectiveResolution G) (T : CochainComplex C ℕ) (hT : ∀ n, Injective (T.X n))
    (g : G ⟶ T.X 0) :
    I.ι.f 0 ≫ descToComplexZero I T hT g = (show single₀X G ⟶ T.X 0 from g) :=
  have := hT 0
  Injective.comp_factorThru (show single₀X G ⟶ T.X 0 from g) (I.ι.f 0)

/-- Auxiliary construction for `descToComplex`: the degree-one component, obtained from
exactness of the resolution at degree zero. -/
def descToComplexOne {C : Type u} [Category.{v} C] [Abelian C] {G : C}
    (I : InjectiveResolution G) (T : CochainComplex C ℕ) (hT : ∀ n, Injective (T.X n))
    (g : G ⟶ T.X 0) (hg : g ≫ T.d 0 1 = 0) : I.cocomplex.X 1 ⟶ T.X 1 :=
  letI := hT 1
  I.exact₀.descToInjective (descToComplexZero I T hT g ≫ T.d 0 1)
    (show I.ι.f 0 ≫ descToComplexZero I T hT g ≫ T.d 0 1 = 0 by
      rw [ι_comp_descToComplexZero_assoc]
      exact hg)

/-- The degree-zero and degree-one components of the lift form a commutative square. -/
theorem descToComplexOne_comm {C : Type u} [Category.{v} C] [Abelian C] {G : C}
    (I : InjectiveResolution G) (T : CochainComplex C ℕ) (hT : ∀ n, Injective (T.X n))
    (g : G ⟶ T.X 0) (hg : g ≫ T.d 0 1 = 0) :
    descToComplexZero I T hT g ≫ T.d 0 1 =
      I.cocomplex.d 0 1 ≫ descToComplexOne I T hT g hg :=
  have := hT 1
  (I.exact₀.comp_descToInjective _ _).symm

/-- A map `g : G ⟶ T.X 0` into the zeroth term of a cochain complex of injective objects
which is killed by the first differential extends to a map of complexes out of any injective
resolution of `G`.  This is the comparison theorem for injective resolutions in the form
where only the *target* is required to consist of injective objects. -/
def descToComplex {C : Type u} [Category.{v} C] [Abelian C] {G : C}
    (I : InjectiveResolution G) (T : CochainComplex C ℕ) (hT : ∀ n, Injective (T.X n))
    (g : G ⟶ T.X 0) (hg : g ≫ T.d 0 1 = 0) : I.cocomplex ⟶ T :=
  CochainComplex.mkHom _ _ (descToComplexZero I T hT g) (descToComplexOne I T hT g hg)
    (descToComplexOne_comm I T hT g hg)
    (fun n p =>
      letI := hT (n + 2)
      have hp : I.cocomplex.d n (n + 1) ≫ p.2.1 ≫ T.d (n + 1) (n + 2) = 0 := by
        rw [← Category.assoc, ← p.2.2, Category.assoc, HomologicalComplex.d_comp_d,
          Limits.comp_zero]
      ⟨(I.exact_succ n).descToInjective (p.2.1 ≫ T.d (n + 1) (n + 2)) hp,
        ((I.exact_succ n).comp_descToInjective _ hp).symm⟩)

/-- The lift of `g` out of an injective resolution extends `g`. -/
@[reassoc]
theorem ι_comp_descToComplex {C : Type u} [Category.{v} C] [Abelian C] {G : C}
    (I : InjectiveResolution G) (T : CochainComplex C ℕ) (hT : ∀ n, Injective (T.X n))
    (g : G ⟶ T.X 0) (hg : g ≫ T.d 0 1 = 0) :
    I.ι.f 0 ≫ (descToComplex I T hT g hg).f 0 = (show single₀X G ⟶ T.X 0 from g) :=
  ι_comp_descToComplexZero I T hT g

end Desc

/-! ### Sections of an abelian sheaf and the specification of the maps on cohomology -/

/-- Sheafification is available after the coefficient universe has been enlarged. -/
instance hasSheafifyOpensMax (X : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{max u w} :=
  hasSheafifyEssentiallySmallSite.{_, _, _, _, max u w} _ _

/-- Pushforward of abelian sheaves along a continuous map is an additive functor. -/
instance {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{max u w} f).Additive := ⟨rfl⟩

end DCAG.Cohomology.SpectralLimit

end
