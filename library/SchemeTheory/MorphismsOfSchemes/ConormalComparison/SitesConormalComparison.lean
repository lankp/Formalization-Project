/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalComparison/SitesConormalComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AlgebraPullbackQcoh.MateStalk
public import SchemeTheory.MorphismsOfSchemes.Conormal.Stalk
public import SchemeTheory.Divisors.ImmersionStalk
public import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.StalkMap
public import Preliminaries.SheavesOfModules.ConormalSheafStalk
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.ModulesOnSites.Tensor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.Double
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.Sheaves.LocallySurjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The conormal comparison

Let `i : Z ⟶ X` be an immersion of schemes.  Two constructions of `ℐ/ℐ²` are attached to it.

* The **geometric** one, `DCAG.Conormal.conormalSheaf i`: the immersion factors as the closed
  immersion `L = i.liftCoborder : Z ⟶ i.coborderRange` followed by an open immersion, and the
  conormal sheaf is the module pullback along `L` of the ideal sheaf of `L`.
* The **sites** one, `DCAG.Sites.Conormal.conormalSheaf` of the structural homomorphism
  `i^{-1}𝒪_X ⟶ 𝒪_Z` of sheaves of commutative rings on the Zariski site of `Z`: the sheaf
  associated to the presheaf `U ↦ I(U)/I(U)²`, for `I` the kernel of that homomorphism.  This is
  the sheaf occurring in degree `-1` of the naive cotangent complex of `i`.

This file constructs the canonical comparison morphism from the first to the second.

## Route

The only thing to see is that the composite
`𝒪_{i.coborderRange}(V) ⟶ (i^{-1}𝒪_X)(L ⁻¹ᵁ V) ⟶ 𝒪_Z(L ⁻¹ᵁ V)`
of the adjunction unit with the structural homomorphism is the map on sections induced by `L`:
the first factor is pinned by
`DCAG.AlgebraPullbackQcoh.germ_comp_inverseImageStructureMap` and the comparison with `L` by
Mathlib's `AlgebraicGeometry.liftCoborder_app`.  A section of the ideal sheaf of `L` is
therefore carried into the kernel ideal, and a scalar is carried to the scalar it has to act as,
so the conormal classes of the images assemble into a morphism `ℐ ⟶ L_*(I/I²)`, whose adjoint
transpose along the module pullback–pushforward adjunction is the comparison.

For the isomorphy, the two stalks at `z : Z` are cotangent modules of two ideals: the kernel `J`
of `𝒪_{i.coborderRange, L z} ⟶ 𝒪_{Z,z}` on the geometric side
(`DCAG.Conormal.conormalSheafStalkEquivCotangent`) and the kernel `I_z` of
`(i^{-1}𝒪_X)_z ⟶ 𝒪_{Z,z}` on the sites side
(`DCAG.Sites.Conormal.conormalSheafStalkLinearEquiv`), and both identifications are pinned on
the germs of conormal classes.  The comparison of local rings
`(i^{-1}𝒪_X)_z ≅ 𝒪_{i.coborderRange, L z}` carries `I_z` onto `J`, so it induces a bijection of
the two cotangent modules, and the comparison morphism is that bijection read through the two
identifications.  A morphism of sheaves of modules on a space which is bijective on every stalk
is an isomorphism (`AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap`).

## Implementation notes

The sites-level objects are introduced by reducible abbreviations whose types are *ascribed* at
the `CategoryTheory.Sheaf (Opens.grothendieckTopology …)` spelling rather than the
`TopCat.Sheaf` one.  This is not cosmetic: the two spellings carry different, definitionally
equal, `TopologicalSpace` instances on the carrier, so a `Presheaf.IsLocallySurjective`
instance stated at one of them is invisible to instance search at the other.  The whole
sites-level API of `StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence` takes local
surjectivity as an instance, so the ascription is what makes that API usable here at all.

Sections of the ideal sheaf of `L` over an open `V` of `i.coborderRange` are, after
`DCAG.Conormal.idealSection`, sections of `𝒪_{i.coborderRange}` over `V`, which *are*
sections of `𝒪_X` over `i.coborderRange.ι ''ᵁ V` on the nose (Mathlib's
`AlgebraicGeometry.Scheme.Opens.toScheme_presheaf_obj` is `rfl`).  No transport along that
identification is needed and none is inserted.

Every proof is written as a chain of `Eq.trans` and `congrArg` rather than with `rw`.  This is
forced: the structure sheaf of a scheme carries two definitionally equal spellings of its site,
and goals mixing them are not type-correct at `implicit` transparency, which is the
transparency `rw` builds its motive at.

## References

* [Stacks Project, Tag 01R2](https://stacks.math.columbia.edu/tag/01R2)
* [Stacks Project, Tag 08TL](https://stacks.math.columbia.edu/tag/08TL)
* [Stacks Project, Tag 0FV2](https://stacks.math.columbia.edu/tag/0FV2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

noncomputable section

namespace DCAG.Conormal.Sites

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

/-! ### The germ formula for the stalk of the inverse image of the structure sheaf -/

variable [IsImmersion i]

/-- The ideal sheaf of the canonical closed factor `i.liftCoborder` of an immersion: the sheaf
whose module pullback along that factor is the geometric conormal sheaf. -/
abbrev idealSheafLift := DCAG.ClosedImmersion.idealSheaf i.liftCoborder.toLRSHom.toShHom

end DCAG.Conormal.Sites

end

end
