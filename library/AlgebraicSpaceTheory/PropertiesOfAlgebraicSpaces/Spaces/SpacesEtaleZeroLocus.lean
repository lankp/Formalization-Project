/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtaleZeroLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOpenOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureSheaf
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Preliminaries.Tags.StacksAttribute

/-!
# The zero locus of a section on the spaces-étale site of an algebraic space

Let `F` be an abelian sheaf on the spaces-étale site of an algebraic space `X` over `S` and
let `σ` be a section of `F` over an object `U` of that site. There is an open subspace `W` of
the algebraic space underlying `U` which is the largest one on which `σ` vanishes: it is the
subspace whose points are those lying in the image of some object of the site over `U` on
which `σ` restricts to zero. The same subspace is detected by restriction along an arbitrary
morphism of the site and by the germs of `σ` at the geometric points of `U`.

## Main definitions

* `AlgebraicGeometry.Space.SpacesEtale.zeroImages` is the set of points of `U` in the image
  of some object of the site over `U` on which the section vanishes, and
  `AlgebraicGeometry.Space.SpacesEtale.largestOpenZeroSubspace` is the open subspace of `U`
  it corresponds to.
* `AlgebraicGeometry.Space.SpacesEtale.openSubspaceObject` and
  `AlgebraicGeometry.Space.SpacesEtale.openSubspaceInclusion` read an open subspace of the
  algebraic space underlying an object of the site as an object of the site over it.

## Implementation notes

The topology on the point sets is `AlgebraicGeometry.Space.pointTopology`, installed as a
local instance; open subspaces are subfunctors, and the passage between an open subspace and
its point set is the order isomorphism of Tag 03BZ. Openness of the zero images is Tag 03IR:
every morphism of the spaces-étale site is étale by Tag 03FV, hence open on points, so the
zero images are a union of open ranges.

The restriction criterion is proved by covering: for the objects `g : Z ⟶ U` killing the
section, the fibre products `V ×_U Z` jointly cover any `V` whose image lies in the zero
images, because a point of `V` and a point of `Z` with the same image in `U` lift to a point
of the fibre product by Tag 03H4. Unlike on the small étale site, this family is already a
chosen covering family: the covering families of the spaces-étale site are all families
indexed at the universe of its objects. Separatedness of the sheaf then gives the vanishing.

Maximality uses `AlgebraicGeometry.Space.SpacesEtale.openSubspaceObject`: an open subspace of
the algebraic space underlying an object of the site is itself such an object, because an
open immersion is étale, so the restriction criterion applies to it directly.

The geometric-point clause is read in the stalk of Tag 04JZ, the colimit of the sections of
the sheaf over the étale neighbourhoods of the image geometric point. That colimit is
filtered because the category of étale neighbourhoods is cofiltered (Tag 04JW), so a germ
vanishes exactly when the section already vanishes on some neighbourhood; the two directions
are then the restriction criterion together with Tag 03IE, which factors the field-valued
point of `U` through the open subspace once its class lies in the point set.

## References

* [Stacks Project, Lemma 66.20.2 (Tag 04K9)](https://stacks.math.columbia.edu/tag/04K9)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 03IE](https://stacks.math.columbia.edu/tag/03IE)
* [Stacks Project, Tag 03IR](https://stacks.math.columbia.edu/tag/03IR)
* [Stacks Project, Tag 04JZ](https://stacks.math.columbia.edu/tag/04JZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

namespace SpacesEtale

/-- The algebraic space over `S` underlying an object of the spaces-étale site of `X`. -/
abbrev underlying (U : SpacesEtale B S hS X) : AlgebraicSpaces B S hS :=
  (toSpaces B S hS X).obj U

/-! ### Open subspaces of an object of the site -/

/-- An open subspace of the algebraic space underlying an object `U` of the spaces-étale site
of `X`, read as an object of that site: an open immersion is étale, so its composite with the
structure morphism of `U` is étale by Tag 03FT. -/
noncomputable def openSubspaceObject (U : SpacesEtale B S hS X)
    (W : {W : Subfunctor (underlying B S hS X U).1 // IsOpenSubspace B S hS W}) :
    SpacesEtale B S hS X :=
  ⟨Over.mk ((ObjectProperty.homMk W.1.ι :
      (⟨W.1.toFunctor, W.2.1⟩ : AlgebraicSpaces B S hS) ⟶ underlying B S hS X U) ≫ U.1.hom),
    isEtale_comp B S hS
      (isEtale_of_presheaf_etale B S hS (presheaf_etale_of_isOpenImmersion B S hS W.2.2))
      U.property⟩

/-- The inclusion of `AlgebraicGeometry.Space.SpacesEtale.openSubspaceObject` into the
ambient object of the spaces-étale site of `X`. -/
noncomputable def openSubspaceInclusion (U : SpacesEtale B S hS X)
    (W : {W : Subfunctor (underlying B S hS X U).1 // IsOpenSubspace B S hS W}) :
    openSubspaceObject B S hS X U W ⟶ U :=
  ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk W.1.ι) rfl)

end SpacesEtale

end AlgebraicGeometry.Space

end
