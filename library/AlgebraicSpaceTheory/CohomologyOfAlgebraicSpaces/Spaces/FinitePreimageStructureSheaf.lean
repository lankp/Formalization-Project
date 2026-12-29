/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePreimageStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineSurjectiveIndexChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteDirectImageCoherence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# The structure sheaf of the inverse image of a closed subspace under a finite surjection

Let `f : Y ⟶ X` be a finite surjective morphism of algebraic spaces over a scheme `S` with `X`
locally Noetherian, let `i : Z ⟶ X` be a closed immersion, let `Z' = Y ×_X Z` be the inverse
image of `Z` and let `f' : Z' ⟶ Z` be the induced morphism.  Then `𝒢 = f'_*𝒪_{Z'}` is a
coherent `𝒪_Z`-module whose support is all of `Z`.  This is Stacks 0GF7.

Coherence and the support are independent of each other and are proved separately: coherence
needs the finiteness of `f` and the local Noetherianity of `X`, and the support needs only the
surjectivity of `f`.

## Main results

* `AlgebraicGeometry.Space.one_ne_zero_structureRingSheaf_obj`: the ring of regular functions
  on a nonempty étale scheme chart of an algebraic space is not the zero ring.

## Implementation notes

The inverse image of `Z` is taken as an arbitrary cartesian square `IsPullback i' f' f i` of
algebraic spaces rather than as the chosen fibre product, so the two assertions apply to any
presentation of `Y ×_X Z`.

`𝒢` is the `𝒪_Z`-module `(modulePushforward f').obj 𝒪_{Z'}` of Stacks 03LU.  Its underlying
abelian sheaf is, on the nose, the one underlying the sheaf of rings `f'_*𝒪_{Z'}` of
Stacks 03G8, so the support of Stacks 04KA may be computed with the unit sections: a point of
an étale chart of `Z` lies over a point of the support exactly when the unit section of
`f'_*𝒪_{Z'}` does not vanish near it, which is
`AlgebraicGeometry.Space.pointsMap_mem_supportOfSheaf_iff`.  Vanishing of that unit section on
a chart `V` would make the ring of sections of `f'_*𝒪_{Z'}` over `V` the zero ring; the
sections over `V` are the limit of the sections of `𝒪_{Z'}` over the étale scheme charts of
`Z'` above `Z' ×_Z V`, so one such chart with a point already contradicts that, and
surjectivity of `f'` produces a point of `Z' ×_Z V` from a point of `V`.

Coherence is Stacks 07UH applied to the coherent module `𝒪_{Z'}`: `Z` is locally Noetherian
because a closed immersion is locally of finite type (Stacks 06ED and 04ZK), `Z'` is locally
Noetherian because `f'` is finite hence locally of finite type, the structure sheaf of a
locally Noetherian algebraic space is coherent (Stacks 07UB), and `f'` is finite by
Stacks 03ZS.  `AlgebraicGeometry.Space.isCoherent_modulePushforward_structureSheaf_preimage`
goes through `AlgebraicGeometry.Space.isCoherent_modulePushforward_of_isFinite`, which takes
the coherence on one surjective étale chart as the hypothesis `hchart`; the unconditional
version goes through `AlgebraicGeometry.Space.isCoherent_modulePushforward_of_isFinite'`
instead, in a module importing this one.

## References

* [Stacks Project, Lemma 69.17.1 (Tag 0GF7)](https://stacks.math.columbia.edu/tag/0GF7)
* [Stacks Project, Tag 07UH](https://stacks.math.columbia.edu/tag/07UH)
* [Stacks Project, Tag 07UB](https://stacks.math.columbia.edu/tag/07UB)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 04KC](https://stacks.math.columbia.edu/tag/04KC)
* [Stacks Project, Tag 04ZK](https://stacks.math.columbia.edu/tag/04ZK)
* [Stacks Project, Tag 03ZS](https://stacks.math.columbia.edu/tag/03ZS)
* [Stacks Project, Tag 03MH](https://stacks.math.columbia.edu/tag/03MH)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z Z' : AlgebraicSpaces B S hS}

attribute [local instance] pointTopology

/-! ### Nonvanishing of the unit section of a direct image of a structure sheaf -/

/-- The ring of regular functions on an étale scheme chart of an algebraic space which has a
point is not the zero ring: the germ at that point lands in a local ring. -/
theorem one_ne_zero_structureRingSheaf_obj (A : SmallEtale B S hS X.1)
    (w : ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj A))) :
    (1 : ToType ((structureRingSheaf B S hS X).obj.obj (op A))) ≠ 0 := by
  intro h
  have h' : (1 : Γ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS X.1).obj A), ⊤)) = 0 := h
  have h2 := congrArg (((BigFppfOver.toScheme B S hS).obj
    ((SmallEtale.toOver B S hS X.1).obj A)).presheaf.germ ⊤ w trivial) h'
  simp at h2

end AlgebraicGeometry.Space

end
