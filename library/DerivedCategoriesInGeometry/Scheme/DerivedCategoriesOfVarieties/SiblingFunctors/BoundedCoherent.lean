/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/SiblingFunctors/BoundedCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCoherent.Modules
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RegularBoundedCoherentPerfect
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.TriangulatedSubcategory

/-!
# Sibling functors between bounded coherent derived categories of schemes

Let `X` and `Y` be schemes. Two exact functors `D^b_Coh(𝒪_X) ⥤ D^b_Coh(𝒪_Y)` are *siblings* if
they are siblings in the sense of [Stacks, Tag 0FZT] for the abelian category `Coh(𝒪_X)`, read
through the identification `D^b(Coh(𝒪_X)) = D^b_Coh(𝒪_X)` of [Stacks, Tag 0FDB]. Since the
relation of [Stacks, Tag 0FZT] is a relation between exact functors out of the bounded derived
category of an abelian category, and `D^b_Coh(𝒪_X)` is not that category but the full subcategory
of `D(𝒪_X)` identified with it, the definition is the restriction of the two functors along the
comparison functor `D^b(Coh(𝒪_X)) ⥤ D^b_Coh(𝒪_X)` of [Stacks, Tag 0FDB]. This is
[Stacks, Tag 0FZZ].

On a regular scheme the perfect objects of `D(𝒪_X)` are exactly the objects of `D^b_Coh(𝒪_X)`, by
[Stacks, Tag 0FDC], and the tag applies the same terminology to exact functors
`D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)`. That reading is `AlgebraicGeometry.AreSiblingsPerfect`, obtained by
transporting such a pair of functors along the two inclusions coming from that identification.

## Main results

* `CategoryTheory.ObjectProperty.isTriangulated_ιOfLE`: the inclusion of a triangulated
  subcategory into a larger one is exact.

## Implementation notes

*The spellings.* `Coh(𝒪_X)` is `AlgebraicGeometry.SheafOfModules.CoherentModules X.ringCatSheaf`,
`D^b(Coh(𝒪_X))` is its bounded derived category, and `D^b_Coh(𝒪_X)` is the full subcategory of
`D(𝒪_X)` cut out by `AlgebraicGeometry.coherentInModules`, exactly as in the file proving
[Stacks, Tag 0FDB], whose local instance `CategoryTheory.HasDerivedCategory.standard` is
installed here too so that the two readings of the derived categories agree syntactically.

*The exactness of the comparison functor.* [Stacks, Tag 0FDB] is formalized as the functor
`AlgebraicGeometry.coherentToModulesDerivedBounded` together with the statement that it is an
equivalence on a Noetherian scheme. Composing it with the two functors of the definition requires
knowing that it is exact, which is not recorded there; it is proved here from the identity
`AlgebraicGeometry.coherentToModulesDerivedBounded_comp_ι`, which exhibits the comparison functor
followed by the fully faithful inclusion of `D^b_Coh(𝒪_X)` as the derived functor of the exact
inclusion `Coh(𝒪_X) ⥤ Mod(𝒪_X)` restricted to the bounded complexes.

*The hypotheses of the source that are not assumed.* The source states the definition for `X` and
`Y` of finite type over a field `k` and for `k`-linear exact functors. The sibling condition of
[Stacks, Tag 0FZT] refers only to the exact structure of the two functors, so neither the base
field nor `k`-linearity enters its expression, and neither is assumed here; the definition applies
verbatim to the source's situation. Noetherianity is likewise not needed to state the condition.
It is what makes the comparison functor of [Stacks, Tag 0FDB] an equivalence, hence what makes
restricting along it lose nothing, and it is assumed exactly where that is used:
`AlgebraicGeometry.AreSiblingsCoherent.objIso` and `AlgebraicGeometry.areSiblingsCoherent_iff`. A
scheme of finite type over a field is Noetherian, so it is in force in the source's situation.

*The regular case.* [Stacks, Tag 0FDC] is available as the pointwise equivalence
`DCAG.AlgebraicGeometry.PerfectCohomology.isPerfect_iff_isBoundedCoherent_of_isRegular`, for a
regular scheme with `CompactSpace`; `AlgebraicGeometry.perfectInModules_eq_derivedCategoryBBounded`
turns it into an equality of properties of objects, and the two functors
`CategoryTheory.ObjectProperty.ιOfLE` it produces move a pair of exact functors
`D_perf(𝒪_X) ⥤ D_perf(𝒪_Y)` to a pair `D^b_Coh(𝒪_X) ⥤ D^b_Coh(𝒪_Y)`. Those inclusions are exact
by `CategoryTheory.ObjectProperty.isTriangulated_ιOfLE`, proved here in general.

## References

* [Stacks Project, Tag 0FZZ](https://stacks.math.columbia.edu/tag/0FZZ)
* [Stacks Project, Tag 0FZT](https://stacks.math.columbia.edu/tag/0FZT)
* [Stacks Project, Tag 0FDB](https://stacks.math.columbia.edu/tag/0FDB)
* [Stacks Project, Tag 0FDC](https://stacks.math.columbia.edu/tag/0FDC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {P Q : ObjectProperty C} [P.IsTriangulated] [Q.IsTriangulated]

/-- The inclusion of a triangulated subcategory into a larger one commutes with the shift: it
does so after composition with the fully faithful inclusion of the larger subcategory, where it
becomes the inclusion of the smaller one. -/
noncomputable instance commShift_ιOfLE (h : P ≤ Q) : (ιOfLE h).CommShift ℤ :=
  Functor.CommShift.ofComp (ιOfLECompιIso h) ℤ

/-- The identification of the inclusion of a triangulated subcategory into a larger one, followed
by the inclusion of that larger one, with the inclusion of the smaller one is compatible with the
shift. -/
instance natTransCommShift_ιOfLECompιIso (h : P ≤ Q) :
    NatTrans.CommShift (ιOfLECompιIso h).hom ℤ :=
  Functor.CommShift.ofComp_compatibility _ _

/-- The inclusion of a triangulated subcategory into a larger one is exact: a triangle of the
smaller subcategory is distinguished exactly when its image in the ambient category is, and that
image is unchanged by the inclusion. -/
instance isTriangulated_ιOfLE (h : P ≤ Q) : (ιOfLE h).IsTriangulated :=
  (Functor.isTriangulated_iff_comp_right (ιOfLECompιIso h)).2 inferInstance

end CategoryTheory.ObjectProperty

end
