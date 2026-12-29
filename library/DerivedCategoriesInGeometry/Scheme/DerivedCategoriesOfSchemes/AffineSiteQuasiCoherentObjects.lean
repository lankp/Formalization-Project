/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineSiteQuasiCoherentObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianObjects
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianObjectsTriangulatedSubcategory
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.QuasiCoherentCohomologyUnderFlatRestrictions
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.QuasiCoherentModulesAndAffines

/-!
# Quasi-coherent objects in the derived category of the small affine site

Let `S` be a scheme. Write `S_{affine, Zar}` for its small affine Zariski site — the affine
opens of `S` with the standard Zariski coverings — and `S_affine` for the same category with the
chaotic topology, both carrying the sheaf of global functions `T ↦ Γ(T, 𝒪_T)` as structure
sheaf. Stacks 0GZZ asserts canonical exact equivalences between the five triangulated categories
`D_QCoh(𝒪_S)`, `D_QCoh(S_Zar, 𝒪)`, `D_QCoh(S_{affine, Zar}, 𝒪)`, `D_QCoh(S_affine, 𝒪)` and
`QC(S_affine, 𝒪)`.

This file proves the comparison of the last two. For an arbitrary morphism `U ⟶ V` of affine
opens the restriction homomorphism `Γ(V, 𝒪_V) ⟶ Γ(U, 𝒪_U)` is flat, because such a morphism is
an open immersion of affine schemes; so the criterion of Stacks 0GZR applies on the chaotic
site and identifies the two subcategories of `D(S_affine, 𝒪)` on the nose.

## Main definitions

* `CategoryTheory.ObjectProperty.equivOfEq`: equal object properties cut out equivalent full
  subcategories.
* `DCAG.ModulesOnACategory.QuasiCoherentCohomology.derivedQuasiCoherentEquivQC`: the
  equivalence `D_QCoh(𝒪) ≌ QC(𝒪)` on a ringed site with the chaotic topology and flat
  restriction homomorphisms.

## Main results

* `DCAG.ModulesOnACategory.QuasiCoherentCohomology.isQC_eq_hasQuasicoherentCohomology`:
  Stacks 0GZR read as an equality of object properties of `D(𝒪)` rather than as a pointwise
  `iff`.

## Implementation notes

On the chaotic site the two subcategories of `D(𝒪)` are *equal*, not merely equivalent, so the
comparison functor is the one induced by the inclusion of object properties and the exactness
of the equivalence needs no separate argument: the statement
`smallAffineChaoticDerivedQuasiCoherentEquivQC_functor_comp_ι` exhibits the equivalence as a
commuting triangle over the ambient `D(S_affine, 𝒪)`, which is what "canonical exact
equivalence" amounts to here, since the two inclusion functors are the same functor.

The comparison quantifies over a `BaseChangeData` on the structure sheaf, as `IsQC` itself does;
`smallAffineChaoticBaseChangeData` exhibits one, so the quantification is not empty. It is only
exhibited for a scheme in `Scheme.{0}`, because derived base change is constructed in this
library only over a structure sheaf with values in `RingCat.{0}`, and the sections of the
structure sheaf of the small affine site of a scheme in `Scheme.{u}` lie in `Type u`. The
triangulatedness of the two subcategories has the same provenance, through Stacks 0GYW, and so
carries the same restriction.

Flatness of the restriction homomorphisms is where the geometry enters. A morphism of the small
Zariski site of `S` is a morphism over `S` between two schemes whose structure morphisms to `S`
are open immersions, so it is an open immersion by
`CategoryTheory.MorphismProperty.of_postcomp`; between affine objects it is therefore a flat
morphism of affine schemes, and `AlgebraicGeometry.Scheme.Hom.flat_appTop` turns that into
flatness of the map on global sections. The structure sheaf of the small affine Zariski site is
literally `(S_{affine, Zar})ᵒᵖ ⥤ CommRingCat`, `T ↦ Γ(T, 𝒪_T)`, so the identification of its
restriction maps with `Scheme.Hom.appTop` holds by definition.

## Coverage limits

Only the comparison of (4) and (5) is proved. Of the five categories of Stacks 0GZZ, four have
library counterparts: `D_QCoh(𝒪_S)` and `D_QCoh(S_Zar, 𝒪)` as
`DerivedCategoryB.derivedCategoryB` of `SheafOfModules.isQuasicoherentOnSite` over
`Scheme.ringCatSheaf` and over `AlgebraicGeometry.SmallZariski.structureSheaf`, the latter also
as `(smallZariskiRingedSite B S hS).ringSheaf`; `D_QCoh(S_{affine, Zar}, 𝒪)` over
`AlgebraicGeometry.smallAffineZariskiRingedSite`; and `D_QCoh(S_affine, 𝒪)` and
`QC(S_affine, 𝒪)` as the two object properties compared here.

The three remaining comparisons are not proved and nothing here is stated about them.

* (1) and (2) rest on Descent, Remark 03FG — available as
  `AlgebraicGeometry.smallZariskiModuleEquiv` — together with Descent, Proposition 03DX, which
  this development does not have; see the coverage note of
  `library/SchemeTheory/Descent/QuasiCoherentModulesAndAffines.lean`.
* (2) and (3) need clause (6) of Stacks 03DM, that quasi-coherence of a sheaf of modules is
  intrinsic to the ringed topos. Only clauses (4), (5) and (7) are proved, in
  `library/Preliminaries/ModulesOnSites/Sheaf/ModuleTypesUnderEquivalence.lean`; the
  equivalence of ringed topoi itself is available, as
  `AlgebraicGeometry.SmallAffineZariski.ringedToposHom`.
* (3) and (4) need Stacks 07A8, the comparison of a weak Serre subcategory across a change of
  topology, which this development does not have.

The triangulated structure is supplied for (4) and (5) only, and only for a scheme in
`Scheme.{0}`, through Stacks 0GYW. For (1), (2) and (3) it rests on quasi-coherent modules
forming a weak Serre subcategory, Stacks 01LA, which this development does not have, and
nothing is claimed about it here.

## References

* [Stacks Project, Tag 0GZZ](https://stacks.math.columbia.edu/tag/0GZZ)
* [Stacks Project, Tag 0GZR](https://stacks.math.columbia.edu/tag/0GZR)
* [Stacks Project, Tag 0GYV](https://stacks.math.columbia.edu/tag/0GYV)
* [Stacks Project, Tag 0GYW](https://stacks.math.columbia.edu/tag/0GYW)
* [Stacks Project, Tag 0GZW](https://stacks.math.columbia.edu/tag/0GZW)
* [Stacks Project, Tag 020T](https://stacks.math.columbia.edu/tag/020T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.ModulesOnACategory.QuasiCoherentEquivalence

universe w u v r

namespace CategoryTheory.ObjectProperty

/-- Two equal object properties cut out the same full subcategory: both functors are the
inclusion of object properties, which is the identity on the underlying objects and
morphisms. -/
def equivOfEq {C : Type u} [Category.{v} C] {P Q : ObjectProperty C} (h : P = Q) :
    P.FullSubcategory ≌ Q.FullSubcategory where
  functor := ιOfLE (le_of_eq h)
  inverse := ιOfLE (le_of_eq h.symm)
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end CategoryTheory.ObjectProperty

namespace DCAG.ModulesOnACategory.QuasiCoherentCohomology

open AlgebraicGeometry

/-- `D_QCoh(𝒪) ⊆ D(𝒪)`, the objects of the derived category all of whose cohomology sheaves are
quasi-coherent, read as an object property rather than as a predicate. -/
abbrev qcohCohomologyProperty (X : RingedSite.{u, v, r}) :
    ObjectProperty (DMod.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :=
  hasQuasicoherentCohomology.{w} X

/-- `QC(𝒪) ⊆ D(𝒪)` of Stacks 0GYV, read as an object property rather than as a predicate. -/
abbrev isQCProperty {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ RingCat.{r}}
    (bc : BaseChangeData.{w} O) : ObjectProperty (DMod.{w} O) :=
  fun K ↦ IsQC.{w} bc K

/-- **Stacks 0GZR as an equality of subcategories.** On a ringed site with the chaotic topology
whose restriction homomorphisms are flat, the object property cutting out `QC(𝒪) ⊆ D(𝒪)` and the
object property cutting out `D_QCoh(𝒪) ⊆ D(𝒪)` are the same property. -/
theorem isQC_eq_hasQuasicoherentCohomology (X : RingedSite.{u, v, r}) (hX : X.J = ⊥)
    (hflat : ∀ {U V : X.Cᵒᵖ} (a : V ⟶ U), RingHom.Flat (X.O.obj.map a).hom)
    (bc : BaseChangeData.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :
    isQCProperty.{w} bc = qcohCohomologyProperty.{w} X :=
  funext fun K ↦ propext (isQC_iff_hasQuasicoherentCohomology.{w} X hX hflat bc K)

/-- **The comparison `D_QCoh(𝒪) ≌ QC(𝒪)`.** On a ringed site with the chaotic topology whose
restriction homomorphisms are flat, the derived category with quasi-coherent cohomology is
equivalent to the category of quasi-coherent objects of Stacks 0GYV. -/
def derivedQuasiCoherentEquivQC (X : RingedSite.{u, v, r}) (hX : X.J = ⊥)
    (hflat : ∀ {U V : X.Cᵒᵖ} (a : V ⟶ U), RingHom.Flat (X.O.obj.map a).hom)
    (bc : BaseChangeData.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O).obj) :
    (qcohCohomologyProperty.{w} X).FullSubcategory ≌ QC.{w} bc :=
  ObjectProperty.equivOfEq (isQC_eq_hasQuasicoherentCohomology.{w} X hX hflat bc).symm

end DCAG.ModulesOnACategory.QuasiCoherentCohomology

end
