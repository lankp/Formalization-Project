/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Uniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.CanonicalBifunctorComparison
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOnSites.DerivedTensor.Associativity

/-!
# The derived tensor product is unique, with all of its structure

Let `(C, O)` be a ringed site.  A derived tensor product on `D(Mod(O))` in the sense of Stacks
06YU is a bifunctor together with its comparisons with the ordinary total tensor complex, and
this development hands its consumers two, each a construction made opaque with
`irreducible_def`: the one indexed by the ringed site,
`DCAG.SheafOfModules.canonicalDerivedTensorProduct`, and the one indexed by the structure
sheaf, `DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct`.  A statement proved
over one of them is unavailable over the other until they are identified.

`AlgebraicGeometry.RingedSite.derivedTensorFunctorIso` identifies the two *bifunctors*.  This
file proves that the identification is compatible with everything else a derived tensor product
carries, so that a statement transported across it keeps its meaning:

* the two-sided and the two one-sided K-flat comparisons with the total tensor complex;
* the canonical map `toTensor` to the total tensor complex, for **arbitrary** complexes, which
  is the datum that pins the bifunctor down as the *derived* tensor product;
* the associativity constraint of [Stacks, Tag 0FPT];
* the commutativity constraint and both unit constraints of [Stacks, Tag 0FPT].

Everything is proved for an arbitrary pair of derived tensor products over one structure sheaf,
the comparison being
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.tensorIso`; the statements about
`AlgebraicGeometry.RingedSite.derivedTensorFunctorIso` are that comparison at the two canonical
choices.

## Main definitions

* `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.tensorIso`: the canonical isomorphism
  `T.tensor ≅ T'.tensor` between the bifunctors of two derived tensor products over the same
  structure sheaf.

## Main results

* `…DerivedTensorProduct.tensorIso_hom_app_app`: on a pair of K-flat complexes the comparison is
  the two K-flat comparisons, `T.comparison ≫ T'.comparison⁻¹`.
* `…DerivedTensorProduct.tensorIso_refl`, `…tensorIso_trans`, `…tensorIso_symm`: the comparison
  of a derived tensor product with itself is the identity, the comparisons compose, and
  exchanging the two derived tensor products inverts the comparison.  So the family is a genuine
  canonical identification and not merely a choice of isomorphism for each pair.
* `…DerivedTensorProduct.comp_toTensor_of_comp_comparison`: **a bifunctor isomorphism compatible
  with the K-flat comparisons is compatible with the canonical map to the total tensor complex at
  every pair of complexes**, K-flat or not.  This is the one step with mathematical content: the
  canonical map is characterized by its naturality together with its values on K-flat
  representatives (Stacks 0FPH), and the proof runs that characterization through a pair of
  K-flat resolutions.
* `…DerivedTensorProduct.tensorIso_hom_app_app_comp_toTensor`,
  `…_comp_comparison`, `…_comp_comparisonRight`, `…_comp_comparisonLeft`: the comparison is
  compatible with all four maps to the total tensor complex.
* `…DerivedTensorProduct.tensorIso_hom_app_app_comp_braidingIso`,
  `…_comp_rightUnitIso`, `…_comp_leftUnitIso`: compatibility with the commutativity constraint
  and with both unit constraints.
* `AlgebraicGeometry.RingedSite.derivedTensorFunctorIso_eq_tensorIso` and the
  `derivedTensorObjIso_*` corollaries: the same statements for the comparison of the two
  canonical derived tensor products of the library.

## Implementation notes

**At what generality the bridge is stated, exactly.**  The site's object, morphism, structure
sheaf and module universes are all one `u` and the site is small, i.e.
`X : AlgebraicGeometry.RingedSite.{u, u, u}` with the `SmallCategory` instance coming from
`X.category`; the derived category's own hom universe `d` is free, as `HasDerivedCategory.{d}`.
This is *not* a restriction imposed here: it is the generality of the right-hand side.
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct` is defined only at a small site with all
four universes tied to one `u`, because its existence theorem rests on
`DCAG.SheafOfModules.KFlatResolution.exists_kFlatResolution`, which pins the ring universe to
the site's hom universe.  `DCAG.SheafOfModules.canonicalDerivedTensorProduct` is available
more generally — at a `RingedSite.{c, u, u}` with the object universe `c` free — and the bridge
says nothing at `c ≠ u`, for the simple reason that there is nothing on the other side to bridge
to.  The two compatibilities with the commutativity and unit constraints carry one further
pinning, `CategoryTheory.HasDerivedCategory.standard` in place of `HasDerivedCategory.{d}`,
inherited from `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.braidingIso` and
`rightUnitIso`, which are stated there because `AlgebraicGeometry.RingedSite.kFlatModel` is.

**Where the content is.**  Three of the compatibilities are formal consequences of the value on
K-flat pairs: the one-sided comparisons and the commutativity and unit constraints are built
from `comparison`, `comparisonRight` and the bifunctor's own action, so moving the comparison
across them is naturality plus the K-flat value.  The compatibility with `toTensor` is not: at a
pair of arbitrary complexes neither side is computed by anything, and the identification has to
be propagated from a pair of K-flat resolutions, which is `comp_toTensor_of_comp_comparison`.

**The associator.**  Both associators are the associator of
`DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal`, re-seated onto the respective bifunctor
by `CategoryTheory.MonoidalCategory.reseat`.  So their compatibility is a statement about two
re-seatings of one monoidal structure, with no reference to derived categories, and it is proved
in that generality as `CategoryTheory.MonoidalCategory.reseat_associator_comparison`.  The unit
isomorphisms of the two re-seatings play no part — the associator of `reseatStruct` does not
mention them — so they are allowed to differ there.

That lemma is the companion of `CategoryTheory.MonoidalCategory.reseat_associativity` and belongs
beside it in `Preliminaries.Categories.Monoidal.Reseat`; it is stated here instead only because
that module sits near the bottom of the import graph, so adding a declaration to it re-checks
every one of its transitive importers.  Anyone with two re-seatings of one monoidal structure
should use this lemma rather than prove it again, and its natural home
is `Reseat`.

**Why the two canonical choices are not merged instead.**  They are elements of two distinct Lean
types, `DCAG.SheafOfModules.DerivedTensorProduct` at a bundled ringed site and
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct` at a bare sheaf of rings, each with its
own development; the implementation notes of
`Preliminaries.CohomologyOnSites.DerivedTensor.Interface` record why neither can be
deleted in favour of the other.  The field-by-field reading
`AlgebraicGeometry.RingedSite.derivedTensorProductDatumOfSite` turns a site-indexed one into a
sheaf-indexed one, and that is what lets every statement here be proved once, over the
sheaf-indexed structure.

**No Stacks tag is claimed.**  Both sides are the derived tensor product of Stacks 06YU, which is
formalized and tagged, and the constraints are those of [Stacks, Tag 0FPT], tagged where they are
constructed.  What this file adds is the compatibility of an identification internal to the
development, which neither tag asserts.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPH](https://stacks.math.columbia.edu/tag/0FPH)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.KFlatBifunctor

universe v u d

/-! ### The comparison of two derived tensor products -/

namespace DCAG.DerivedTensor.RingedSite.DerivedTensorProduct

open DCAG.SheafOfModules.DerivedMonoidal

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

attribute [local instance] DCAG.SheafOfModules.DerivedMonoidal.kFlatQ_isLocalization
  DCAG.SheafOfModules.DerivedMonoidal.kFlatQLeft_isLocalization

section OverAStructureSheaf

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
  [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (Modules R)]
  [(DCAG.SheafOfModules.Tensor.sheafTensor R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor R).obj M).Additive]
  [∀ (K L : CochainComplex (Modules R) ℤ),
    HomologicalComplex.HasMapBifunctor K L (DCAG.SheafOfModules.Tensor.sheafTensor R)
      (ComplexShape.up ℤ)]

private theorem aux_comp_inv_hom {D : Type*} [Category D] {W X Y Z : D} (a : W ⟶ X) (e : Y ≅ X)
    (f : X ⟶ Z) : (a ≫ e.inv) ≫ e.hom ≫ f = a ≫ f := by
  rw [Category.assoc, Iso.inv_hom_id_assoc]

/-- **The canonical comparison of the bifunctors of two derived tensor products** over one
structure sheaf.  Both descend the total tensor complex of K-flat complexes along the same
localization, by `DCAG.SheafOfModules.DerivedMonoidal.derivedBifunctorTensorIso`, so each is
isomorphic to `CochainComplex.KFlatBifunctor.derivedBifunctor` and hence to the other. -/
def tensorIso (T T' : DerivedTensorProduct R) : T.tensor ≅ T'.tensor :=
  (derivedBifunctorTensorIso R T).symm ≪≫ derivedBifunctorTensorIso R T'

/-- **On a pair of K-flat complexes the comparison is the two K-flat comparisons.**  Both derived
tensor products compute the total tensor complex there, and the comparison is the composite of
the one with the inverse of the other. -/
theorem tensorIso_hom_app_app (T T' : DerivedTensorProduct R)
    (K L : CochainComplex (Modules R) ℤ)
    (hK : DCAG.SheafOfModules.KFlat R K) (hL : DCAG.SheafOfModules.KFlat R L) :
    ((tensorIso R T T').hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) =
      (T.comparison K L hK hL).hom ≫ (T'.comparison K L hK hL).inv := by
  have hL' : CochainComplex.KFlatBifunctor.KFlat (curriedTensor (Mod R)) L := hL
  have hiso : ((derivedBifunctorTensorIso R T).app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      CochainComplex.KFlatBifunctor.comparisonRight (curriedTensor (Mod R)) K L hL' ≪≫
        (T.comparison K L hK hL).symm :=
    Iso.ext (derivedBifunctorTensorIso_hom_app_app R T K L hK hL)
  have hinv : ((derivedBifunctorTensorIso R T).inv.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      (T.comparison K L hK hL).hom ≫
        (CochainComplex.KFlatBifunctor.comparisonRight (curriedTensor (Mod R)) K L hL').inv :=
    congrArg (fun i : _ ≅ _ => i.inv) hiso
  have hom' : ((derivedBifunctorTensorIso R T').hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) =
      (CochainComplex.KFlatBifunctor.comparisonRight (curriedTensor (Mod R)) K L hL').hom ≫
        (T'.comparison K L hK hL).inv :=
    derivedBifunctorTensorIso_hom_app_app R T' K L hK hL
  change ((derivedBifunctorTensorIso R T).inv.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) ≫
      ((derivedBifunctorTensorIso R T').hom.app (DerivedCategory.Q.obj K)).app
        (DerivedCategory.Q.obj L) = _
  rw [hinv, hom']
  exact aux_comp_inv_hom _ _ _

/-- **The comparison carries the K-flat comparison of one derived tensor product to that of the
other.** -/
theorem tensorIso_hom_app_app_comp_comparison (T T' : DerivedTensorProduct R)
    (K L : CochainComplex (Modules R) ℤ)
    (hK : DCAG.SheafOfModules.KFlat R K) (hL : DCAG.SheafOfModules.KFlat R L) :
    ((tensorIso R T T').hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
        (T'.comparison K L hK hL).hom = (T.comparison K L hK hL).hom := by
  rw [tensorIso_hom_app_app, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-! ### The canonical map to the total tensor complex -/

/-- **An isomorphism of the two bifunctors compatible with the K-flat comparisons is compatible
with the canonical maps to the total tensor complex, at an arbitrary pair of complexes.**

Neither factor is assumed K-flat, so neither `toTensor` is computed by anything; what makes the
statement available is that the canonical map is determined by its naturality together with its
values on K-flat representatives, as in the proof of [Stacks, Tag 0FPH]
(`toTensor_eq_of_resolutions`).  The proof propagates the identification from a pair of K-flat
resolutions `P ⟶ K`, `N ⟶ L`, which exist by Stacks 06YS. -/
theorem comp_toTensor_of_comp_comparison (T T' : DerivedTensorProduct R)
    (α : T.tensor ≅ T'.tensor)
    (hα : ∀ (K L : CochainComplex (Modules R) ℤ)
        (hK : DCAG.SheafOfModules.KFlat R K)
        (hL : DCAG.SheafOfModules.KFlat R L),
      (α.hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
        (T'.comparison K L hK hL).hom = (T.comparison K L hK hL).hom)
    (K L : CochainComplex (Modules R) ℤ) :
    (α.hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫ T'.toTensor K L =
      T.toTensor K L := by
  obtain ⟨P, p, hP₀, hp⟩ := exists_kFlat_quasiIso R K
  obtain ⟨N, q, hN₀, hq⟩ := exists_kFlat_quasiIso R L
  have hP : DCAG.SheafOfModules.KFlat R P := hP₀
  have hN : DCAG.SheafOfModules.KFlat R N := hN₀
  have : IsIso (DerivedCategory.Q.map p) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
  have : IsIso (DerivedCategory.Q.map q) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 hq
  have hPN : (α.hom.app (DerivedCategory.Q.obj P)).app (DerivedCategory.Q.obj N) ≫
      T'.toTensor P N = T.toTensor P N := by
    rw [T'.toTensor_eq_comparison P N hP hN, hα P N hP hN,
      T.toTensor_eq_comparison P N hP hN]
  refine (cancel_epi ((T.tensor.obj (DerivedCategory.Q.obj K)).map
    (DerivedCategory.Q.map q))).1 ?_
  refine (cancel_epi ((T.tensor.map (DerivedCategory.Q.map p)).app
    (DerivedCategory.Q.obj N))).1 ?_
  rw [T.toTensor_naturality p q, ← hPN, NatTrans.app_naturality_assoc,
    NatTrans.naturality_app_assoc, T'.toTensor_naturality p q]
  exact (Category.assoc _ _ _).symm

/-- **The comparison is compatible with the canonical maps to the total tensor complex**, at
every pair of complexes. -/
theorem tensorIso_hom_app_app_comp_toTensor (T T' : DerivedTensorProduct R)
    (K L : CochainComplex (Modules R) ℤ) :
    ((tensorIso R T T').hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
        T'.toTensor K L = T.toTensor K L :=
  comp_toTensor_of_comp_comparison R T T' (tensorIso R T T')
    (tensorIso_hom_app_app_comp_comparison R T T') K L

end OverAStructureSheaf

end DCAG.DerivedTensor.RingedSite.DerivedTensorProduct

end
