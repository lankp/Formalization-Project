/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Residual
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Maps

/-!
# GL26 Lemma 2.9: derived fibres and support (independence of the representative)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §2.2
(`sec:preliminaries_stacks_support`):

* **Lemma 2.9** (`lem:support_is_cohomological_for_finite_type_cohomology`): let `X` be a
  Noetherian algebraic space and `E ∈ D_qc(X)` with coherent cohomology.  Then `Supp(E)` is the
  set of `p ∈ |X|` with `Li^*E ≇ 0` for a representative `i` of `p`; "in fact, this is
  independent of the representative".

**What is proved** is the last clause, the independence of the representative, and for every
`E ∈ D_qc(X)` on every algebraic space (`isZero_pull_iff_of_point_eq`): if `x` and `y` represent the
same point, `Lx^*E ≅ 0` iff `Ly^*E ≅ 0`.  Hence the set of `p` with `Li^*E ≇ 0` for *some*
representative `i` of `p` is the set of `p` with `Li^*E ≇ 0` for *every* representative
(`derivedFibreSupport_eq`), the set GL26's statement refers to.

**The equality** `Supp(E) = {p : Li^*E ≇ 0}` itself is proved on an affine étale chart in
`AlgebraicSpace/DerivedCategoriesOfSpaces/Points/DerivedFibreSupport.lean`
(`DCAG.AlgebraicSpace.supp_eq_derivedFibreSupport`), from Iyengar–Lipman–Neeman,
Lemma A.1 (on a Noetherian ring, a prime lies in the support of a complex with finitely generated
cohomology iff the derived fibre there is nonzero), which is formalized in
`AlgebraicSpace/DerivedCategoriesOfSpaces/Points/DerivedNakayama.lean`
(`isZero_extendScalars_residueField_iff`);
AxiomMath has the derived Nakayama lemma for pseudo-coherent complexes (Stacks 068U, 068V); here `E`
need not be bounded above.

## Main definitions

* `DCAG.AlgebraicSpace.derivedFibreSupport`: the points `p ∈ |X|` with `Li^*E ≇ 0` for
  some representative `i` of `p`.

## Main results

* `DCAG.AlgebraicSpace.hom_eq_fieldMap_comp`: if `r` dominates `x` along `a`, then `r = a
  ≫ x` as morphisms of algebraic spaces.
* `DCAG.AlgebraicSpace.isFlatHom_fieldMap`: a morphism between spectra of fields is flat.
* `DCAG.AlgebraicSpace.isSurjective_fieldMap`: a morphism between spectra of fields is
  surjective.
* `DCAG.AlgebraicSpace.isZero_pull_iff_of_point_eq`: Lemma 2.9, independence of the
  representative (`lem:support_is_cohomological_for_finite_type_cohomology`, last clause): if `x`
  and `y` represent the same point of `|X|`, then `Lx^*E ≅ 0` iff `Ly^*E ≅ 0`, for every `E ∈
  D_qc(X)`.
* `DCAG.AlgebraicSpace.derivedFibreSupport_eq_of_iso`: isomorphic objects of `D(X)` have
  the same derived-fibre support.
* `DCAG.AlgebraicSpace.supp_eq_of_iso`: isomorphic objects have the same support.
* `DCAG.AlgebraicSpace.derivedFibreSupport_eq`: for `E ∈ D_qc(X)`, "`Li^*E ≇ 0` for some
  representative" and "for every representative" of `p` agree (from
  `isZero_pull_iff_of_point_eq`).

## Implementation notes

The proof uses AxiomMath's `class_eq_class_iff` (Stacks 03BU).

### Formal statements

* `Supp(E)` is `supp X E`
  (`AlgebraicSpace/DerivedCategoriesOfSpaces/DerivedCategory/Defs.lean`);
  representatives, `|X|` and "Noetherian" are those of
  `library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Notions.lean`;
  `Li^*` is `AlgebraicSpace.pull`.
* "Coherent cohomology" is: every `Hʲ(E)` is coherent (`AlgebraicSpace.coh`).

The proofs use AxiomMath's
`AlgebraicGeometry.Space.preservesFiniteLimits_modulePullback_of_isFlat_hom`,
`AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq_of_isFlat`,
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero` (through Lemma 2.14) and
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`.

## References

* [GL26] Lemmas 2.9 and 2.14.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03BU, 068U, 068V, 08F4, 0D6D.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.AlgebraicSpace


universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Morphisms of field spectra -/

section FieldMaps

variable {X : AlgebraicSpaces B S hS}

/-- If `r` dominates `x` along `a`, then `r = a ≫ x` as morphisms of algebraic spaces. -/
theorem hom_eq_fieldMap_comp {x r : Representative X}
    (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1)
    (ha : X.1.map a.op x.value = r.value) : r.hom = fieldMap a ≫ x.hom := by
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, Representative.hom_hom, Representative.hom_hom, ← ha]
  exact (yonedaEquiv_symm_map a.op x.value)

/-- A morphism between spectra of fields is flat. -/
theorem isFlatHom_fieldMap {x r : Representative X}
    (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) : IsFlatHom (fieldMap a) :=
  holdsOnEveryEtaleChart_yoneda_map B S hS AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget a
    (inferInstanceAs (Flat (_ : Spec (.of r.carrier) ⟶ Spec (.of x.carrier))))

/-- A morphism between spectra of fields is surjective. -/
theorem isSurjective_fieldMap {x r : Representative X}
    (a : r.siteObject B S hS X.1 ⟶ x.siteObject B S hS X.1) :
    IsSurjective B S hS (fieldMap a).hom :=
  ptsMap_fieldSpace_surjective (hk := x.contained) (σ := x.toBase) (fieldMap a)

end FieldMaps

/-! ### Independence of the representative -/

section Independence

/-- If `r` dominates `x`, then `Lx^*E ≅ 0` iff `Lr^*E ≅ 0`, for `E ∈ D_qc(X)`. -/
theorem isZero_pull_iff_of_dominates {X : AlgebraicSpaces B S hS} (E : D B S hS X)
    (hE : Dqc X E) {x r : Representative X}
    (h : FieldValuedPoint.Dominates B S hS X.1 r x) :
    IsZero ((pull x.hom).obj E) ↔ IsZero ((pull r.hom).obj E) := by
  obtain ⟨a, ha⟩ := h
  have e : (pull r.hom).obj E ≅ (pull (fieldMap a)).obj ((pull x.hom).obj E) := by
    rw [hom_eq_fieldMap_comp a ha]
    exact ((smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS (fieldMap a) x.hom).app E).symm
  constructor
  · intro hx
    exact (isZero_pull_obj (fieldMap a) hx).of_iso e
  · intro hr
    exact AlgebraicSpace.isZero_of_isZero_pull_of_isFlat_of_isSurjective (fieldMap a)
        (isFlatHom_fieldMap a)
      (isSurjective_fieldMap a) _
        (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS x.hom E
        hE) (hr.of_iso e.symm)

/-- **Lemma 2.9, independence of the representative**
(`lem:support_is_cohomological_for_finite_type_cohomology`, last clause): if `x` and `y`
represent the same point of `|X|`, then `Lx^*E ≅ 0` iff `Ly^*E ≅ 0`, for every `E ∈ D_qc(X)`.
It holds without `X` Noetherian and without coherent cohomology; it implies the printed statement.

Source statement: Let $X$ be a Noetherian algebraic space and $E\in D_{\operatorname{qc}}(X)$ have
coherent cohomology. Then $\operatorname{Supp}(E)$ coincides with the $p\in |X|$ such that
$\mathbf{L}i^\ast E \not\cong 0$ where $i$ is a representative of $p$; in fact, this is independent
of the representative. -/
@[paper GL26 "lem:support_is_cohomological_for_finite_type_cohomology" "(last claim)"]
theorem isZero_pull_iff_of_point_eq {X : AlgebraicSpaces B S hS} (E : D B S hS X) (hE : Dqc X E)
    {x y : Representative X} (hxy : x.point = y.point) :
    IsZero ((pull x.hom).obj E) ↔ IsZero ((pull y.hom).obj E) := by
  obtain ⟨r, hrx, hry⟩ := (FieldValuedPoint.class_eq_class_iff B S hS X.1 x y).1 hxy
  exact (isZero_pull_iff_of_dominates E hE hrx).trans
    (isZero_pull_iff_of_dominates E hE hry).symm

/-! ### The derived-fibre support -/

/-- The points `p ∈ |X|` with `Li^*E ≇ 0` for some representative `i` of `p`. -/
def derivedFibreSupport (X : AlgebraicSpaces B S hS) (E : D B S hS X) : Set (Pts X) :=
  {p | ∃ x : Representative X, x.Represents p ∧ ¬ IsZero ((pull x.hom).obj E)}

/-- Isomorphic objects of `D(X)` have the same derived-fibre support. -/
theorem derivedFibreSupport_eq_of_iso {X : AlgebraicSpaces B S hS} {E E' : D B S hS X}
    (e : E ≅ E') : derivedFibreSupport X E = derivedFibreSupport X E' := by
  ext p
  exact exists_congr fun x ↦ and_congr_right fun _ ↦
    not_congr ((pull x.hom).mapIso e).isZero_iff

/-- Isomorphic objects have the same support. -/
theorem supp_eq_of_iso {X : AlgebraicSpaces B S hS} {E E' : D B S hS X} (e : E ≅ E') :
    supp X E = supp X E' :=
  Set.iUnion_congr fun j ↦ supportOfSheaf_eq_of_iso B S hS X
    ((DerivedCategory.homologyFunctor _ j).mapIso e)

/-- For `E ∈ D_qc(X)`, "`Li^*E ≇ 0` for some representative" and "for every representative" of `p`
agree (from `isZero_pull_iff_of_point_eq`). -/
theorem derivedFibreSupport_eq {X : AlgebraicSpaces B S hS} (E : D B S hS X) (hE : Dqc X E) :
    derivedFibreSupport X E =
      {p | ∀ x : Representative X, x.Represents p → ¬ IsZero ((pull x.hom).obj E)} := by
  ext p
  constructor
  · rintro ⟨x, hx, hne⟩ y hy hz
    exact hne ((isZero_pull_iff_of_point_eq E hE (hx.trans hy.symm)).2 hz)
  · intro h
    obtain ⟨x, hx⟩ := Representative.exists_represents p
    exact ⟨x, hx, h x hx⟩

end Independence

end DCAG.AlgebraicSpace
