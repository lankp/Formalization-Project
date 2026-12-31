/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/Duals.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; names of modules. It was
changed by Pat Lank in 2026.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforward
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Preliminaries.ModulesOnSites.Presheaf.SheafInternalHomFirstVariable
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.ModulesOnSites.Sheaf.TensorHomAdjunction
public import Preliminaries.CohomologyOnSites.Perfect.LocalModels
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectComplexes
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexIntoASingleComplex
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.Categories.Limits.CoproductSingleSupport
import Preliminaries.Tags.StacksAttribute

/-!
# Duals of perfect objects on a ringed site

Let `(C, O)` be a ringed site. The **dual** of an object `K` of `D(O)` is `K^∨ = RSheafHom(K, O)`,
the derived internal Hom into the structure sheaf placed in degree zero
(`AlgebraicGeometry.RingedSite.derivedDual`). If `K` is perfect then so is `K^∨`.

Perfectness is local, so it suffices to produce a strictly perfect model of `K^∨` above a covering
of each object of the site; over a member `V` of a covering on which `K` is modelled by a strictly
perfect complex `E` of `O|_V`-modules, the dual is modelled by the internal Hom complex
`SheafHom(E, O|_V)`, whose degree-`n` term is the dual `Hom(E^{-n}, O|_V)` of a direct summand of a
finite free module and hence again a direct summand of a finite free module.

Two further properties of the dual of a perfect object are in other files: `K` is its own bidual, by
`AlgebraicGeometry.RingedSite.isIso_derivedBidual_of_isPerfect`, and
`M ⊗^L_O K^∨ ≅ RSheafHom_O(K, M)`, by `AlgebraicGeometry.RingedSite.derivedDualTensorSheafHomIso`.

## Main results

* `AlgebraicGeometry.RingedSite.isDirectSummandOfFiniteFree_internalHomSheaf_unit`: the dual
  `Hom_O(M, O)` of a direct summand of a finite free `O`-module is again one.
* `AlgebraicGeometry.RingedSite.isStrictlyPerfect_sheafHomComplex_structureSheaf`: the internal
  Hom complex `SheafHom(E, O[0])` of a strictly perfect complex is strictly perfect.
* `AlgebraicGeometry.RingedSite.restrictStructureSheafComplexIso`: the restriction of the
  structure sheaf complex to a slice is the structure sheaf complex of the slice.
* `AlgebraicGeometry.RingedSite.isPerfect_derivedDual`: the dual of a perfect object is perfect.

## Implementation notes

By `AlgebraicGeometry.RingedSite.strictlyPerfectHomDegreeIso` the `n`-th term of `SheafHom(E, F)`
is `∐_q Hom(E^{-q}, F^{n-q})`. For `F = O[0]` only the summand `Hom(E^{-n}, O)` is nonzero.

The dual of a finite free module is computed with the monoidal closed structure on sheaves of
modules: `Hom_O(-, O)` turns the coproduct `O^{⊕n}` into the product of the duals.
`DCAG.SheafOfModules.InternalHom.ihomIsoInternalHom` identifies this with the internal Hom sheaf.

The dual is identified with its local model by the restriction of a derived internal Hom to a slice
(`AlgebraicGeometry.RingedSite.derivedHomRestrictionIso`) and the comparison of the derived internal
Hom out of a strictly perfect complex with the internal Hom complex
(`AlgebraicGeometry.RingedSite.strictlyPerfectHomComparison`).

## References

* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 08JB](https://stacks.math.columbia.edu/tag/08JB)
* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08G6](https://stacks.math.columbia.edu/tag/08G6)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.RingedSite

section DualModule

variable (X : RingedSite.{u, u, u})
  [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] _root_.SheafOfModules.monoidalCategory
  _root_.SheafOfModules.symmetricCategory SheafOfModules.monoidalClosed

/-- The dual `Hom_O(-, O)` of sheaves of `O`-modules on a ringed site, as a contravariant
functor: the internal hom of the monoidal closed structure, in its first variable, evaluated
at the structure sheaf. -/
@[sga "3 I 4.6.5.1" "more general"]
private def unitDualFunctor :
    (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))ᵒᵖ ⥤
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  MonoidalClosed.internalHom.flip.obj
    (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))

/-- **The dual of a finite free module is finite free of the same rank.** The dual of a
coproduct is the product of the duals, the dual of `O` is `O`, and a finite product of copies
of `O` is the coproduct of those copies, i.e. `O^{⊕n}` again. -/
private def unitDualFreeIso (n : ℕ) :
    (unitDualFunctor X).obj
        (op (SheafOfModules.free (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
          (ULift.{u} (Fin n)))) ≅
      SheafOfModules.free (R := (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
        (ULift.{u} (Fin n)) :=
  letI : HasFiniteBiproducts (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  DCAG.SheafOfModules.InternalHom.ihomFreeIsoProduct X.O _ _ ≪≫ biproductIso _

/-- The monoidal-closed dual of `M` is the internal Hom sheaf `Hom_O(M, O)`: both
are right adjoint to tensoring by `M`, evaluated at the structure sheaf. -/
private def unitDualIsoInternalHomSheaf
    (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    (unitDualFunctor X).obj (op M) ≅
      internalHomSheaf X M (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  DCAG.SheafOfModules.InternalHom.ihomIsoInternalHom X.O M _

/-- **The dual of a direct summand of a finite free module is again one.** If `M` is a retract
of `O^{⊕n}`, applying the contravariant functor `Hom_O(-, O)` makes `Hom_O(M, O)` a retract of
`Hom_O(O^{⊕n}, O) ≅ O^{⊕n}`. -/
theorem isDirectSummandOfFiniteFree_internalHomSheaf_unit
    (M : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (hM : _root_.IsDirectSummandOfFiniteFree (DCAG.SheafOfModules.Tensor.ringSheaf X.O) M) :
    _root_.IsDirectSummandOfFiniteFree (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
      (internalHomSheaf X M
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) := by
  refine _root_.IsDirectSummandOfFiniteFree.of_iso (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
    (unitDualIsoInternalHomSheaf X M).symm ?_
  rw [isDirectSummandOfFiniteFree_iff_free] at hM ⊢
  obtain ⟨n, i, r, hir⟩ := hM
  refine ⟨n, (unitDualFunctor X).map r.op ≫ (unitDualFreeIso X n).hom,
    (unitDualFreeIso X n).inv ≫ (unitDualFunctor X).map i.op, ?_⟩
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← CategoryTheory.Functor.map_comp, ← op_comp, hir,
    op_id, CategoryTheory.Functor.map_id]

end DualModule

section DualComplex

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- **The dual of a strictly perfect complex is strictly perfect.** The internal Hom complex
`SheafHom(E, O[0])` of a strictly perfect complex `E` of `O`-modules into the structure sheaf
placed in degree zero is again strictly perfect. -/
theorem isStrictlyPerfect_sheafHomComplex_structureSheaf
    (E : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hE : _root_.IsStrictlyPerfect (DCAG.SheafOfModules.Tensor.ringSheaf X.O) E) :
    _root_.IsStrictlyPerfect (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
      (sheafHomComplex X E (structureSheafComplex X)).obj where
  bounded := sheafHomComplex_structureSheaf_bounded X E hE.bounded
  termDirectSummand n :=
    _root_.IsDirectSummandOfFiniteFree.of_iso (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
      (homStructureSheafDegreeIso X E hE.bounded n)
      (isDirectSummandOfFiniteFree_internalHomSheaf_unit X (E.X (-n))
        (hE.termDirectSummand (-n)))

end DualComplex

section Perfect

attribute [local instance 10000] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction to a slice of the site preserves finite limits, at a free universe of the
sections. -/
local instance dualsPreservesFiniteLimitsOverFunctor (V : X.C) :
    PreservesFiniteLimits
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) V) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteLimits V

/-- Restriction to a slice of the site preserves finite colimits, at a free universe of the
sections. -/
local instance dualsPreservesFiniteColimitsOverFunctor (V : X.C) :
    PreservesFiniteColimits
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) V) :=
  DCAG.SheafOfModules.LocalCokernel.overFunctor_preservesFiniteColimits V

/-- The restriction of the structure sheaf complex to the slice over `V` is the structure sheaf
complex of the slice: restriction is additive and carries the structure sheaf to the structure
sheaf, so it commutes with placing a module in degree zero. -/
def restrictStructureSheafComplexIso (V : X.C) :
    X.restrictComplex (structureSheafComplex X) V ≅ structureSheafComplex (X.over V) :=
  (HomologicalComplex.singleMapHomologicalComplex
    (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) V)
    (ComplexShape.up ℤ) 0).app _

/-- **The dual of a perfect object is perfect.** Let `(C, O)` be a ringed site and let `K` be a
perfect object of `D(O)`. Then the dual `K^∨ = RSheafHom(K, O)` is perfect as well.

Perfectness is local, so it is enough to model `K^∨` above a covering of each object of the
site. Over a member `V` on which `K` is modelled by a strictly perfect complex `E`, the
restriction of `K^∨` is `RSheafHom(K|_V, O|_V)`, which is the class of the internal Hom complex
`SheafHom(E, O|_V)`, since `E` is strictly perfect; and that complex is strictly perfect
because the dual of a direct summand of a finite free module is again one. -/
@[stacks 08JJ "the dual of a perfect object is perfect",
  sga "6 I 7.3" "perfect ⇒ dual perfect",
  sga "6 III 4.9" "Case S = X = Y"]
theorem isPerfect_derivedDual
    (K : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (hK : X.IsPerfect K) : X.IsPerfect (derivedDual X K) := by
  obtain ⟨E, hE, ⟨eE⟩⟩ := hK
  apply isPerfect_of_forall_coveringFamily_strictlyPerfect
  intro U
  obtain ⟨S, hS, hmod⟩ := hE U
  refine ⟨S, hS, ?_⟩
  intro V f hf
  obtain ⟨P, hP, q, hq⟩ := hmod f hf
  refine ⟨(sheafHomComplex (X.over V) P (structureSheafComplex (X.over V))).obj,
    isStrictlyPerfect_sheafHomComplex_structureSheaf (X.over V) P hP, ⟨?_⟩⟩
  have : IsIso (DerivedCategory.Q.map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).2 hq
  let R := SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) V
  let a : R.mapDerivedCategory.obj K ≅ DerivedCategory.Q.obj P :=
    R.mapDerivedCategory.mapIso eE.symm ≪≫ R.mapDerivedCategoryFactors.app E ≪≫
      (asIso (DerivedCategory.Q.map q)).symm
  let b : R.mapDerivedCategory.obj (derivedStructureSheaf X) ≅ derivedStructureSheaf (X.over V) :=
    R.mapDerivedCategoryFactors.app (structureSheafComplex X) ≪≫
      DerivedCategory.Q.mapIso (restrictStructureSheafComplexIso X V)
  let cmp := strictlyPerfectHomComparison (X.over V)
    (derivedInternalHomOfBifunctor (X.over V)) P (structureSheafComplex (X.over V))
  have hcmp : IsIso cmp :=
    strictlyPerfectHomComparison_isIso_of_isStrictlyPerfect (X.over V)
      (derivedInternalHomOfBifunctor (X.over V)) P (structureSheafComplex (X.over V)) hP
  exact @asIso _ _ _ _ cmp hcmp ≪≫
    ((derivedSheafHomBifunctor (X.over V)).mapIso a.op).app _ ≪≫
    ((derivedSheafHomBifunctor (X.over V)).obj
        (op (R.mapDerivedCategory.obj K))).mapIso b.symm ≪≫
    (derivedHomRestrictionIso X V K (derivedStructureSheaf X)).symm

end Perfect

end AlgebraicGeometry.RingedSite

end
