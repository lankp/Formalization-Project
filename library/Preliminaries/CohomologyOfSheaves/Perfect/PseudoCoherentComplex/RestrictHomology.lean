/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentComplex/RestrictHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Topology.Sheaves.Abelian
import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion

/-!
# Restricting the cohomology of a complex to an open subscheme

Let `U` be an open subscheme of a scheme `X`. A complex on `U` which is quasi-isomorphic to the
restriction of a complex of `O_X`-modules computes the restriction of its cohomology.

## Main definitions

* `DCAG.AlgebraicGeometry.PerfectCohomology.derivedHomologyRestrictIso`: the comparison of the
  cohomology modules.

## Main results

* `DCAG.AlgebraicGeometry.PerfectCohomology.notMem_supp_of_isZero_restrictModules`: if `M|_U = 0`
  then the support of `M` does not meet `U`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u d

namespace DCAG.AlgebraicGeometry.PerfectCohomology

/-- The stalks of the zero module are zero. -/
private theorem isZero_stalk_of_isZero {Y : Scheme.{u}} (N : Y.Modules) (hN : IsZero N) (p : Y) :
    IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) N.val.presheaf p) := by
  have : (Scheme.Modules.toPresheaf Y).PreservesZeroMorphisms :=
    inferInstanceAs (SheafOfModules.forget _ ⋙
      PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).PreservesZeroMorphisms
  have := Functor.preservesZeroMorphisms_of_additive
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p)
  exact (Scheme.Modules.toPresheaf Y ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p).map_isZero hN

/-- If the restriction of an `O_X`-module to `U` is zero, then no point of `U` lies in its
support. -/
theorem notMem_supp_of_isZero_restrictModules (X : Scheme.{u}) (U : X.Opens)
    (M : StrictlyPerfect.OXMod.{u, u} X.toRingedSpace)
    (hM : IsZero ((RingedSpace.restrictModules X.toRingedSpace U).obj M))
    (x : X) (hx : x ∈ U) : x ∉ SheafOfModules.supp M := by
  have hU : IsZero ((Scheme.Modules.restrictFunctor U.ι).obj M) :=
    hM.of_iso ((RingedSpace.restrictModulesIsoRestrictFunctor X U).app M).symm
  have h : IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) M.val.presheaf x) :=
    (isZero_stalk_of_isZero _ hU ⟨x, hx⟩).of_iso
      ((Scheme.Modules.restrictStalkNatIso U.ι ⟨x, hx⟩).app M).symm
  rintro ⟨a, ha⟩
  exact ha ((AddCommGrpCat.isZero_iff_subsingleton.mp h).elim a 0)

/-- Let `E` be a complex of `O_X`-modules which represents `K ∈ D(O_X)`. If `P` is a complex on `U`
with a quasi-isomorphism `P ⟶ E|_U`, then `Hⁿ(P)` is the restriction of `Hⁿ(K)` to `U`. -/
noncomputable def derivedHomologyRestrictIso (X : Scheme.{u})
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace)] (U : X.Opens)
    {K : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace)}
    {E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) ℤ}
    (eEK : DerivedCategory.Q.obj E ≅ K)
    {P : CochainComplex
      (StrictlyPerfect.OXMod.{u, u} (X.toRingedSpace.restrict U.isOpenEmbedding)) ℤ}
    (q : P ⟶ RingedSpace.restrictComplex E U) (hq : QuasiIso q) (n : ℤ) :
    P.homology n ≅ (RingedSpace.restrictModules X.toRingedSpace U).obj
      ((DerivedCategory.homologyFunctor
        (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) n).obj K) :=
  isoOfQuasiIsoAt q n ≪≫ RingedSpace.restrictComplexHomologyIso E U n ≪≫
    (RingedSpace.restrictModules X.toRingedSpace U).mapIso
      (((DerivedCategory.homologyFunctorFactors
        (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) n).app E).symm ≪≫
      (DerivedCategory.homologyFunctor
        (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) n).mapIso eEK)

end DCAG.AlgebraicGeometry.PerfectCohomology

end
