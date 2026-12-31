/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProperOverField/CohenMacaulay.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohenMacaulayLocus
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.DualizingComplex
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomModuleBaseChange

/-!
# The dualizing complex of a proper Cohen–Macaulay scheme over a field

Let `X` be a proper Cohen–Macaulay scheme over a field, equidimensional of dimension `d`. Its
dualizing complex `ω_X^•` is concentrated in degree `-d`, so `ω_X^• ≅ ω_X[d]` with `ω_X =
H^{-d}(ω_X^•)`.

## Main results

* `DCAG.Duality.isZero_homology_relativeDualizingComplex_of_ne_of_isProper`: `H^j(ω_X^•) = 0` for `j
  ≠ -d`.
* `DCAG.Duality.relativeDualizingComplexIsoShiftOfIsProper`: `ω_X^• ≅ ω_X[d]`.

## References

* [Stacks Project, Tag 0FVZ](https://stacks.math.columbia.edu/tag/0FVZ)
* [Stacks Project, Tag 0AWT](https://stacks.math.columbia.edu/tag/0AWT)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- Every irreducible component of an equidimensional space has the dimension of the space. -/
@[ega "0 14.1.3"]
theorem TopologicalSpace.Equidimensional.topologicalKrullDim_eq_of_mem_irreducibleComponents
    {T : Type*} [TopologicalSpace T] (h : TopologicalSpace.Equidimensional T) {C : Set T}
    (hC : C ∈ irreducibleComponents T) :
    topologicalKrullDim C = topologicalKrullDim T := by
  rw [AlgebraicGeometry.topologicalKrullDim_eq_iSup_irreducibleComponents T]
  exact le_antisymm (le_iSup₂_of_le C hC le_rfl) (iSup₂_le fun W hW ↦ (h W hW C hC).le)

namespace DCAG.Duality

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-- The relative dualizing complex `ω_X^• = a(𝒪_{Spec k})` of `f : X ⟶ Spec k`. -/
local notation "ωX" =>
  relativeDualizingComplex f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))

/-- The relative dualizing module `ω_X = H^{-dim X}(ω_X^•)` of `f : X ⟶ Spec k`. -/
local notation "ωM" =>
  relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (DerivedPushforward.derivedStructureSheaf (Spec (CommRingCat.of k)))

/-- On an equidimensional proper scheme over a field the dualizing module `ω_X` has full support. -/
theorem supp_relativeDualizingModule_eq_univ_of_isProper
    (hequi : TopologicalSpace.Equidimensional X) :
    _root_.SheafOfModules.supp ωM = Set.univ := by
  rw [(relativeDualizingModule_of_isProper f).2.2]
  have : {C ∈ irreducibleComponents X | topologicalKrullDim C = topologicalKrullDim X} =
      irreducibleComponents X :=
    Set.sep_eq_self_iff_mem_true.mpr fun C hC ↦
      hequi.topologicalKrullDim_eq_of_mem_irreducibleComponents hC
  rw [this, sUnion_irreducibleComponents]

/-- The stalks of `ω_X` are nontrivial when `X` is equidimensional. -/
private theorem nontrivial_stalk_relativeDualizingModule
    (hequi : TopologicalSpace.Equidimensional X) (y : X) : Nontrivial ((ωM).presheaf.stalk y) :=
  (_root_.SheafOfModules.mem_supp_iff_nontrivial_stalk _ y).mp
    (supp_relativeDualizingModule_eq_univ_of_isProper f hequi ▸ Set.mem_univ y)

/-- On a proper Cohen–Macaulay equidimensional scheme over a field, the cohomology sheaves of
`ω_X^•` vanish outside degree `-dim X`. -/
theorem isZero_homology_relativeDualizingComplex_of_ne_of_isProper
    (hCM : AlgebraicGeometry.IsCohenMacaulay X) (hequi : TopologicalSpace.Equidimensional X)
    (j : ℤ) (hj : j ≠ -(ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ)) :
    IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj (ωX).obj) := by
  let := LocallyOfFiniteType.isLocallyNoetherian f
  have hK := isDualizingComplex_relativeDualizingComplex_of_isProper f
  refine (AlgebraicGeometry.SheafOfModules.isZero_iff_forall_isZero_stalkFunctor_obj
    X.ringCatSheaf _).mpr fun y ↦ ModuleCat.isZero_iff_subsingleton.mpr ?_
  obtain ⟨-, hCMx⟩ := ((AlgebraicGeometry.isCohenMacaulay_tfae_stalk X).out 1 2).mp hCM
  obtain ⟨_, hy⟩ := hCMx y
  obtain ⟨n, hn⟩ := (isCohenMacaulayLocalRing_stalk_iff_stalkwise _ hK y).mp hy
  have hnt := nontrivial_stalk_relativeDualizingModule f hequi y
  have hn0 : n = -(ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ) := by
    by_contra hne
    exact not_subsingleton_iff_nontrivial.mpr hnt (hn _ (Ne.symm hne))
  subst hn0
  exact hn j hj

/-- `-dim X = -d` for `X` of dimension `d`, in the form in which `ω_X = H^{-dim X}(ω_X^•)` is
defined. -/
theorem neg_toNat_getD_topologicalKrullDim_eq {d : ℕ} (hd : topologicalKrullDim X = d) :
    -(ENat.toNat ((topologicalKrullDim X).getD 0) : ℤ) = -(d : ℤ) :=
  congrArg (fun z : WithBot ℕ∞ ↦ -(ENat.toNat (z.getD 0) : ℤ)) hd

/-- On a proper Cohen–Macaulay scheme over a field, equidimensional of dimension `d`, there is an
isomorphism `ω_X^• ≅ ω_X[d]`. -/
def relativeDualizingComplexIsoShiftOfIsProper (hCM : AlgebraicGeometry.IsCohenMacaulay X)
    (hequi : TopologicalSpace.Equidimensional X) (d : ℕ) (hd : topologicalKrullDim X = d) :
    (ωX).obj ≅ ((DerivedCategory.singleFunctor X.Modules 0).obj ωM)⟦(d : ℤ)⟧ :=
  have hn := neg_toNat_getD_topologicalKrullDim_eq (X := X) hd
  have hz : ∀ j : ℤ, j ≠ -(d : ℤ) →
      IsZero ((DerivedCategory.homologyFunctor X.Modules j).obj (ωX).obj) := fun j hj ↦
    isZero_homology_relativeDualizingComplex_of_ne_of_isProper f hCM hequi j (hn ▸ hj)
  haveI : (ωX).obj.IsGE (-(d : ℤ)) :=
    (DerivedCategory.isGE_iff _ _).2 fun j hj ↦ hz j (by lia)
  haveI : (ωX).obj.IsLE (-(d : ℤ)) :=
    (DerivedCategory.isLE_iff _ _).2 fun j hj ↦ hz j (by lia)
  have hex := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (ωX).obj (-(d : ℤ))
  let e : (ωX).obj ≅ (DerivedCategory.singleFunctor X.Modules (-(d : ℤ))).obj hex.choose :=
    hex.choose_spec.some
  let eH : ωM ≅ hex.choose :=
    eqToIso (congrArg (fun n ↦ (DerivedCategory.homologyFunctor X.Modules n).obj (ωX).obj) hn) ≪≫
      (DerivedCategory.homologyFunctor X.Modules (-(d : ℤ))).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules (-(d : ℤ))).app _
  e ≪≫ (DerivedCategory.singleFunctor X.Modules (-(d : ℤ))).mapIso eH.symm ≪≫
    ((DerivedCategory.singleFunctors X.Modules).shiftIso (d : ℤ) (-(d : ℤ)) 0
      (by lia)).symm.app ωM

end DCAG.Duality
