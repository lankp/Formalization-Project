/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackFlat
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.Locus
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.StalkwiseInvertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedOverField
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex.Basic
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex.GorensteinLocus.Defs
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexModelIndependence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.NormalizedStalksOfClosedPoints
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.InvertibleHomologySingle
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedOverField
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.SquareZeroExtensionDerivedHom
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Basic
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.FunctorsAndMorphisms.QuasiCoherent.AffineOfModuleCategory
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import SchemeTheory.Varieties.Defs.Dimension.Components
import SchemeTheory.MoreOnMorphisms.FibreStalk

/-!
# The dualizing complex of a scheme over a field

Let $f \colon Z \to \operatorname{Spec}(k)$ be a separated morphism of finite type to the spectrum
of a field.

## Main results

* `DCAG.FieldKernels.isNormalizedDualizingComplex_derivedStalk_dualizingComplex`,
  `DCAG.FieldKernels.isGorensteinLocalRing_stalk_iff_exists_iso_shift` and
  `DCAG.FieldKernels.ringKrullDim_stalk_eq_of_iso_shift`: the stalks at the closed points.
* `DCAG.FieldKernels.exists_isInvertible_derivedPullback_dualizingSheaf_iso`: the dualizing
  complex on the Gorenstein locus of a variety.
* `DCAG.FieldKernels.nonempty_dualizingComplex_iso_dualizingSheaf_shift`,
  `DCAG.FieldKernels.isNormalizedDualizingComplex_stalk_dualizingSheaf_shift` and
  `DCAG.FieldKernels.finrank_stalk_dualizingSheaf_eq_one`: the case of an equidimensional
  Cohen--Macaulay scheme.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0AWJ, 0AWL, 0AWS, 0BFQ.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality TopologicalSpace

universe u

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- The notion of a normalized dualizing complex does not depend on the second universe
parameter. -/
theorem isNormalizedDualizingComplex_zero_iff (K : DerivedCategory (ModuleCat.{u} A)) :
    IsNormalizedDualizingComplex.{u, 0} K ↔ IsNormalizedDualizingComplex.{u, u} K := by
  let κ := IsLocalRing.ResidueField A
  let e : (ModuleCat.uliftFunctor.{0} κ).obj (ModuleCat.of κ κ) ≅
      (ModuleCat.uliftFunctor.{u} κ).obj (ModuleCat.of κ κ) :=
    (ULift.moduleEquiv.trans ULift.moduleEquiv.symm : ULift.{0} κ ≃ₗ[κ] ULift.{u} κ).toModuleIso
  let e' := (DerivedCategory.singleFunctor (ModuleCat.{u} κ) 0).mapIso e
  exact and_congr Iff.rfl ⟨fun ⟨i⟩ ↦ ⟨i ≪≫ e'⟩, fun ⟨i⟩ ↦ ⟨i ≪≫ e'.symm⟩⟩

/-- A normalized dualizing complex is not zero. -/
theorem IsNormalizedDualizingComplex.not_isZero {K : DerivedCategory (ModuleCat.{u} A)}
    (hK : IsNormalizedDualizingComplex.{u, 0} K) : ¬ IsZero K := by
  intro h0
  obtain ⟨-, ⟨e⟩⟩ := hK
  have := (restrictScalarsDerived_adj_derivedHom.{u, 0, u}
    (IsLocalRing.residue A)).some.isRightAdjoint
  have h1 := ((derivedHom.{u, 0} (IsLocalRing.residue A)).map_isZero h0).of_iso e.symm
  have h2 := ((DerivedCategory.homologyFunctor _ 0).map_isZero h1).of_iso
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
  exact @not_subsingleton _ (inferInstanceAs (Nontrivial (ULift.{0} (IsLocalRing.ResidueField A))))
    (ModuleCat.subsingleton_of_isZero h2)

/-- Over a Noetherian Cohen--Macaulay local ring $A$, if $M[n]$ is a normalized dualizing complex
for a module $M$, then $n$ is the dimension of $A$ ([Stacks, Tag 0AWS]). -/
theorem eq_localRingDimension_of_isNormalizedDualizingComplex (hA : IsCohenMacaulayLocalRing A)
    (M : ModuleCat.{u} A) (n : ℤ) (h : IsNormalizedDualizingComplex.{u, 0}
      (((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M)⟦n⟧)) :
    n = localRingDimension A := by
  obtain ⟨e⟩ := ((isCohenMacaulay_tfae_dualizingComplex _ h).out 1 3).1 hA
  by_contra hn
  let e' := ((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso n (-n) 0 (by lia)).app M
  have h1 := ((exists_iso_single_iff_homology _ _ _).1 ⟨e'⟩).1
  refine h.not_isZero (DerivedCategory.isZero_iff_forall_isZero_homology _ |>.2 fun i ↦ ?_)
  by_cases hi : i = -n
  · exact ((exists_iso_single_iff_homology _ _ _).1 ⟨e⟩).1 i (by lia)
  · exact h1 i hi

/-- The Krull dimension of a Noetherian local ring as a natural number. -/
theorem ringKrullDim_eq_localRingDimension (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] : ringKrullDim A = (localRingDimension A : WithBot ℕ∞) := by
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  exact congrArg _ (ENat.natCast_toNat (Ideal.height_ne_top Ideal.IsPrime.ne_top')).symm

end Dualizing

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]

/-- **Lemma 2.1 (1, first claim)** (`lem:dualizing`).

Source statement: "For a closed point $z$ of $Z$, the stalk of $f^!
\mathcal{O}_{\operatorname{Spec}(k)}$ at $z$ is a normalized dualizing complex of
$\mathcal{O}_{Z,z}$."

**The stalks at the closed points are normalized.**  At a closed point $z$ of $Z$, the derived
stalk of $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is a normalized dualizing complex of
$\mathcal{O}_{Z,z}$. -/
@[paper Lan26n "lem:dualizing" "(1, first claim)"]
theorem isNormalizedDualizingComplex_derivedStalk_dualizingComplex [IsLocallyNoetherian Z] {z : Z}
    (hz : IsClosed ({z} : Set Z)) :
    Dualizing.IsNormalizedDualizingComplex.{u, u}
      ((derivedStalkFunctor z).obj (dualizingComplex f)) := by
  let c := DCAG.DerivedModel.schemeModulesComparison Z
  let E := DerivedCategory.Q.objPreimage (dualizingComplex f)
  let e : DerivedCategory.Q.obj E ≅ dualizingComplex f :=
    DerivedCategory.Q.objObjPreimageIso _
  have h := isNormalizedDualizingComplex_derivedStalk_upperShriek_of_field f hz E
    ((eqToIso (DCAG.Injectives.grothendieckModelEquiv_comp_Q Z.Modules).symm).app E ≪≫
      c.functor.mapIso e ≪≫ c.counitIso.app _)
  exact (Dualizing.isNormalizedDualizingComplex_congr.{u, u}
    ((derivedStalkFunctorObjIsoDerivedStalkOfComplex z E).symm ≪≫
      (derivedStalkFunctor z).mapIso e)).1 h

section Gorenstein

variable [IsLocallyNoetherian Z]

/-- **Lemma 2.1 (1, second claim)** (`lem:dualizing`).

Source statement: "Moreover, $Z$ is Gorenstein at $z$ if, and only if, this stalk is isomorphic to
$\mathcal{O}_{Z,z}[n]$ for some integer $n$."

**The Gorenstein points.**  At a point $z$ of $Z$, the ring $\mathcal{O}_{Z,z}$ is Gorenstein if
and only if the derived stalk of $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ at $z$ is isomorphic to
$\mathcal{O}_{Z,z}[n]$ for some integer $n$.
The point is not assumed to be closed. -/
@[paper Lan26n "lem:dualizing" "(1, second claim)"]
theorem isGorensteinLocalRing_stalk_iff_exists_iso_shift (z : Z) :
    Dualizing.IsGorensteinLocalRing (Z.presheaf.stalk z) ↔
      ∃ n : ℤ, Nonempty ((derivedStalkFunctor z).obj (dualizingComplex f) ≅
        ((DerivedCategory.singleFunctor _ 0).obj
          (ModuleCat.of (Z.presheaf.stalk z) (Z.presheaf.stalk z)))⟦n⟧) := by
  refine (isGorensteinLocalRing_stalk_iff_isInvertible_derivedStalk _
    (isDualizingComplex_dualizingComplex f) z).trans
      ((Dualizing.isInvertible_iff_exists_iso_single _).trans ?_)
  have e (n m : ℤ) (h : n + m = 0) := ((DerivedCategory.singleFunctors
    (ModuleCat.{u} (Z.presheaf.stalk z))).shiftIso n m 0 h).app
      (ModuleCat.of (Z.presheaf.stalk z) (Z.presheaf.stalk z))
  exact ⟨fun ⟨n, ⟨i⟩⟩ ↦ ⟨-n, ⟨i ≪≫ (e (-n) n (by lia)).symm⟩⟩,
    fun ⟨n, ⟨i⟩⟩ ↦ ⟨-n, ⟨i ≪≫ e n (-n) (by lia)⟩⟩⟩

/-- **Lemma 2.1 (1, last claim)** (`lem:dualizing`).

Source statement: "In this case, $n$ is the Krull dimension of $\mathcal{O}_{Z,z}$."

**The shift at a Gorenstein closed point.**  If $z$ is a closed point of $Z$ and the derived
stalk of $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ at $z$ is isomorphic to $\mathcal{O}_{Z,z}[n]$,
then $n$ is the Krull dimension of $\mathcal{O}_{Z,z}$. -/
@[paper Lan26n "lem:dualizing" "(1, last claim)"]
theorem ringKrullDim_stalk_eq_of_iso_shift {z : Z} (hz : IsClosed ({z} : Set Z)) {n : ℤ}
    (e : (derivedStalkFunctor z).obj (dualizingComplex f) ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (Z.presheaf.stalk z) (Z.presheaf.stalk z)))⟦n⟧) :
    ∃ d : ℕ, ringKrullDim (Z.presheaf.stalk z) = d ∧ n = d := by
  have hd := Dualizing.ringKrullDim_eq_localRingDimension (Z.presheaf.stalk z)
  set d := Dualizing.localRingDimension (Z.presheaf.stalk z)
  have hK := (Dualizing.isNormalizedDualizingComplex_zero_iff _).2
    (isNormalizedDualizingComplex_derivedStalk_dualizingComplex f hz)
  obtain ⟨h, ⟨i⟩⟩ := (Dualizing.exists_iso_single_iff_homology _ _ (-n)).1
    ⟨e ≪≫ ((DerivedCategory.singleFunctors _).shiftIso n (-n) 0 (by lia)).app _⟩
  -- The only nonzero cohomology module has degree $-d$.
  have hc : Dualizing.IsCohomologicallyConcentratedInOneDegree _ := ⟨-n, h⟩
  obtain ⟨j⟩ := ((Dualizing.isCohenMacaulay_tfae_dualizingComplex _ hK).out 2 3).1 hc
  have hn : -n = -(d : ℤ) := by
    by_contra hne
    have h0 := ((Dualizing.exists_iso_single_iff_homology _ _ _).1 ⟨j⟩).1 (-n) hne
    exact not_subsingleton (Z.presheaf.stalk z)
      (ModuleCat.subsingleton_of_isZero (h0.of_iso i.symm))
  exact ⟨d, hd, by lia⟩

/-- If $z$ is a closed point of $Z$ and $\mathcal{O}_{Z,z}$ is Gorenstein of Krull dimension $d$,
then the derived stalk of $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ at $z$ is
$\mathcal{O}_{Z,z}[d]$. -/
theorem nonempty_derivedStalk_iso_single {z : Z} (hz : IsClosed ({z} : Set Z))
    (hG : Dualizing.IsGorensteinLocalRing (Z.presheaf.stalk z)) {d : ℕ}
    (hd : ringKrullDim (Z.presheaf.stalk z) = d) :
    Nonempty ((derivedStalkFunctor z).obj (dualizingComplex f) ≅
      (DerivedCategory.singleFunctor _ (-(d : ℤ))).obj
        (ModuleCat.of (Z.presheaf.stalk z) (Z.presheaf.stalk z))) := by
  obtain ⟨n, ⟨e⟩⟩ := (isGorensteinLocalRing_stalk_iff_exists_iso_shift f z).1 hG
  obtain ⟨d', hd', rfl⟩ := ringKrullDim_stalk_eq_of_iso_shift f hz e
  obtain rfl : d' = d := by exact_mod_cast hd'.symm.trans hd
  exact ⟨e ≪≫ ((DerivedCategory.singleFunctors _).shiftIso (d' : ℤ) (-(d' : ℤ)) 0
    (by lia)).app _⟩

end Gorenstein

section Concentration

variable [IsLocallyNoetherian Z]

omit [IsSeparated f] [QuasiCompact f] [IsLocallyNoetherian Z] in
include f in
/-- On an equidimensional scheme $Z$ of finite type over a field, the local rings at the closed
points have Krull dimension $\dim Z$ ([Stacks, Tag 0A21]). -/
theorem ringKrullDim_stalk_eq_natDim (hd : Equidimensional Z) {z : Z}
    (hz : IsClosed ({z} : Set Z)) :
    ringKrullDim (Z.presheaf.stalk z) = (natDim Z : WithBot ℕ∞) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  have h := Dualizing.ringKrullDim_eq_localRingDimension (Z.presheaf.stalk z)
  have h' : ringKrullDim (Z.presheaf.stalk z) = topologicalKrullDim Z :=
    (topologicalKrullDimAt_eq_krullDimOfRing_stalk k Z f z hz).symm.trans
      (topologicalKrullDimAt_eq_topologicalKrullDim_of_equidimensional k Z f hd z)
  exact h'.trans (topologicalKrullDim_eq_natDim (h'.symm.trans h))

/-- The stalk of a cohomology sheaf of $f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is the
cohomology of its derived stalk. -/
def homologyDerivedStalkIso (z : Z) (i : ℤ) :
    (DerivedCategory.homologyFunctor _ i).obj
        ((derivedStalkFunctor z).obj (dualizingComplex f)) ≅
      (DCAG.ModuleSkyscraper.modulesStalkFunctor Z z).obj
        ((DerivedCategory.homologyFunctor Z.Modules i).obj (dualizingComplex f)) :=
  ((DCAG.ModuleSkyscraper.modulesStalkFunctor Z z).mapDerivedCategoryHomologyIso i).app _

/-- If the $i$-th cohomology of the derived stalk of $f^!\mathcal{O}_{\operatorname{Spec}(k)}$
vanishes at the closed points of $Z$ in an open subset $U$, then the support of
$\mathcal{H}^i(f^!\mathcal{O}_{\operatorname{Spec}(k)})$ does not meet $U$. -/
theorem disjoint_supp_homology_dualizingComplex (U : Z.Opens) (i : ℤ)
    (h : ∀ z ∈ U, IsClosed ({z} : Set Z) → IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((derivedStalkFunctor z).obj (dualizingComplex f)))) :
    Disjoint (U : Set Z) (SheafOfModules.supp
      ((DerivedCategory.homologyFunctor Z.Modules i).obj (dualizingComplex f))) := by
  have hJ : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace f
  have := isCoherent_homology_of_isDualizingComplex (isDualizingComplex_dualizingComplex f) i
  have := this.isFiniteType
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hne
  obtain ⟨z, ⟨hzU, hzs⟩, hz⟩ := jacobsonSpace_iff_locallyClosed.1 hJ _ hne
    (U.isOpen.isLocallyClosed.inter (SheafOfModules.isClosed_supp _).isLocallyClosed)
  have h0 := (h z hzU hz).of_iso (homologyDerivedStalkIso f z i).symm
  exact @not_subsingleton _
    ((SheafOfModules.mem_supp_iff_nontrivial_stalk (R := Z.ringCatSheaf) _ z).1 hzs)
      (ModuleCat.subsingleton_of_isZero h0)

end Concentration

section CohenMacaulay

variable [IsLocallyNoetherian Z]

/-- **Lemma 2.1 (3, first claim)** (`lem:dualizing`).

Source statement: "Assume that $Z$ is Cohen–Macaulay and equidimensional of Krull dimension $d$.
Then $f^! \mathcal{O}_{\operatorname{Spec}(k)}$ is isomorphic to $\omega_Z[d]$."

**The dualizing complex of an equidimensional Cohen--Macaulay scheme.**  If $Z$ is
Cohen--Macaulay and equidimensional of dimension $d$, then
$f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is isomorphic to $\omega_Z[d]$. -/
@[paper Lan26n "lem:dualizing" "(3, first claim)"]
theorem nonempty_dualizingComplex_iso_dualizingSheaf_shift
    (hZ : AlgebraicGeometry.IsCohenMacaulay Z) (hd : Equidimensional Z) :
    Nonempty (dualizingComplex f ≅
      ((DerivedCategory.singleFunctor Z.Modules 0).obj (dualizingSheaf f))⟦(natDim Z : ℤ)⟧) := by
  have h (i : ℤ) (hi : i ≠ -(natDim Z : ℤ)) :
      IsZero ((DerivedCategory.homologyFunctor Z.Modules i).obj (dualizingComplex f)) := by
    have := isCoherent_homology_of_isDualizingComplex (isDualizingComplex_dualizingComplex f) i
    refine SheafOfModules.isZero_of_supp_eq_empty _ (Set.univ_disjoint.1
      (disjoint_supp_homology_dualizingComplex f ⊤ i fun z _ hz ↦ ?_))
    have hdim : (Dualizing.localRingDimension (Z.presheaf.stalk z) : ℤ) = natDim Z := by
      exact_mod_cast (Dualizing.ringKrullDim_eq_localRingDimension _).symm.trans
        (ringKrullDim_stalk_eq_natDim f hd hz)
    obtain ⟨e⟩ := ((Dualizing.isCohenMacaulay_tfae_dualizingComplex _
      ((Dualizing.isNormalizedDualizingComplex_zero_iff _).2
        (isNormalizedDualizingComplex_derivedStalk_dualizingComplex f hz))).out 1 3).1
        (AlgebraicGeometry.isCohenMacaulayLocalRing_stalk Z hZ z)
    exact ((Dualizing.exists_iso_single_iff_homology _ _ _).1 ⟨e⟩).1 i (hdim ▸ hi)
  obtain ⟨e⟩ := DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero _ _ h
  exact ⟨e ≪≫ (((DerivedCategory.singleFunctors _).shiftIso (natDim Z : ℤ) (-(natDim Z : ℤ)) 0
    (by lia)).app _).symm⟩

/-- **Lemma 2.1 (3, second claim)** (`lem:dualizing`).

Source statement: "For every point $z$ of $Z$, $\omega_{Z,z}[\dim \mathcal{O}_{Z,z}]$ is a
normalized dualizing complex of $\mathcal{O}_{Z,z}$."

**The stalks of the dualizing sheaf.**  If $Z$ is Cohen--Macaulay and equidimensional, then for
every point $z$ of $Z$ the complex $\omega_{Z,z}[\dim\mathcal{O}_{Z,z}]$ is a normalized dualizing
complex of $\mathcal{O}_{Z,z}$. -/
@[paper Lan26n "lem:dualizing" "(3, second claim)"]
theorem isNormalizedDualizingComplex_stalk_dualizingSheaf_shift
    (hZ : AlgebraicGeometry.IsCohenMacaulay Z) (hd : Equidimensional Z) (z : Z) {n : ℕ}
    (hn : ringKrullDim (Z.presheaf.stalk z) = n) :
    Dualizing.IsNormalizedDualizingComplex.{u, u}
      (((DerivedCategory.singleFunctor _ 0).obj
        ((DCAG.ModuleSkyscraper.modulesStalkFunctor Z z).obj (dualizingSheaf f)))⟦(n : ℤ)⟧) := by
  have hK := isDualizingComplex_dualizingComplex f
  obtain ⟨e⟩ := nonempty_dualizingComplex_iso_dualizingSheaf_shift f hZ hd
  let F := DCAG.ModuleSkyscraper.modulesStalkFunctor Z z
  let S := (DerivedCategory.singleFunctor _ 0).obj (F.obj (dualizingSheaf f))
  let e' : (derivedStalkFunctor z).obj (dualizingComplex f) ≅ S⟦(natDim Z : ℤ)⟧ :=
    F.mapDerivedCategory.mapIso e ≪≫ (F.mapDerivedCategory.commShiftIso _).app _ ≪≫
      (shiftFunctor _ _).mapIso ((F.mapDerivedCategorySingleFunctor 0).app _)
  let E := DerivedCategory.Q.objPreimage (dualizingComplex f)
  let eE : DerivedCategory.Q.obj E ≅ dualizingComplex f := DerivedCategory.Q.objObjPreimageIso _
  set a := associatedShiftFunction (dualizingComplex f) z
  have ha := ((isUniversallyCatenary_and_isDimensionFunction_associatedShiftFunction hK).2.1 z E
    ⟨eE⟩ a).2 rfl
  have h : Dualizing.IsNormalizedDualizingComplex.{u, u} (S⟦(natDim Z : ℤ) - a⟧) :=
    (Dualizing.isNormalizedDualizingComplex_congr.{u, u}
      ((shiftFunctor _ (-a)).mapIso ((derivedStalkFunctorObjIsoDerivedStalkOfComplex z E).symm ≪≫
        (derivedStalkFunctor z).mapIso eE ≪≫ e') ≪≫
          ((shiftFunctorAdd' _ _ _ _ (by lia)).app S).symm)).1 ha
  have := Dualizing.eq_localRingDimension_of_isNormalizedDualizingComplex
    (AlgebraicGeometry.isCohenMacaulayLocalRing_stalk Z hZ z) _ _
      ((Dualizing.isNormalizedDualizingComplex_zero_iff _).2 h)
  obtain rfl : Dualizing.localRingDimension (Z.presheaf.stalk z) = n := by
    exact_mod_cast (Dualizing.ringKrullDim_eq_localRingDimension _).symm.trans hn
  rwa [this] at h

/-- **Lemma 2.1 (3, last claim)** (`lem:dualizing`).

Source statement: "If $\mathcal{O}_{Z,z}$ is a field, then $\omega_{Z,z}$ is a vector space of
dimension one over $\mathcal{O}_{Z,z}$."

If $Z$ is Cohen--Macaulay and equidimensional and $\mathcal{O}_{Z,z}$ is a field, then
$\omega_{Z,z}$ is a vector space of dimension one over $\mathcal{O}_{Z,z}$. -/
@[paper Lan26n "lem:dualizing" "(3, last claim)"]
theorem finrank_stalk_dualizingSheaf_eq_one
    (hZ : AlgebraicGeometry.IsCohenMacaulay Z) (hd : Equidimensional Z) {z : Z}
    (hz : IsField (Z.presheaf.stalk z)) :
    Module.finrank (Z.presheaf.stalk z)
      ((DCAG.ModuleSkyscraper.modulesStalkFunctor Z z).obj (dualizingSheaf f)) = 1 := by
  have h := isNormalizedDualizingComplex_stalk_dualizingSheaf_shift f hZ hd z (n := 0)
    (ringKrullDim_eq_zero_of_isField hz)
  let := hz.toField
  obtain ⟨e⟩ := Dualizing.nonempty_iso_singleSelfLifted_of_isNormalizedDualizingComplex_field _
    ((Dualizing.isNormalizedDualizingComplex_zero_iff _).2 h)
  let G := DerivedCategory.homologyFunctor (ModuleCat.{u} (Z.presheaf.stalk z)) 0
  let i := (DerivedCategory.singleFunctorCompHomologyFunctorIso
    (ModuleCat.{u} (Z.presheaf.stalk z)) 0)
  let e' := (i.app _).symm ≪≫ G.mapIso ((shiftFunctorZero _ ℤ).symm.app _ ≪≫ e) ≪≫ i.app _
  exact (e'.toLinearEquiv.trans ULift.moduleEquiv).finrank_eq.trans (Module.finrank_self _)

end CohenMacaulay

/-! ### The Gorenstein locus -/

/-- For a flat morphism $g \colon Y \to X$ and a module $M$ on $X$, the derived pullback of $M$ in
degree zero is $g^*M$ in degree zero. -/
theorem nonempty_derivedPullback_single_iso {X Y : Scheme.{u}} (g : Y ⟶ X) [Flat g]
    (M : X.Modules) :
    Nonempty ((Scheme.Modules.derivedPullbackModules g).obj
        ((DerivedCategory.singleFunctor X.Modules 0).obj M) ≅
      (DerivedCategory.singleFunctor Y.Modules 0).obj ((Scheme.Modules.pullback g).obj M)) := by
  let e (i : ℤ) := (Scheme.Modules.homologyDerivedPullbackIso g i).app
    ((DerivedCategory.singleFunctor X.Modules 0).obj M)
  obtain ⟨i⟩ := DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero _ 0
    fun j hj ↦ ((Scheme.Modules.pullback g).map_isZero
      (DCAG.SquareZeroExt.isZero_homology_singleFunctor _ hj)).of_iso (e j)
  exact ⟨i ≪≫ (DerivedCategory.singleFunctor Y.Modules 0).mapIso (e 0 ≪≫
    (Scheme.Modules.pullback g).mapIso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app M))⟩

/-- Along a bijective ring homomorphism $A \to B$, a $B$-module which is free of rank one over $A$
is free of rank one over $B$. -/
private theorem nonempty_linearEquiv_of_restrictScalars {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Bijective φ) (N : ModuleCat.{u} B)
    (e : (ModuleCat.restrictScalars φ).obj N ≅ ModuleCat.of A A) : Nonempty (N ≃ₗ[B] B) := by
  let g : N ≃+ A := e.toLinearEquiv.toAddEquiv
  refine ⟨{ g.trans (RingEquiv.ofBijective φ hφ).toAddEquiv with map_smul' := fun b n ↦ ?_ }⟩
  obtain ⟨a, rfl⟩ := hφ.2 b
  have h : g (φ a • n) = a * g n := e.toLinearEquiv.map_smul a n
  change φ (g (φ a • n)) = φ a * φ (g n)
  rw [h, map_mul]

section GorensteinLocus

variable [IsLocallyNoetherian Z]

/-- A point belongs to the Gorenstein locus if and only if its local ring is Gorenstein. -/
@[simp]
theorem mem_fieldGorensteinLocus {z : Z} : z ∈ fieldGorensteinLocus f ↔
    Dualizing.IsGorensteinLocalRing (Z.presheaf.stalk z) := .rfl

/-- A closed point of the Gorenstein locus is closed in $Z$. -/
theorem isClosed_singleton_of_isClosed_fieldGorensteinLocus {u : fieldGorensteinLocus f}
    (hu : IsClosed ({u} : Set (fieldGorensteinLocus f))) :
    IsClosed ({(fieldGorensteinLocus f).ι u} : Set Z) := by
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace f
  have h := (fieldGorensteinLocus f).ι.isOpenEmbedding.preimage_closedPoints
  exact (h ▸ hu : u ∈ (fieldGorensteinLocus f).ι ⁻¹' closedPoints Z)

/-- If $Z$ is equidimensional, then $\omega_Z$ is invertible on the Gorenstein locus. -/
theorem isInvertible_pullback_dualizingSheaf (hd : Equidimensional Z) :
    AlgebraicGeometry.SheafOfModules.IsInvertible (fieldGorensteinLocus f).toScheme.presheaf
      (fieldGorensteinLocus f).toScheme.ringCatSheaf.2
      ((Scheme.Modules.pullback (fieldGorensteinLocus f).ι).obj (dualizingSheaf f)) := by
  let U := fieldGorensteinLocus f
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian Z := { }
  have : CompactSpace U := isCompact_iff_compactSpace.1 (NoetherianSpace.isCompact (U : Set Z))
  have : (dualizingSheaf f).IsCoherent :=
    isCoherent_homology_of_isDualizingComplex (isDualizingComplex_dualizingComplex f) _
  let M := (Scheme.Modules.pullback U.ι).obj (dualizingSheaf f)
  have : M.IsCoherent := isCoherent_pullback U.ι _
  refine DCAG.ModuleDescent.isInvertible_of_isFiniteLocallyFreeOfRank_one _ M
    (AffineOfModuleCategory.isFiniteLocallyFreeOfRank_of_closedPoint_stalks M
      (isFinitePresentation_of_isCoherent M) 1 fun u hu ↦ ?_)
  have hz := isClosed_singleton_of_isClosed_fieldGorensteinLocus f hu
  obtain ⟨e⟩ := nonempty_derivedStalk_iso_single f hz u.2 (ringKrullDim_stalk_eq_natDim f hd hz)
  obtain ⟨-, ⟨e₁⟩⟩ := (Dualizing.exists_iso_single_iff_homology _ _ _).1 ⟨e⟩
  let c {X : Scheme.{u}} (x : X) :
      schemeStalkModuleFunctor x ≅ DCAG.ModuleSkyscraper.modulesStalkFunctor X x :=
    restrictScalarsStalkFunctorIso x
  let i := (Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app (dualizingSheaf f)
  obtain ⟨e₂⟩ := nonempty_linearEquiv_of_restrictScalars (U.ι.stalkMap u).hom
    (ConcreteCategory.bijective_of_isIso (U.ι.stalkMap u))
    ((DCAG.ModuleSkyscraper.modulesStalkFunctor U.toScheme u).obj M)
    ((ModuleCat.restrictScalars _).mapIso ((c u).symm.app M ≪≫
        (schemeStalkModuleFunctor u).mapIso i) ≪≫
      restrictStalkModuleIso U.ι u (dualizingSheaf f) ≪≫ (c (U.ι u)).app _ ≪≫
        (homologyDerivedStalkIso f _ _).symm ≪≫ e₁)
  exact ⟨AffineOfModuleCategory.stalkLinearEquivOverRingCatStalk M u
    (e₂.trans (Finsupp.uniqueLinearEquiv _ _ (default : ULift.{u} (Fin 1))).symm)⟩

/-- If $Z$ is equidimensional of dimension $d$, then on the Gorenstein locus
$f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is $\omega_Z[d]$. -/
theorem nonempty_derivedPullback_dualizingComplex_iso (hd : Equidimensional Z) :
    Nonempty ((Scheme.Modules.derivedPullbackModules (fieldGorensteinLocus f).ι).obj
        (dualizingComplex f) ≅
      ((Scheme.Modules.derivedPullbackModules (fieldGorensteinLocus f).ι).obj
        ((DerivedCategory.singleFunctor Z.Modules 0).obj
          (dualizingSheaf f)))⟦(natDim Z : ℤ)⟧) := by
  let U := fieldGorensteinLocus f
  let e (i : ℤ) := (Scheme.Modules.homologyDerivedPullbackIso U.ι i).app (dualizingComplex f)
  have h (i : ℤ) (hi : i ≠ -(natDim Z : ℤ)) : IsZero ((Scheme.Modules.pullback U.ι).obj
      ((DerivedCategory.homologyFunctor Z.Modules i).obj (dualizingComplex f))) := by
    have := isCoherent_homology_of_isDualizingComplex (isDualizingComplex_dualizingComplex f) i
    have := this.isFiniteType
    have := (isCoherent_pullback U.ι
      ((DerivedCategory.homologyFunctor Z.Modules i).obj (dualizingComplex f))).isFiniteType
    refine SheafOfModules.isZero_of_supp_eq_empty _ ?_
    rw [DCAG.Modules.supp_pullback, Set.preimage_eq_empty_iff, Scheme.Opens.range_ι,
      disjoint_comm]
    refine disjoint_supp_homology_dualizingComplex f U i fun z hzU hz ↦ ?_
    obtain ⟨e⟩ := nonempty_derivedStalk_iso_single f hz hzU (ringKrullDim_stalk_eq_natDim f hd hz)
    exact ((Dualizing.exists_iso_single_iff_homology _ _ _).1 ⟨e⟩).1 i hi
  obtain ⟨i⟩ := DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero _ _
    fun j hj ↦ (h j hj).of_iso (e j)
  obtain ⟨i'⟩ := nonempty_derivedPullback_single_iso U.ι (dualizingSheaf f)
  exact ⟨i ≪≫ (DerivedCategory.singleFunctor _ _).mapIso (e _) ≪≫
    (((DerivedCategory.singleFunctors _).shiftIso (natDim Z : ℤ) (-(natDim Z : ℤ)) 0
      (by lia)).app _).symm ≪≫ (shiftFunctor _ _).mapIso i'.symm⟩

/-- **Lemma 2.1 (2)** (`lem:dualizing`).

Source statement: "Assume that $Z$ is a variety of Krull dimension $d$. Denote by $U$ the
Gorenstein locus of $Z$. Then $\mathbf{L}(e_Z)^\ast \omega_Z$ is an invertible sheaf on $U$ placed
in degree zero, and $\mathbf{L}(e_Z)^\ast f^! \mathcal{O}_{\operatorname{Spec}(k)}$ is isomorphic
to $\mathbf{L}(e_Z)^\ast \omega_Z[d]$."

**The dualizing complex on the Gorenstein locus.**  Let $Z$ be a variety of dimension $d$ and
$e \colon U \to Z$ the inclusion of its Gorenstein locus.  Then $\mathbf{L}e^*\omega_Z$ is an
invertible sheaf in degree zero, and $\mathbf{L}e^*f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is
isomorphic to $\mathbf{L}e^*\omega_Z[d]$. -/
@[paper Lan26n "lem:dualizing" "(2)"]
theorem exists_isInvertible_derivedPullback_dualizingSheaf_iso [IsIntegral Z] :
    ∃ L : (fieldGorensteinLocus f).toScheme.Modules,
      AlgebraicGeometry.SheafOfModules.IsInvertible (fieldGorensteinLocus f).toScheme.presheaf
        (fieldGorensteinLocus f).toScheme.ringCatSheaf.2 L ∧
      Nonempty ((Scheme.Modules.derivedPullbackModules (fieldGorensteinLocus f).ι).obj
          ((DerivedCategory.singleFunctor Z.Modules 0).obj (dualizingSheaf f)) ≅
        (DerivedCategory.singleFunctor _ 0).obj L) ∧
      Nonempty ((Scheme.Modules.derivedPullbackModules (fieldGorensteinLocus f).ι).obj
          (dualizingComplex f) ≅
        ((Scheme.Modules.derivedPullbackModules (fieldGorensteinLocus f).ι).obj
          ((DerivedCategory.singleFunctor Z.Modules 0).obj
            (dualizingSheaf f)))⟦(natDim Z : ℤ)⟧) :=
  have hd : Equidimensional Z := .of_preirreducibleSpace Z
  ⟨_, isInvertible_pullback_dualizingSheaf f hd, nonempty_derivedPullback_single_iso _ _,
    nonempty_derivedPullback_dualizingComplex_iso f hd⟩

end GorensteinLocus

end DCAG.FieldKernels
