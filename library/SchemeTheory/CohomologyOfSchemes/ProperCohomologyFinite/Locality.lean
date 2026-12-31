/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCohomologyFinite/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.Basic
public import SchemeTheory.Divisors.ReflexiveOpenEquivalence.RestrictStalk
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.PropertiesOfSchemes.RestrictLocality

/-!
# Coherence of higher direct images is local on the base

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism.

## Main results

* `ProperCohomologyFinite.isFiniteType_rightDerivedPlus_of_forall_isAffineOpen`,
  `ProperCohomologyFinite.isCoherent_rightDerivedPlus_of_forall_isAffineOpen`: `Rⁱ f_* F` is of
  finite type, respectively coherent, if it is so over every affine open of `S`.
* `forall_isCoherent_rightDerivedPlus_iff_forall_moduleFinite_cohomology`: the coherence of the
  higher direct images of coherent modules along all proper morphisms is equivalent to the
  finiteness of their cohomology over all affine bases.

## References

* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherenceCriteria
open DCAG.AlgebraicGeometry.CoherentTFAE
open DCAG.AlgebraicGeometry.SchemeHigherDirectImage
open DCAG.Cohomology.AffineBase

universe u

namespace DCAG.AlgebraicGeometry.ProperCohomologyFinite

attribute [local instance] HasDerivedCategory.standard

/-! ### The higher direct images are local on the base -/

/-- If `R ⁱ (f ∣_ V)_*` of the restriction of `F` is of finite type for every affine open `V` of
`S`, then `R ⁱ f_* F` is of finite type. -/
theorem isFiniteType_rightDerivedPlus_of_forall_isAffineOpen {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) (i : ℕ)
    (h : ∀ V : S.affineOpens,
      (((Scheme.Modules.pushforward (f ∣_ (V : S.Opens))).rightDerivedPlus (i : ℤ)).obj
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ (V : S.Opens)).ι).obj F)).IsFiniteType) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus (i : ℤ)).obj F).IsFiniteType := by
  refine _root_.AlgebraicGeometry.isFiniteType_of_iSup_eq_top _
    (fun V : S.affineOpens => (V : S.Opens)) (iSup_affineOpens_eq_top S) fun V => ?_
  have := h V
  exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    (rightDerivedPlusRestrictObjIso f (V : S.Opens) i F)

/-- Let `S` be locally Noetherian.  If `Rⁱ (f ∣_ V)_*` of the restriction of `F` is coherent for
every affine open `V` of `S`, then `Rⁱ f_* F` is coherent. -/
theorem isCoherent_rightDerivedPlus_of_forall_isAffineOpen {X S : Scheme.{u}} (f : X ⟶ S)
    [AlgebraicGeometry.QuasiCompact f] [AlgebraicGeometry.QuasiSeparated f]
    [IsLocallyNoetherian S] (F : X.Modules) [F.IsQuasicoherent] (i : ℕ)
    (h : ∀ V : S.affineOpens,
      (((Scheme.Modules.pushforward (f ∣_ (V : S.Opens))).rightDerived i).obj
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ (V : S.Opens)).ι).obj F)).IsCoherent) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus (i : ℤ)).obj F).IsCoherent := by
  have hft := isFiniteType_rightDerivedPlus_of_forall_isAffineOpen f F i (fun V => by
    have := h V
    obtain ⟨-, _⟩ := isQuasicoherent_isFiniteType_of_isCoherent
      (((Scheme.Modules.pushforward (f ∣_ (V : S.Opens))).rightDerived i).obj
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ (V : S.Opens)).ι).obj F))
    exact DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      ((DCAG.DerivedIndexing.rightDerivedIso
        (Scheme.Modules.pushforward (f ∣_ (V : S.Opens))) i).app
          ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ (V : S.Opens)).ι).obj F)))
  exact isCoherent_of_isQuasicoherent_of_isFiniteType _

/-- If the higher direct image `Rⁱ f_* F` indexed by the integers is coherent, then so is the one
indexed by the natural numbers. -/
private theorem isCoherent_rightDerived_of_rightDerivedPlus {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) (i : ℕ)
    [(((Scheme.Modules.pushforward f).rightDerivedPlus (i : ℤ)).obj F).IsCoherent] :
    (((Scheme.Modules.pushforward f).rightDerived i).obj F).IsCoherent :=
  CoherentDevissage.isCoherent_of_iso
    ((DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) i).app F)

/-! ### The two finiteness statements are equivalent -/

/-- **Stacks 02O5.** The higher direct images of coherent modules along proper morphisms to locally
Noetherian schemes are coherent if and only if the cohomology of the coherent modules on schemes
proper over affine locally Noetherian schemes is finite over the ring of the base. -/
theorem forall_isCoherent_rightDerivedPlus_iff_forall_moduleFinite_cohomology :
    (∀ (X S : Scheme.{u}) (f : X ⟶ S), IsProper f → IsLocallyNoetherian S →
        ∀ F : X.Modules, F.IsCoherent → ∀ i : ℕ,
          (((Scheme.Modules.pushforward f).rightDerivedPlus (i : ℤ)).obj F).IsCoherent) ↔
      (∀ (X S : Scheme.{u}) (f : X ⟶ S), IsProper f → IsAffine S → IsLocallyNoetherian S →
        ∀ F : X.Modules, F.IsCoherent → ∀ i : ℕ,
          Module.Finite Γ(S, ⊤) ((ModuleCat.restrictScalars f.appTop.hom).obj
            (((moduleGlobalSections X).rightDerived i).obj F))) := by
  refine ⟨fun h X S f hf _ hSN F hF i => ?_, fun h X S f _ _ F hF i => ?_⟩
  · have := SheafOfModules.isQuasicoherent_of_isCoherent F
    have := h X S f hf hSN F hF i
    exact moduleFinite_cohomology_of_isCoherent f F i
      (isCoherent_rightDerived_of_rightDerivedPlus f F i)
  · have hXN : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    have := SheafOfModules.isQuasicoherent_of_isCoherent F
    refine isCoherent_rightDerivedPlus_of_forall_isAffineOpen f F i fun V => ?_
    have hG := ReflexiveModules.isCoherent_restrict_of_isOpenImmersion (f ⁻¹ᵁ (V : S.Opens)).ι F
      inferInstance
    have := SheafOfModules.isQuasicoherent_of_isCoherent
      ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ (V : S.Opens)).ι).obj F)
    exact isCoherent_of_moduleFinite_cohomology (f ∣_ (V : S.Opens)) _ i
      (h _ _ (f ∣_ (V : S.Opens)) inferInstance V.2 inferInstance _ hG i)

end DCAG.AlgebraicGeometry.ProperCohomologyFinite

end
