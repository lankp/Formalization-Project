/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/F6Rank89/IdealSheafStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
public import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.RegularStalk

/-!
# Stalks of ideal sheaves and of flat preimmersions

## Main results

* `AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support`: the stalk of an ideal sheaf
  is the unit ideal exactly outside its support.
* `AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion`: the stalk of the ideal sheaf of
  a closed immersion is the kernel of the map of local rings.
* `AlgebraicGeometry.isIso_stalkMap_of_flat_preimmersion`: a flat preimmersion induces isomorphisms
  on local rings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace IdealSheafData

/-- The stalk of an ideal sheaf at `x` is the unit ideal if and only if `x` lies outside its
support. -/
theorem stalk_eq_top_iff_not_mem_support {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    stalk I x = ⊤ ↔ x ∉ I.support := by
  have hle : stalk I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔ x ∈ I.support := by
    have key : ∀ (U : X.affineOpens) (hxU : x ∈ U.1) (s : Γ(X, U.1)),
        (X.presheaf.germ U.1 x hxU).hom s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
          x ∉ X.basicOpen s := fun U hxU s ↦ by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Scheme.mem_basicOpen X s x hxU]
    simp only [stalk, iSup_le_iff, Scheme.IdealSheafData.mem_support_iff, Scheme.mem_zeroLocus_iff]
    constructor
    · intro h U s hs
      by_cases hxU : x ∈ U.1
      · exact (key U hxU s).mp (h U hxU (Ideal.mem_map_of_mem _ hs))
      · exact fun hbasic ↦ hxU (X.basicOpen_le s hbasic)
    · intro h U hx
      rw [Ideal.map_le_iff_le_comap]
      exact fun s hs ↦ (key U hx s).mpr (h U s hs)
  rw [← hle]
  refine ⟨fun h hle' ↦ ?_, fun h ↦ not_not.mp fun hne ↦ h (IsLocalRing.le_maximalIdeal hne)⟩
  rw [h, top_le_iff] at hle'
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top hle'

/-- For a closed immersion, the stalk of its kernel ideal sheaf at the image of a point is the
kernel of the induced map of local rings. -/
theorem stalk_ker_of_isClosedImmersion {X C : Scheme.{u}} (f : C ⟶ X) [IsClosedImmersion f]
    (x : C) : stalk f.ker (f x) = RingHom.ker (f.stalkMap x).hom := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let R := Γ(X, U)
  let B := Γ(C, V)
  let Rp := X.presheaf.stalk (f x)
  let Bp := C.presheaf.stalk x
  let p := hU.primeIdealOf ⟨f x, hxU⟩
  let q := hV.primeIdealOf ⟨x, hxU⟩
  let α : R →+* B := (f.app U).hom
  let : Algebra R Rp := X.presheaf.algebra_section_stalk ⟨f x, hxU⟩
  let : Algebra B Bp := C.presheaf.algebra_section_stalk (⟨x, hxU⟩ : V)
  have : IsLocalization.AtPrime Rp p.asIdeal := hU.isLocalization_stalk ⟨f x, hxU⟩
  have : IsLocalization.AtPrime Bp q.asIdeal := hV.isLocalization_stalk ⟨x, hxU⟩
  have hpq : q.asIdeal.comap α = p.asIdeal := by
    have h := hU.comap_primeIdealOf_appLE U V hV (le_refl _) hxU
    simpa only [R, B, α, p, q, V, Scheme.Hom.appLE_eq_app,
      PrimeSpectrum.comap_asIdeal] using congrArg PrimeSpectrum.asIdeal h
  have hT : p.asIdeal.primeCompl.map α = q.asIdeal.primeCompl := by
    simpa only [hpq] using
      Ideal.map_primeCompl_comap_of_surjective α (f.app_surjective U hU) q.asIdeal
  have hle : p.asIdeal.primeCompl ≤ q.asIdeal.primeCompl.comap α :=
    Submonoid.map_le_iff_le_comap.mp hT.le
  have hmap : (f.stalkMap x).hom = IsLocalization.map Bp α hle := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    rw [IsLocalization.map_comp]
    exact congrArg CommRingCat.Hom.hom (f.germ_stalkMap U x hxU)
  rw [IdealSheafData.stalk_eq_map_germ _ _ ⟨U, hU⟩ hxU, Scheme.Hom.ker_apply, hmap]
  exact (IsLocalization.ker_map Bp α hT).symm

end IdealSheafData

/-- A flat preimmersion induces isomorphisms on local rings. -/
theorem isIso_stalkMap_of_flat_preimmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [IsPreimmersion f] (x : X) : IsIso (f.stalkMap x) := by
  let : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    (Flat.iff_flat_stalkMap f).mp ‹Flat f› x
  have : IsLocalHom
      (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) := by
    change IsLocalHom (f.stalkMap x).hom
    infer_instance
  have : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (f.stalkMap x).hom :=
    FaithfulSMul.algebraMap_injective _ _
  have hsurj : Function.Surjective (f.stalkMap x).hom := Scheme.Hom.stalkMap_surjective f x
  exact (ConcreteCategory.isIso_iff_bijective (f.stalkMap x)).mpr ⟨hinj, hsurj⟩

end AlgebraicGeometry
