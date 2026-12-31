/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalProperties/EtaleLocalList.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.FibreLocalRing
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinTransport
public import Preliminaries.MoreOnAlgebra.Etale.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.Descent.LocalProperties.CohenMacaulay
public import SchemeTheory.Descent.LocalProperties.Jacobson
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.Descent.LocalProperties.Regular
public import SchemeTheory.Descent.LocalProperties.RegularInCodimension
public import SchemeTheory.Descent.SchemeProperty.ReducedSmoothLocal
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic

/-!
# Properties of schemes that are local for the étale topology

The ten properties of Tag 03E7: locally Noetherian, Jacobson, locally Noetherian and $(S_k)$,
Cohen–Macaulay, Gorenstein, reduced, normal, locally Noetherian and $(R_k)$, regular, and Nagata.

## Main results

* `AlgebraicGeometry.jacobsonSpace_isLocal_etale`,
  `AlgebraicGeometry.isLocallyNoetherian_and_hasPropertySk_isLocal_etale`,
  `AlgebraicGeometry.isCohenMacaulay_isLocal_etale`, `AlgebraicGeometry.isGorenstein_isLocal_etale`,
  `AlgebraicGeometry.isLocallyNoetherian_and_isRegularInCodimension_isLocal_etale`: items (2) to (5)
  and (8).
* The other items are theorems of other modules, which get the tag here.

## References

* [Stacks Project, Tag 03E7](https://stacks.math.columbia.edu/tag/03E7)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Étale coverings are smooth coverings. -/
private theorem etalePrecoverage_le_smoothPrecoverage :
    Scheme.etalePrecoverage.{u} ≤
      Scheme.precoverage (@Smooth.{u} : MorphismProperty Scheme.{u}) :=
  Scheme.precoverage_mono fun _ _ f hf ↦ by
    let : Etale f := hf
    infer_instance

/-! ### Item (1): locally Noetherian -/

add_to_stacks 03E7 "item (1): locally Noetherian, by Stacks 034C" isLocallyNoetherian_isLocal_etale

/-! ### Item (2): Jacobson -/

/-- Being a Jacobson scheme is local for the étale topology (Tag 03E7 (2)). -/
@[stacks 03E7 "item (2): Jacobson, by Stacks 0368"]
instance jacobsonSpace_isLocal_etale :
    ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ JacobsonSpace X) Scheme.etalePrecoverage :=
  ObjectProperty.IsLocal.of_le Scheme.etalePrecoverage_le_fppfPrecoverage

/-! ### Item (3): locally Noetherian and `(S_k)` -/

/-- Being locally Noetherian with Serre's condition $(S_k)$ is local for the étale topology (Tag
03E7 (3)). -/
@[stacks 03E7 "item (3): locally Noetherian and (S_k), by Stacks 036A"]
instance isLocallyNoetherian_and_hasPropertySk_isLocal_etale (k : ℕ) :
    ObjectProperty.IsLocal
      (fun X : Scheme.{u} ↦ ∃ h : IsLocallyNoetherian X, @HasPropertySk X h k)
      Scheme.etalePrecoverage :=
  ObjectProperty.IsLocal.of_le Scheme.etalePrecoverage_le_syntomicPrecoverage

/-! ### Item (4): Cohen-Macaulay -/

/-- Being a Cohen–Macaulay scheme is local for the étale topology (Tag 03E7 (4)). -/
@[stacks 03E7 "item (4): Cohen-Macaulay, by Stacks 036B"]
instance isCohenMacaulay_isLocal_etale :
    ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ IsCohenMacaulay X) Scheme.etalePrecoverage :=
  ObjectProperty.IsLocal.of_le Scheme.etalePrecoverage_le_syntomicPrecoverage

/-! ### Item (5): Gorenstein -/

/-- A scheme étale over a Gorenstein scheme is Gorenstein. -/
theorem isGorenstein_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] [IsGorenstein Y] :
    IsGorenstein X := by
  have hN : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine (isGorenstein_iff X).2 ⟨hN, fun x ↦ ?_⟩
  obtain ⟨hNx, hGx⟩ := (noetherianGorenstein_iff_of_etale f x).2
    ⟨inferInstance, IsGorenstein.isGorensteinLocalRing (f x)⟩
  exact hGx

/-- Gorenstein schemes are closed under isomorphisms. -/
private instance isGorenstein_isClosedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms (fun X : Scheme.{u} ↦ IsGorenstein X) :=
  ⟨fun e hX ↦ by
    have : IsGorenstein _ := hX
    exact isGorenstein_of_etale e.inv⟩

/-- Being a Gorenstein scheme is local for the étale topology (Tag 03E7 (5)). -/
@[stacks 03E7 "item (5): Gorenstein, the étale case of Stacks 0C01"]
instance isGorenstein_isLocal_etale :
    ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ IsGorenstein X) Scheme.etalePrecoverage where
  component {X R} hR Y f hf hX := by
    have : Etale f := hR.2 hf
    have : IsGorenstein X := hX
    exact isGorenstein_of_etale f
  of_presieve {X R} hR H := by
    have hN : IsLocallyNoetherian X :=
      ObjectProperty.of_presieve (P := fun X : Scheme.{u} ↦ IsLocallyNoetherian X) hR
        fun _ _ hf ↦ (H hf).toIsLocallyNoetherian
    refine (isGorenstein_iff X).2 ⟨hN, fun x ↦ ?_⟩
    obtain ⟨Y, f, hf, y, hy⟩ :=
      (Presieve.mem_comap_jointlySurjectivePrecoverage_iff Scheme.forget).1 hR.1 x
    have : Etale f := hR.2 hf
    have hY : IsGorenstein Y := H hf
    subst hy
    obtain ⟨hNy, hGy⟩ := (noetherianGorenstein_iff_of_etale f y).1
      ⟨inferInstance, IsGorenstein.isGorensteinLocalRing y⟩
    exact hGy

/-! ### Item (6): reduced -/

add_to_stacks 03E7 "item (6): reduced, by Stacks 034E" isReduced_isLocal_etale

/-! ### Item (7): normal -/

add_to_stacks 03E7 "item (7): normal, by Stacks 034F" isLocal_isNormal_etalePrecoverage

/-! ### Item (8): locally Noetherian and `(R_k)` -/

/-- Being locally Noetherian and regular in codimension $k$ is local for the étale topology (Tag
03E7 (8)). -/
@[stacks 03E7 "item (8): locally Noetherian and (R_k), by Stacks 036C",
  ega "IV 17.5.8" "(iii), special case"]
instance isLocallyNoetherian_and_isRegularInCodimension_isLocal_etale (k : ℕ) :
    ObjectProperty.IsLocal
      (fun X : Scheme.{u} ↦ IsLocallyNoetherian X ∧ IsRegularInCodimension X k)
      Scheme.etalePrecoverage :=
  ObjectProperty.IsLocal.of_le etalePrecoverage_le_smoothPrecoverage

/-! ### Item (9): regular -/

add_to_stacks 03E7 "item (9): regular, by Stacks 036D" isRegular_isLocal_etale

/-! ### Item (10): Nagata -/

add_to_stacks 03E7 "item (10): Nagata, by Stacks 036E" isNagataScheme_isLocal_etale

end AlgebraicGeometry
