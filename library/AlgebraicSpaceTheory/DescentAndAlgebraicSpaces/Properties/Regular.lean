/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/Properties/Regular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Properties.Charts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.Descent.LocalProperties.Regular
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.Serre

/-!
# Regularity descends along flat surjective morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.hasEtaleLocalProperty_isRegular_of_isSurjective_of_isFlat`: a locally
  Noetherian algebraic space is regular if it is the target of a flat surjective morphism from a
  regular one.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- Let `f : X ⟶ Y` be a flat surjective morphism of algebraic spaces over `S`. If `X` is regular
and `Y` is locally Noetherian, then `Y` is regular (see [Stacks, Tag 06MK]). -/
theorem hasEtaleLocalProperty_isRegular_of_isSurjective_of_isFlat
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y)
    (f : X ⟶ Y)
    (hflat : IsFlat B S hS f)
    (hsurj : IsSurjective B S hS f)
    (hYnoeth : HasEtaleLocalProperty B S hS Y (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (hreg : HasEtaleLocalProperty B S hS X (fun T : Scheme.{u} ↦ IsRegular T)) :
    HasEtaleLocalProperty B S hS Y (fun T : Scheme.{u} ↦ IsRegular T) := by
  let T := BigFppfOver.toScheme B S hS
  have hXall :=
    (exists_atlas_iff_forall_etale B S hS X (fun Z : Scheme.{u} ↦ IsRegular Z) hX).mp hreg
  have hYnoethAll :=
    (exists_atlas_iff_forall_etale B S hS Y
      (fun Z : Scheme.{u} ↦ IsLocallyNoetherian Z) hY).mp hYnoeth
  refine (exists_atlas_iff_forall_etale B S hS Y
    (fun Z : Scheme.{u} ↦ IsRegular Z) hY).mpr ?_
  intro V b hb
  obtain ⟨U, a, h, haE, hcomm, -, hhsurj⟩ :=
    exists_etale_chart_square_over B S hS hX hY f V b hb
  have hhSurj : Surjective (T.map h) := hhsurj hsurj
  have hhFlat : Flat (T.map h) := hflat U V a b h haE hb hcomm
  have hVnoeth : IsLocallyNoetherian (T.obj V) := hYnoethAll V b hb
  refine ((isRegular_tfae (T.obj V)).out 1 2 rfl rfl).mpr ⟨hVnoeth, fun y ↦ ?_⟩
  obtain ⟨x, hxy⟩ := hhSurj.surj y
  let R := (T.obj V).presheaf.stalk ((T.map h).base x)
  let Q := (T.obj U).presheaf.stalk x
  let : Algebra R Q := ((T.map h).stalkMap x).hom.toAlgebra
  have : Module.Flat R Q := RingHom.flat_algebraMap_iff.mpr (Flat.stalkMap (T.map h) x)
  have : IsLocalHom (algebraMap R Q) := (T.map h).toLRSHom.prop x
  have : IsRegularLocalRing Q :=
    (((isRegular_tfae (T.obj U)).out 1 2 rfl rfl).mp (hXall U a haE)).2 x
  exact hxy ▸ (IsRegularLocalRing.of_flat_of_isLocalHom Q : IsRegularLocalRing R)

end AlgebraicGeometry.Space

end
