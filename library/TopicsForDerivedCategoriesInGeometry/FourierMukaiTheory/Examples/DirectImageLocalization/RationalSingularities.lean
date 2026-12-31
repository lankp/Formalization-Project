/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Schemes
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Normal
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Isomorphism
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.PoincareBundle.Product
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.RationalSingularities.LocalRing

/-!
# Regular schemes have rational singularities

A Noetherian scheme has rational singularities if it is normal and has a proper birational
morphism `h` from a regular scheme with `𝒪 ≅ Rh_*𝒪`
(`HasRationalSingularitiesScheme`, [Lan26m, Definition 8.16]).  A regular one has them, with the
identity for `h`.
The algebraic space that the scheme represents has rational singularities as well.

## Main results

* `DCAG.Examples.hasRationalSingularitiesScheme_of_isRegular`: regular Noetherian schemes
  have rational singularities.
* `DCAG.Examples.hasRationalSingularitiesSpace_yonedaSpace_of_isRegular`: so do the
  algebraic spaces that they represent.
* `DCAG.Examples.hasRationalSingularitiesRing_of_isRegular`: so do regular Noetherian rings.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 8.16.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.Examples

open DCAG.AlgebraicSpace DCAG.DirectImageLocalization

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A regular Noetherian scheme has rational singularities ([Lan26m, Definition 8.16]): take the
identity as the resolution. -/
theorem hasRationalSingularitiesScheme_of_isRegular (T : BigFppfOver B S hS)
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (hT : IsRegular ((BigFppfOver.toScheme B S hS).obj T)) :
    HasRationalSingularitiesScheme T := by
  have h1 : (BigFppfOver.toScheme B S hS).map (𝟙 T) = 𝟙 _ := CategoryTheory.Functor.map_id _ T
  have hp : IsProper ((BigFppfOver.toScheme B S hS).map (𝟙 T)) := h1 ▸ inferInstance
  have hi : IsIso ((BigFppfOver.toScheme B S hS).map (𝟙 T)) := h1 ▸ inferInstance
  refine ⟨isNormal_of_isRegular _ hT, T, 𝟙 T, hT, hp,
    (isBirationalHom_schemeSpaceMap_iff (𝟙 T)).2 ?_, ?_⟩
  · exact isBirational_of_dense_of_isIso _ ⊤ dense_univ dense_univ
  · rw [schemeSpaceMap_id]
    exact isStructureUnitIso_of_isomorphism (Iso.refl _)

/-- The algebraic space represented by a regular Noetherian scheme has rational singularities
([Lan26m, Definition 8.16]). -/
theorem hasRationalSingularitiesSpace_yonedaSpace_of_isRegular (T : BigFppfOver B S hS)
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (hT : IsRegular ((BigFppfOver.toScheme B S hS).obj T)) :
    HasRationalSingularitiesSpace (yonedaSpace B S hS T) :=
  ⟨T, 𝟙 _, inferInstance, isSurjective_id B S hS _, isEtale_id B S hS _,
    hasRationalSingularitiesScheme_of_isRegular T hT⟩

/-- A regular Noetherian ring whose spectrum lies in the site has rational singularities
([Lan26m, Definition 8.16]). -/
theorem hasRationalSingularitiesRing_of_isRegular {A : Type u} [CommRing A] [IsNoetherianRing A]
    (hA : B.Contains (Spec (.of A))) (p : Spec (.of A) ⟶ S) (hr : IsRegular (Spec (.of A))) :
    HasRationalSingularitiesRing B S hS A := by
  let T : BigFppfOver B S hS := Over.mk (⟨p⟩ : B.obj hA ⟶ B.obj hS)
  have : _root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T) :=
    inferInstanceAs (_root_.AlgebraicGeometry.IsNoetherian (Spec (.of A)))
  exact ⟨T, ⟨Iso.refl _⟩, hasRationalSingularitiesScheme_of_isRegular T hr⟩

end DCAG.Examples
