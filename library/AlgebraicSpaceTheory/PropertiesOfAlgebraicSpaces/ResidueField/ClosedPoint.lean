/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ResidueField.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ClosedPointLocalRing
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleGerm

/-!
# Residue fields and local rings at closed points

The points of an algebraic space that the spectra of a residue field and of a local ring reach.

## Main results

* `Perfectness.mem_range_ptsMap_of_isClosedPt`: let `T` be the spectrum of a local ring `R` and `i :
  T₀ ⟶ T` the inclusion of the spectrum of the residue field.
* `SingularityCategory.ptsMap_residueFieldObjectHom_comp_localHom`: let `(U, u)` be an étale germ of
  `(S', p)`.
* `SingularityCategory.ptsMap_localHom_of_isClosedPt`: let `(U, u)` be an étale germ of `(S', p)`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.Perfectness

open DCAG.AlgebraicSpace

/-- Let `T` be the spectrum of a local ring `R` and `i : T₀ ⟶ T` the inclusion of the spectrum of
the residue field.  Every closed point of the algebraic space `T` lies in the image of `i`. -/
theorem mem_range_ptsMap_of_isClosedPt {R : Type u} [CommRing R] [IsLocalRing R]
    {T T₀ : BigFppfOver B S hS} (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R))
    (e₀ : (BigFppfOver.toScheme B S hS).obj T₀ ≅ Spec (.of (IsLocalRing.ResidueField R)))
    (i : T₀ ⟶ T) (hi : (BigFppfOver.toScheme B S hS).map i ≫ e.hom =
      e₀.hom ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    (s : Pts (Space.yonedaSpace B S hS T)) (hs : IsClosedPt s) :
    s ∈ Set.range (ptsMap (representedSpaceMap B S hS i)) := by
  -- the image of `s` in `Spec R` is the closed point
  have hc := (AlgebraicSpace.pointsToScheme_eq_closedPoint_of_isClosedPt e hs).symm
  -- so is the image of the point of `Spec k`
  let t₀ := e₀.inv (IsLocalRing.closedPoint (IsLocalRing.ResidueField R))
  obtain ⟨t, ht⟩ := surjective_pointsToScheme B S hS T₀ t₀
  refine ⟨t, injective_pointsToScheme B S hS T ?_⟩
  refine (pointsToScheme_pointsMap B S hS i t).trans (e.schemeIsoToHomeo.injective ?_)
  have h₁ : e.hom ((BigFppfOver.toScheme B S hS).map i t₀) =
      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) (e₀.hom t₀) := congr($hi t₀)
  have h₂ : e₀.hom t₀ = IsLocalRing.closedPoint (IsLocalRing.ResidueField R) :=
    e₀.schemeIsoToHomeo.apply_symm_apply _
  rw [ht]
  refine h₁.trans ((congrArg _ h₂).trans (Eq.trans ?_ hc))
  exact IsLocalRing.comap_closedPoint (IsLocalRing.residue R)

end DCAG.Perfectness

namespace DCAG.SingularityCategory

section

open AlgebraicSpace

variable {S' Y : AlgebraicSpaces B S hS}

/-- Let `(U, u)` be an étale germ of `(S', p)`.  Every point of `Spec κ(u)` lies over `p`. -/
theorem ptsMap_residueFieldObjectHom_comp_localHom {p : Pts S'} (s : EtaleGerm S' p)
    (q : Pts (Space.yonedaSpace B S hS (AlgebraicSpace.residueFieldObject s.U s.point))) :
    ptsMap (representedSpaceMap B S hS (residueFieldObjectHom s.U s.point) ≫ s.localHom) q = p := by
  let c : AlgebraicSpace.residueFieldObject s.U s.point ⟶ s.U :=
    residueFieldObjectHom s.U s.point ≫ stalkObjectHom s.U s.point
  have hb : representedSpaceMap B S hS (residueFieldObjectHom s.U s.point) ≫ s.localHom =
      representedSpaceMap B S hS c ≫ s.hom :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ s.hom)
      (ObjectProperty.hom_ext _ (yoneda.map_comp _ _).symm))
  obtain ⟨y, rfl⟩ :=
    (pointsEquivScheme B S hS (AlgebraicSpace.residueFieldObject s.U s.point)).symm.surjective q
  rw [hb]
  exact s.ptsMap_representedSpaceMap_comp_hom c y (Scheme.fromSpecResidueField_apply s.point y)

/-- Let `(U, u)` be an étale germ of `(S', p)`.  Every closed point of `Spec 𝒪_{U,u}` lies over
`p`. -/
theorem ptsMap_localHom_of_isClosedPt {p : Pts S'} (s : EtaleGerm S' p) {q : Pts s.localSpace}
    (hq : IsClosedPt q) : ptsMap s.localHom q = p := by
  obtain ⟨q, rfl⟩ := Perfectness.mem_range_ptsMap_of_isClosedPt
    (R := ((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk s.point) (Iso.refl _) (Iso.refl _)
    (residueFieldObjectHom s.U s.point) ((Category.comp_id _).trans (Category.id_comp _).symm) q hq
  exact (congrFun (pointsMap_comp B S hS _ _ _) q).symm.trans
    (ptsMap_residueFieldObjectHom_comp_localHom s q)

end

end DCAG.SingularityCategory
