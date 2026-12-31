/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleToposRingedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleToposMorphism

/-!
# The morphism of ringed topoi `S_étale ⟶ S_Zar`

For a scheme `S` the inclusion of the small Zariski site into the small étale site gives a morphism
of ringed topoi `ε`. Its underlying morphism of topoi is
`AlgebraicGeometry.SmallEtale.toZariskiMorphismOfTopoi`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.toZariskiAbstractRingedToposHom`: the morphism of ringed topoi `ε`.
* `AlgebraicGeometry.SmallEtale.invCommRingIso`: the inverse image of sheaves of commutative rings
  along `ε` is their pullback along the inclusion of sites.

## Main results

* `AlgebraicGeometry.SmallEtale.toZariskiAbstractRingedToposHom_fSharpInverseImage`: the map
  `ε⁻¹𝒪_S ⟶ 𝒪` of `ε`.

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
* [Stacks Project, Tag 08H7](https://stacks.math.columbia.edu/tag/08H7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopologicalSpace
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The direct image of sheaves of commutative rings along the morphism of topoi `ε` is
restriction along the inclusion of the small Zariski site. The comparison is the identity on
sections. -/
noncomputable def pushCommRingIso :
    pushforwardCommRingFunctor.{u, u, u, u + 1, u, u} (toposHom B S hS) ≅
      (opensToSmallEtale B S hS).sheafPushforwardContinuous CommRingCat.{u}
        (Opens.grothendieckTopology ↥S) (topology B S hS) :=
  NatIso.ofComponents
    (fun O ↦ restrictionCommRingIso (Opens.grothendieckTopology ↥S) (topology B S hS)
      (opensToSmallEtale B S hS) O)
    (fun a ↦ restrictionCommRingIso_naturality (Opens.grothendieckTopology ↥S)
      (topology B S hS) (opensToSmallEtale B S hS) a)

/-- The direct image along `ε` of the structure sheaf of the small étale site is its restriction
to the small Zariski site. -/
noncomputable abbrev pushforwardStructureIso :
    (pushforwardCommRingFunctor.{u, u, u, u + 1, u, u} (toposHom B S hS)).obj
        (ringedTopos B S hS).O ≅
      ((opensToSmallEtale B S hS).sheafPushforwardContinuous CommRingCat.{u}
        (Opens.grothendieckTopology ↥S) (topology B S hS)).obj (ringedTopos B S hS).O :=
  (pushCommRingIso B S hS).app (ringedTopos B S hS).O

/-- The morphism of ringed topoi `ε : S_étale ⟶ S_Zar`. -/
noncomputable def toZariskiAbstractRingedToposHom :
    AlgebraicGeometry.RingedToposHom (ringedTopos B S hS) S.zariskiRingedTopos where
  toToposHom := toZariskiMorphismOfTopoi B S hS
  fSharp := commRingStructureMap B S hS ≫ (pushforwardStructureIso B S hS).inv

/-- The underlying morphism of topoi of `ε` is `toZariskiMorphismOfTopoi`. -/
@[simp]
theorem toZariskiAbstractRingedToposHom_toToposHom :
    (toZariskiAbstractRingedToposHom B S hS).toToposHom = toZariskiMorphismOfTopoi B S hS := rfl

/-- The structure map of `ε` is `commRingStructureMap` followed by the inverse of
`pushforwardStructureIso`. -/
@[simp]
theorem toZariskiAbstractRingedToposHom_fSharp :
    (toZariskiAbstractRingedToposHom B S hS).fSharp =
      commRingStructureMap B S hS ≫ (pushforwardStructureIso B S hS).inv := rfl

/-! ### The two inverse images of sheaves of commutative rings -/

/-- The inverse image of sheaves of commutative rings along the morphism of topoi `ε` is their
pullback along the inclusion of the small Zariski site. -/
noncomputable def invCommRingIso :
    inverseImageCommRingFunctor.{u, u, u, u + 1, u, u} (toposHom B S hS) ≅
      inverseImageCommRing B S hS :=
  Adjunction.leftAdjointUniq
    ((commRingImageAdjunction.{u, u, u, u + 1, u, u} (toposHom B S hS)).ofNatIsoRight
      (pushCommRingIso B S hS))
    (inverseImageCommRingAdjunction B S hS)

section

universe v₀ u₀ v₁ u₁

variable {𝒞 : Type u₀} [Category.{v₀} 𝒞] {𝒟 : Type u₁} [Category.{v₁} 𝒟]

/-- For two left adjoints of the same functor, the transposes of a morphism differ by the
comparison of the two left adjoints. -/
theorem homEquiv_symm_comp_leftAdjointUniq {L₁ L₂ : 𝒞 ⥤ 𝒟} {R : 𝒟 ⥤ 𝒞}
    (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R) (Y : 𝒞) (X : 𝒟) (φ : Y ⟶ R.obj X) :
    (adj₁.homEquiv Y X).symm φ =
      (Adjunction.leftAdjointUniq adj₁ adj₂).hom.app Y ≫ (adj₂.homEquiv Y X).symm φ := by
  refine (adj₁.homEquiv Y X).injective ?_
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    Adjunction.unit_leftAdjointUniq_hom_app, ← Adjunction.homEquiv_unit,
    Equiv.apply_symm_apply]

end

/-- The map `ε⁻¹𝒪_S ⟶ 𝒪` of the morphism of ringed topoi `ε` is `inverseImageStructureMap`, up to
the comparison `invCommRingIso` of the two inverse images. -/
theorem toZariskiAbstractRingedToposHom_fSharpInverseImage :
    (toZariskiAbstractRingedToposHom B S hS).fSharpInverseImage =
      (invCommRingIso B S hS).hom.app S.zariskiCommRingSheaf ≫
        inverseImageStructureMap B S hS := by
  have h := homEquiv_symm_comp_leftAdjointUniq
    ((commRingImageAdjunction.{u, u, u, u + 1, u, u} (toposHom B S hS)).ofNatIsoRight
      (pushCommRingIso B S hS))
    (inverseImageCommRingAdjunction B S hS) S.zariskiCommRingSheaf
    (commRingStructureSheaf B S hS) (commRingStructureMap B S hS)
  exact (Adjunction.homEquiv_ofNatIsoRight_symm_apply
    (commRingImageAdjunction.{u, u, u, u + 1, u, u} (toposHom B S hS))
    (pushCommRingIso B S hS) (commRingStructureMap B S hS)).symm.trans h

end AlgebraicGeometry.SmallEtale

end
