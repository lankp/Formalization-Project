/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/ExactCompositionComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMapFunctoriality
public import Preliminaries.DerivedCategories.DerivedCategory.BaseChangeBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusComparisons

/-!
# The right derived functor of a composition with an exact functor on the bounded below derived
category

Let `F : 𝒜 ⥤ ℬ` and `G : ℬ ⥤ 𝒞` be additive functors with `G` exact, and `e : F ⋙ G ≅ H`.

## Main definitions

* `CategoryTheory.Functor.rightDerivedFunctorPlusCompIsoOfExact`: the isomorphism `RG ∘ RF ≅ RH` of
  functors on `D⁺(𝒜)`.

## Main results

* `CategoryTheory.Functor.rightDerivedFunctorPlusCompIsoOfExact_fac`: this isomorphism and the units
  of `RF`, `RG` and `RH`.
* `CategoryTheory.Functor.rightDerivedFunctorPlusCompIsoOfExact_inv_app`: the formula for its
  inverse if the units are isomorphisms.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 05T2](https://stacks.math.columbia.edu/tag/05T2)
-/

@[expose] public noncomputable section

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Limits

namespace CategoryTheory.Functor

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {A : Type u} {B : Type u'} {C : Type u''}
  [Category.{v} A] [Category.{v'} B] [Category.{v''} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [HasDerivedCategory.{w''} C]
  [EnoughInjectives A] [EnoughInjectives B]
  (F : A ⥤ B) (G : B ⥤ C) (H : A ⥤ C) [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (e : F ⋙ G ≅ H)

/-- For `G` exact and `e : F ⋙ G ≅ H`, the isomorphism `RG ∘ RF ≅ R(G ∘ F) ≅ RH`. -/
def rightDerivedFunctorPlusCompIsoOfExact :
    F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ≅ H.rightDerivedFunctorPlus :=
  (rightDerivedFunctorPlusCompIsoOfRightAcyclic F G
      (fun I _ ↦ G.rightAcyclic_of_exact (F.obj I))).symm ≪≫
    rightDerivedFunctorPlusNatIso e

/-- The map `RG ∘ RF ⟶ RH` is the inverse of the canonical map `R(G ∘ F) ⟶ RG ∘ RF` followed by the
map induced by `e`. -/
theorem rightDerivedFunctorPlusCompIsoOfExact_hom :
    (rightDerivedFunctorPlusCompIsoOfExact F G H e).hom =
      (rightDerivedFunctorPlusCompIsoOfRightAcyclic F G
          (fun I _ ↦ G.rightAcyclic_of_exact (F.obj I))).inv ≫
        (rightDerivedFunctorPlusNatIso e).hom := rfl

/-- The composition `G(F(N)) ⟶ RG(F(N)) ⟶ RG(RF(N)) ≅ RH(N)` is `e` followed by the unit of `RH`. -/
theorem rightDerivedFunctorPlusCompIsoOfExact_fac (N : HomotopyCategory.Plus A) :
    G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj N) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app N) ≫
          (rightDerivedFunctorPlusCompIsoOfExact F G H e).hom.app
            (DerivedCategory.Plus.Qh.obj N) =
      DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusCompIso e).hom.app N) ≫
        H.rightDerivedFunctorPlusUnith.app N := by
  have hhom : (rightDerivedFunctorPlusCompIsoOfRightAcyclic F G
      (fun I _ ↦ G.rightAcyclic_of_exact (F.obj I))).hom =
      rightDerivedFunctorPlusComp F G := rfl
  have h1 : G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj N) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnith.app N) =
      DerivedCategory.Plus.Qh.map
          ((mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom.app N) ≫
        (F ⋙ G).rightDerivedFunctorPlusUnith.app N ≫
          (rightDerivedFunctorPlusCompIsoOfRightAcyclic F G
            (fun I _ ↦ G.rightAcyclic_of_exact (F.obj I))).hom.app
              (DerivedCategory.Plus.Qh.obj N) := by
    rw [hhom, rightDerivedFunctorPlusComp_fac_app F G N, ← Category.assoc,
      ← DerivedCategory.Plus.Qh.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h2 := rightDerivedNatTrans_app (F ⋙ G).rightDerivedFunctorPlus
    H.rightDerivedFunctorPlus (F ⋙ G).rightDerivedFunctorPlusUnith
    H.rightDerivedFunctorPlusUnith (HomotopyCategory.Plus.quasiIso A)
    (isoWhiskerRight (mapHomotopyCategoryPlusNatIso e) DerivedCategory.Plus.Qh).hom N
  have h3 : (mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom.app N ≫
      (mapHomotopyCategoryPlusNatIso e).hom.app N =
      (mapHomotopyCategoryPlusCompIso e).hom.app N := by
    exact DCAG.Cohomology.BaseChange.mapHomotopyCategoryPlusCompIso_refl_hom_comp
      (DCAG.Cohomology.BaseChange.mapPlus e.hom |>.app N)
  rw [rightDerivedFunctorPlusCompIsoOfExact_hom, NatTrans.comp_app, ← Category.assoc,
    ← Category.assoc, h1]
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_app_assoc, rightDerivedFunctorPlusNatIso, rightDerivedNatIso_hom, h2,
    ← Category.assoc, isoWhiskerRight_hom, Functor.whiskerRight_app,
    ← DerivedCategory.Plus.Qh.map_comp, h3]

/-- If the units of `RF`, `RG` and `RH` are isomorphisms, then `RH(N) ≅ RG(RF(N)) ≅ RG(F(N)) ≅
G(F(N))` is `RH(N) ≅ H(N)` followed by the inverse of `e`. -/
theorem rightDerivedFunctorPlusCompIsoOfExact_inv_app
    [IsIso F.rightDerivedFunctorPlusUnith] [IsIso G.rightDerivedFunctorPlusUnith]
    [IsIso H.rightDerivedFunctorPlusUnith] (N : HomotopyCategory.Plus A) :
    (rightDerivedFunctorPlusCompIsoOfExact F G H e).inv.app
          (DerivedCategory.Plus.Qh.obj N) ≫
        G.rightDerivedFunctorPlus.map
            ((asIso F.rightDerivedFunctorPlusUnith).inv.app N) ≫
          (asIso G.rightDerivedFunctorPlusUnith).inv.app
            (F.mapHomotopyCategoryPlus.obj N) =
      (asIso H.rightDerivedFunctorPlusUnith).inv.app N ≫
        DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusCompIso e).inv.app N) := by
  let a := (asIso G.rightDerivedFunctorPlusUnith).app (F.mapHomotopyCategoryPlus.obj N)
  let b := G.rightDerivedFunctorPlus.mapIso ((asIso F.rightDerivedFunctorPlusUnith).app N)
  let c := (rightDerivedFunctorPlusCompIsoOfExact F G H e).app (DerivedCategory.Plus.Qh.obj N)
  let d := DerivedCategory.Plus.Qh.mapIso ((mapHomotopyCategoryPlusCompIso e).app N)
  have h : a ≪≫ b ≪≫ c = d ≪≫ (asIso H.rightDerivedFunctorPlusUnith).app N :=
    Iso.ext (rightDerivedFunctorPlusCompIsoOfExact_fac F G H e N)
  exact (Category.assoc c.inv b.inv a.inv).symm.trans (congrArg Iso.inv h)

end CategoryTheory.Functor

end
