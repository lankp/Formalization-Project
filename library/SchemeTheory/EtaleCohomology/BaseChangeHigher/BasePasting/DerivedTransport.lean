/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/BaseChangeHigher/BasePasting/DerivedTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.BaseChangeMatePasting
public import Preliminaries.ModulesOnSites.Sites.Cocontinuous.LowerShriekExactness
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BasePasting.AbstractPasting
public import SchemeTheory.EtaleCohomology.Descent.LimitPresentation
public import SchemeTheory.EtaleCohomology.Descent.PropertyB
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.PurelyInseparableDecomposition
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import SchemeTheory.TopologiesOnSchemes.Vtopology.CoveringExistence

/-!
# The base change map and isomorphisms of functors

## Main results

* `DCAG.Cohomology.BaseChange.derived_transport`: the base change map of a square of functors on
  derived categories respects isomorphisms of its exact horizontal functors.
* `DCAG.Cohomology.BaseChange.mateEquiv_whisker`: mates commute with natural transformations of the
  vertical functors. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.BaseChange

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

section Diagram

variable {𝒞 : Type*} [Category* 𝒞]

/-- In a commutative square with two parallel isomorphisms, the inverses form a commutative square.
-/
private theorem comp_inv_eq_inv_comp_of_comm {X₀ X₁ Y₀ Y₁ : 𝒞} (i : X₀ ≅ X₁)
    (j : Y₀ ≅ Y₁) (x : X₁ ⟶ Y₁) (m : X₀ ⟶ Y₀) (h : i.hom ≫ x = m ≫ j.hom) :
    x ≫ j.inv = i.inv ≫ m := by
  rwa [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]

/-- A composition of morphisms that six commutative diagrams rewrite. -/
private theorem comp_eq_comp_of_six_squares {X₀ X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ Z₁ Z₂ Z₃ : 𝒞}
    {u : X₀ ⟶ X₁} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃} {c : X₃ ⟶ X₄}
    {a' : X₀ ⟶ Y₁} {u₁ : Y₁ ⟶ X₂}
    {i₁ : Y₁ ⟶ Y₂} {p₁ : Y₂ ⟶ Y₃} {q₁ : Y₃ ⟶ Y₄} {r₁ : Y₄ ⟶ X₃}
    {i : X₀ ⟶ Z₁} {m : Z₁ ⟶ Y₂} {p : Z₁ ⟶ Z₂} {n : Y₃ ⟶ Z₂} {s : Y₄ ⟶ Z₃}
    {q : Z₂ ⟶ Z₃} {r : Z₃ ⟶ X₄}
    (h₁ : u ≫ a = a' ≫ u₁)
    (h₂ : u₁ ≫ b = i₁ ≫ p₁ ≫ q₁ ≫ r₁)
    (h₃ : a' ≫ i₁ = i ≫ m)
    (h₄ : r₁ ≫ c = s ≫ r)
    (h₅ : q₁ ≫ s = n ≫ q)
    (h₆ : m ≫ p₁ ≫ n = p) :
    u ≫ a ≫ b ≫ c = i ≫ p ≫ q ≫ r := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₄, reassoc_of% h₃, reassoc_of% h₅, reassoc_of% h₆]

end Diagram

section TransportUnits

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [EnoughInjectives A] {G G₁ : A ⥤ B} [G.Additive] [G₁.Additive]

/-- The isomorphism `RG ≅ RG₁` of an isomorphism `G ≅ G₁`, after the unit `G(K) ⟶ RG(K)`. -/
theorem unit_comp_rightDerivedFunctorPlusNatIso_hom (α : G ≅ G₁)
    (M : HomotopyCategory.Plus A) :
    G.rightDerivedFunctorPlusUnith.app M ≫
        (Functor.rightDerivedFunctorPlusNatIso α).hom.app
          (DerivedCategory.Plus.Qh.obj M) =
      DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusNatIso α).hom.app M) ≫
        G₁.rightDerivedFunctorPlusUnith.app M :=
  Functor.rightDerivedNatTrans_app G.rightDerivedFunctorPlus G₁.rightDerivedFunctorPlus
    G.rightDerivedFunctorPlusUnith G₁.rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso A)
    (Functor.isoWhiskerRight (Functor.mapHomotopyCategoryPlusNatIso α)
      DerivedCategory.Plus.Qh).hom M

/-- The inverse of the isomorphism `RG ≅ RG₁`, after the unit `G₁(K) ⟶ RG₁(K)`. -/
theorem unit_comp_rightDerivedFunctorPlusNatIso_inv (α : G ≅ G₁)
    (M : HomotopyCategory.Plus A) :
    G₁.rightDerivedFunctorPlusUnith.app M ≫
        (Functor.rightDerivedFunctorPlusNatIso α).inv.app
          (DerivedCategory.Plus.Qh.obj M) =
      DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusNatIso α).inv.app M) ≫
        G.rightDerivedFunctorPlusUnith.app M :=
  Functor.rightDerivedNatTrans_app G₁.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
    G₁.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso A)
    (Functor.isoWhiskerRight (Functor.mapHomotopyCategoryPlusNatIso α)
      DerivedCategory.Plus.Qh).inv M

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]

/-- For exact functors, the isomorphism `RG ≅ RG₁` is `G ≅ G₁` in each degree. -/
theorem rightDerivedFunctorPlusNatIso_hom_app_exactUnitIso_inv (α : G ≅ G₁)
    (M : HomotopyCategory.Plus A) :
    (Functor.rightDerivedFunctorPlusNatIso α).hom.app
          (DerivedCategory.Plus.Qh.obj M) ≫ (exactUnitIso G₁).inv.app M =
      (exactUnitIso G).inv.app M ≫
        DerivedCategory.Plus.Qh.map
          ((Functor.mapHomotopyCategoryPlusNatIso α).hom.app M) :=
  comp_inv_eq_inv_comp_of_comm ((exactUnitIso G).app M) ((exactUnitIso G₁).app M) _ _
    (unit_comp_rightDerivedFunctorPlusNatIso_hom α M)

end TransportUnits

section Transport

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (F : A ⥤ B) (F' : C ⥤ D) {G G₁ : B ⥤ D} {G' G₁' : A ⥤ C}
  [F.Additive] [F'.Additive] [G.Additive] [G₁.Additive] [G'.Additive] [G₁'.Additive]

omit [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C] in
/-- The transformation of a square on homotopy categories and isomorphisms of its horizontal
functors. -/
theorem mapPlus_transport (α : G ≅ G₁) (β : G' ≅ G₁') (τ₁ : F ⋙ G₁ ⟶ G₁' ⋙ F')
    (K : HomotopyCategory.Plus A) :
    (Functor.mapHomotopyCategoryPlusNatIso α).hom.app
          (F.mapHomotopyCategoryPlus.obj K) ≫
        (mapPlus τ₁).app K ≫
        F'.mapHomotopyCategoryPlus.map
          ((Functor.mapHomotopyCategoryPlusNatIso β).inv.app K) =
      (mapPlus (Functor.whiskerLeft F α.hom ≫ τ₁ ≫
        Functor.whiskerRight β.inv F')).app K := by
  ext
  rfl

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]

omit [PreservesFiniteLimits G] [PreservesFiniteColimits G] [PreservesFiniteLimits G₁]
  [PreservesFiniteColimits G₁] [EnoughInjectives B] in
/-- The image under `RF'` of the compatibility of units with an isomorphism of functors. -/
theorem map_unit_comp_rightDerivedFunctorPlusNatIso_inv (β : G' ≅ G₁')
    (K : HomotopyCategory.Plus A) :
    F'.rightDerivedFunctorPlus.map (G₁'.rightDerivedFunctorPlusUnith.app K) ≫
      F'.rightDerivedFunctorPlus.map
        ((Functor.rightDerivedFunctorPlusNatIso β).inv.app
          (DerivedCategory.Plus.Qh.obj K)) =
      F'.rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Qh.map
            ((Functor.mapHomotopyCategoryPlusNatIso β).inv.app K)) ≫
        F'.rightDerivedFunctorPlus.map (G'.rightDerivedFunctorPlusUnith.app K) := by
  rw [← Functor.map_comp, ← Functor.map_comp,
    unit_comp_rightDerivedFunctorPlusNatIso_inv]

/-- The base change map of a square and isomorphisms of its horizontal functors, at a complex. -/
theorem derived_transport_app (α : G ≅ G₁) (β : G' ≅ G₁')
    (τ₁ : F ⋙ G₁ ⟶ G₁' ⋙ F') (K : HomotopyCategory.Plus A) :
    (compUnit F G).app K ≫
        (derived F F' G G'
            (Functor.whiskerLeft F α.hom ≫ τ₁ ≫ Functor.whiskerRight β.inv F')
            (exactUnitIso G)).app (DerivedCategory.Plus.Qh.obj K) =
      (compUnit F G).app K ≫
        (Functor.rightDerivedFunctorPlusNatIso α).hom.app
            (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj K)) ≫
          (derived F F' G₁ G₁' τ₁ (exactUnitIso G₁)).app
              (DerivedCategory.Plus.Qh.obj K) ≫
            F'.rightDerivedFunctorPlus.map
              ((Functor.rightDerivedFunctorPlusNatIso β).inv.app
                (DerivedCategory.Plus.Qh.obj K)) := by
  have h₆ : DerivedCategory.Plus.Qh.map
        ((Functor.mapHomotopyCategoryPlusNatIso α).hom.app
          (F.mapHomotopyCategoryPlus.obj K)) ≫
      DerivedCategory.Plus.Qh.map ((mapPlus τ₁).app K) ≫
        DerivedCategory.Plus.Qh.map
          (F'.mapHomotopyCategoryPlus.map
            ((Functor.mapHomotopyCategoryPlusNatIso β).inv.app K)) =
      DerivedCategory.Plus.Qh.map
        ((mapPlus (Functor.whiskerLeft F α.hom ≫ τ₁ ≫
          Functor.whiskerRight β.inv F')).app K) :=
    (by simp only [Functor.map_comp] : _ = DerivedCategory.Plus.Qh.map (_ ≫ _ ≫ _)).trans
      (congrArg (fun t ↦ DerivedCategory.Plus.Qh.map t)
        (mapPlus_transport F F' α β τ₁ K))
  rw [compUnit_app, derived_fac_app, onHomotopy_app]
  refine Eq.symm (comp_eq_comp_of_six_squares
      ((Functor.rightDerivedFunctorPlusNatIso α).hom.naturality
        (F.rightDerivedFunctorPlusUnith.app K))
      ((derived_fac_app F F' G₁ G₁' τ₁ (exactUnitIso G₁) K).trans
        (onHomotopy_app F F' G₁ G₁' τ₁ (exactUnitIso G₁) K))
      (rightDerivedFunctorPlusNatIso_hom_app_exactUnitIso_inv α
        (F.mapHomotopyCategoryPlus.obj K))
      (map_unit_comp_rightDerivedFunctorPlusNatIso_inv F' β K)
      (F'.rightDerivedFunctorPlusUnith.naturality
        ((Functor.mapHomotopyCategoryPlusNatIso β).inv.app K)).symm
      h₆)

/-- The base change map of a square on derived categories respects isomorphisms of the horizontal
functors. -/
theorem derived_transport (α : G ≅ G₁) (β : G' ≅ G₁')
    (τ₁ : F ⋙ G₁ ⟶ G₁' ⋙ F') :
    derived F F' G G'
        (Functor.whiskerLeft F α.hom ≫ τ₁ ≫ Functor.whiskerRight β.inv F')
        (exactUnitIso G) =
      Functor.whiskerLeft F.rightDerivedFunctorPlus
          (Functor.rightDerivedFunctorPlusNatIso α).hom ≫
        derived F F' G₁ G₁' τ₁ (exactUnitIso G₁) ≫
          Functor.whiskerRight (Functor.rightDerivedFunctorPlusNatIso β).inv
            F'.rightDerivedFunctorPlus :=
  Functor.rightDerived_ext (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus)
    (compUnit F G) (HomotopyCategory.Plus.quasiIso A) _ _ _
    (NatTrans.ext (funext fun K ↦ derived_transport_app F F' α β τ₁ K))

end Transport

section MateForm

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- Mates commute with natural transformations of the vertical functors. -/
lemma mateEquiv_whisker {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) {G G' : A ⥤ C} {H H' : B ⥤ D}
    (α : TwoSquare G L₁ L₂ H) (φ : G' ⟶ G) (ψ : H ⟶ H') :
    mateEquiv adj₁ adj₂ ((α.whiskerTop φ).whiskerBottom ψ) =
      ((mateEquiv adj₁ adj₂ α).whiskerRight φ).whiskerLeft ψ := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  simp [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.whiskerLeft,
    TwoSquare.whiskerRight, mateEquiv]

end MateForm

end DCAG.Cohomology.BaseChange
