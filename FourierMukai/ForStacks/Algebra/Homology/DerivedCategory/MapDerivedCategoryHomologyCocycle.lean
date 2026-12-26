/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.MapDerivedCategoryModel
public import StacksFrontier.Algebra.Homology.HomotopyCategory.ExactFunctorHomology
public import StacksFrontier.Algebra.Homology.RightDerivedCoEdge
public import StacksFrontier.AlgebraicGeometry.Adequate.AdequateModules.DerivedRestriction

/-!
# Exact functors and cohomology in the derived category, on cocycles

For an exact functor $F$ between abelian categories, the isomorphism $H^n(F(K)) \cong F(H^n(K))$ in
the derived category (`DerivedCategoryB.mapDerivedCategoryHomologyIso`) is described on a complex
representing $K$.

## Main definitions

* `Stacks.Homology.cyclesCompIso`: the cocycles of $G(F(M))$ for $F$ exact and $G$ left exact.

## Main results

* `DerivedCategoryB.mapDerivedCategoryHomologyIso_hom_app_Q`: the isomorphism at the class of a
  complex.
* `DerivedCategoryB.homologyπ_comp_mapDerivedCategoryHomologyIso`: the isomorphism on the classes
  of cocycles.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace DerivedCategoryB

open Stacks.Homology

/-- The pasting of the squares used for the comparison on cocycles. -/
private lemma comp_eq_of_squares {D₁ D₂ : Type*} [Category D₁] [Category D₂] (H : D₁ ⥤ D₂)
    {a b c d e k : D₂} {p q r : D₁} {x : a ⟶ b}
    {y : b ⟶ H.obj p} {f : p ⟶ q} {f' : q ⟶ p} {g : q ⟶ r} {h : H.obj r ⟶ c}
    {y' : H.obj p ⟶ b} {i : b ⟶ d} {z : d ⟶ e} {w : e ⟶ c} {m₁ : a ⟶ k} {m₂ : k ⟶ d}
    {t : H.obj q ⟶ e} {R : k ⟶ c}
    (h₁ : H.map g ≫ h = t ≫ w) (h₂ : t = H.map f' ≫ y' ≫ i ≫ z) (hf : f ≫ f' = 𝟙 p)
    (hy : y ≫ y' = 𝟙 b) (h₃ : x ≫ i = m₁ ≫ m₂) (hR : R = m₂ ≫ z ≫ w) :
    x ≫ (y ≫ H.map (f ≫ g)) ≫ h = m₁ ≫ R := by
  simp only [H.map_comp, Category.assoc, h₁, h₂, hR]
  rw [← H.map_comp_assoc, hf, H.map_id, Category.id_comp, reassoc_of% hy, reassoc_of% h₃]

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- For an exact functor $F$, the isomorphism $H^n(F(K)) \cong F(H^n(K))$ at the class of a complex
$M$ is the isomorphism $H^n(F(M)) \cong F(H^n(M))$ on complexes. -/
theorem mapDerivedCategoryHomologyIso_hom_app_Q (n : ℤ) (M : CochainComplex C ℤ) :
    (mapDerivedCategoryHomologyIso F n).hom.app (DerivedCategory.Q.obj M) =
      (DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategoryFactors.hom.app M) ≫
        (DerivedCategory.homologyFunctorFactors D n).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
          (exactHomologyIso F n).hom.app M ≫
            F.map ((DerivedCategory.homologyFunctorFactors C n).inv.app M) := by
  simp only [mapDerivedCategoryHomologyIso, Functor.comp_obj, Localization.liftNatIso_hom,
    Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom,
    Localization.liftNatTrans_app, Localization.Lifting.compLeft_iso, Iso.refl_hom, NatTrans.id_app,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, Iso.refl_inv, Category.comp_id]
  rfl

/-- Let $F$ be an exact functor and $M$ a complex representing an object $K$ of the derived
category.  The composite $Z^n(F(M)) \to H^n(F(K)) \cong F(H^n(K))$ is the image under $F$ of
$Z^n(M) \to H^n(K)$. -/
theorem homologyπ_comp_mapDerivedCategoryHomologyIso (n : ℤ) {M : CochainComplex C ℤ}
    {K : DerivedCategory C} (e : DerivedCategory.Q.obj M ≅ K) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M).homologyπ n ≫
      ((DerivedCategory.homologyFunctorFactors D n).inv.app _ ≫
        (DerivedCategory.homologyFunctor D n).map (F.mapDerivedCategoryModelIso e).hom) ≫
          (mapDerivedCategoryHomologyIso F n).hom.app K =
      ((M.sc n).mapCyclesIso F).hom ≫ F.map (M.homologyπ n ≫
        (DerivedCategory.homologyFunctorFactors C n).inv.app M ≫
          (DerivedCategory.homologyFunctor C n).map e.hom) := by
  refine comp_eq_of_squares (DerivedCategory.homologyFunctor D n)
    ((mapDerivedCategoryHomologyIso F n).hom.naturality e.hom)
    (mapDerivedCategoryHomologyIso_hom_app_Q F n M) (Iso.inv_hom_id_app _ _)
    (Iso.inv_hom_id_app _ _) (exactHomologyIso_hom_app_homologyπ F n M)
    ((F.map_comp _ _).trans (whisker_eq _ (F.map_comp _ _)))

end DerivedCategoryB

namespace Stacks.Homology

section Comparison

variable {B C : Type*} [Category B] [Abelian B] [Category C] [Abelian C] (E : B ⥤ C) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E]

/-- The comparison of an exact functor $E$ with cohomology on the derived category, at the class of
a complex $N$, is the comparison on complexes. -/
theorem map_homologyFunctorFactors_inv_comp_derivedHomologyIso_inv [HasDerivedCategory B]
    [HasDerivedCategory C] (n : ℤ) (N : CochainComplex B ℤ) :
    E.map ((DerivedCategory.homologyFunctorFactors B n).inv.app N) ≫
        (derivedHomologyIso E n).inv.app (DerivedCategory.Q.obj N) =
      (exactHomologyIso E n).inv.app N ≫
        (DerivedCategory.homologyFunctorFactors C n).inv.app
          ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj N) ≫
        (DerivedCategory.homologyFunctor C n).map (E.mapDerivedCategoryFactors.inv.app N) := by
  simp [derivedHomologyIso]

/-- For an exact functor $E$ and a morphism of complexes $\theta : E(K) \to L$, the map
$E(H^n(K)) \cong H^n(E(K)) \to H^n(L)$ on the classes of cocycles of $K$. -/
theorem map_homologyπ_comp_exactHomologyIso_inv {K : CochainComplex B ℤ} {L : CochainComplex C ℤ}
    (θ : (E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ L) (n : ℤ) :
    E.map (K.homologyπ n) ≫ (exactHomologyIso E n).inv.app K ≫
        HomologicalComplex.homologyMap θ n =
      ((K.sc n).mapCyclesIso E).inv ≫ HomologicalComplex.cyclesMap θ n ≫ L.homologyπ n :=
  (Category.assoc _ _ _).symm.trans
    ((eq_whisker (map_homologyπ_exactHomologyIso_inv_app E n K) _).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ (HomologicalComplex.homologyπ_naturality θ n))))

end Comparison

open Stacks.Cohomology.RightDerivedCoEdge

variable {B C D : Type*} [Category B] [Abelian B] [Category C] [Abelian C] [Category D] [Abelian D]
  (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]

/-- For an exact functor $F$, a left exact functor $G$ and a complex $M$, the isomorphism
$Z^q(G(F(M))) \cong G(F(Z^q(M)))$. -/
def cyclesCompIso (M : CochainComplex B ℤ) (q : ℤ) :
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).cycles q ≅ (F ⋙ G).obj (M.cycles q) :=
  (mapCyclesIso G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) q).symm ≪≫
    G.mapIso ((M.sc q).mapCyclesIso F)

/-- The isomorphism `cyclesCompIso` is compatible with the inclusion of cocycles. -/
theorem cyclesCompIso_hom_comp_map_iCycles (M : CochainComplex B ℤ) (q : ℤ) :
    (cyclesCompIso F G M q).hom ≫ (F ⋙ G).map (M.iCycles q) =
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)).iCycles q := by
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_)
  refine (G.map_comp _ _).symm.trans ?_
  refine (congrArg G.map ((M.sc q).mapCyclesIso_hom_iCycles F)).trans ?_
  exact ((eq_whisker
    (mapCyclesIso_hom G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) q) _).trans
    (mapCycles_i G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) q)).symm

end Stacks.Homology
