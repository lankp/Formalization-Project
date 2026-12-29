/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/CrossProduct/DerivedProductAgreement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.CrossProduct.System

/-!
# Tor cross products: agreement with the derived product

The cocycle product on two complexes of projective modules agrees with the canonical product
on the cohomology of a derived tensor product (Tag 068H). The comparison goes through
K-projective models, the normalized comparison of lifted tensor complexes, and the
identification of the cycles of the lifted cochain complexes.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CochainComplex.DerivedTensor
open scoped TensorProduct

universe uR uA v w x

noncomputable section

open HomologicalComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace TorCrossProduct

section KProjectiveModel

attribute [local instance] HasDerivedCategory.standard

variable {B : Type w} [CommRing B]

/-- **A morphism out of a K-projective complex is a chain map.**  For `P₀` K-projective, every
morphism `Q(P₀) ⟶ Q(P)` of the derived category is `Q` of a morphism of complexes. -/
public lemma exists_lift_of_isKProjective (P₀ P : CochainComplex (ModuleCat.{w} B) ℤ)
    [P₀.IsKProjective] (e : DerivedCategory.Q.obj P₀ ⟶ DerivedCategory.Q.obj P) :
    ∃ a : P₀ ⟶ P, DerivedCategory.Q.map a = e := by
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P₀
    ((HomotopyCategory.quotient _ _).obj P)).2
    ((DerivedCategory.quotientCompQhIso _).hom.app P₀ ≫ e ≫
      (DerivedCategory.quotientCompQhIso _).inv.app P)
  obtain ⟨a, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  refine ⟨a, ?_⟩
  rw [← cancel_epi ((DerivedCategory.quotientCompQhIso _).hom.app P₀),
    ← DerivedCategory.quotientCompQhIso_hom_naturality, hg]
  simp

/-- **Equation 15.64.0.1 of Tag 068H holds at a K-projective K-flat pair of complexes**, and not
only at the pair of representatives the construction of
`RingTheory.TorProducts.cohomologyTensorProduct` chose: a morphism out of a K-projective complex
lifts to a chain map, so the chosen representatives can be compared with the given ones. -/
public lemma cohomologyTensorProduct_map_eq_of_isKProjective
    (P₀ Q₀ : CochainComplex (ModuleCat.{w} B) ℤ) [P₀.IsKProjective]
    [Q₀.IsKProjective] (hP₀ : P₀.KFlat) (hQ₀ : Q₀.KFlat) (i j : ℤ)
    (z₀ : P₀.cycles i ⊗ Q₀.cycles j ⟶ (P₀ ⊗ Q₀).cycles (i + j))
    (hz₀ : z₀ ≫ (P₀ ⊗ Q₀).iCycles (i + j) =
      (P₀.iCycles i ⊗ₘ Q₀.iCycles j) ≫ HomologicalComplex.ιTensorObj P₀ Q₀ i j (i + j) rfl) :
    (P₀.homologyπ i ⊗ₘ Q₀.homologyπ j) ≫
      ((DerivedCategory.homologyFunctorFactors (ModuleCat B) i).inv.app P₀ ⊗ₘ
        (DerivedCategory.homologyFunctorFactors (ModuleCat B) j).inv.app Q₀) ≫
      (RingTheory.TorProducts.cohomologyTensorProduct (DerivedCategory.Q.obj P₀)
        (DerivedCategory.Q.obj Q₀) i j).map ≫
      (DerivedCategory.homologyFunctor (ModuleCat B) (i + j)).map
        ((canonicalDerivedTensorProduct B).comparison P₀ Q₀ hP₀ hQ₀).hom ≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat B) (i + j)).hom.app (P₀ ⊗ Q₀) =
    z₀ ≫ (P₀ ⊗ Q₀).homologyπ (i + j) := by
  obtain ⟨P, Q, hP, hQ, eP, eQ, z, hz, hE⟩ :=
    RingTheory.TorProducts.cohomologyTensorProduct_map_cocycles
      (DerivedCategory.Q.obj P₀) (DerivedCategory.Q.obj Q₀) i j
  obtain ⟨a, ha⟩ := exists_lift_of_isKProjective P₀ P eP.inv
  obtain ⟨b, hb⟩ := exists_lift_of_isKProjective Q₀ Q eQ.inv
  have hnat := (canonicalDerivedTensorProduct B).comparison_naturality a b hP₀ hP hQ₀ hQ
  rw [ha, hb] at hnat
  set T := canonicalDerivedTensorProduct B
  have hT : canonicalDerivedTensorProductFunctor B = T.tensor := rfl
  have hiso : IsIso (DerivedCategory.Q.map (HomologicalComplex.tensorHom a b)) := by
    have : IsIso ((T.comparison P₀ Q₀ hP₀ hQ₀).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom a b)) := by
      rw [← hnat]; infer_instance
    exact IsIso.of_isIso_comp_left (T.comparison P₀ Q₀ hP₀ hQ₀).hom _
  have : QuasiIso (HomologicalComplex.tensorHom a b) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 hiso
  have hcyc : (HomologicalComplex.cyclesMap a i ⊗ₘ HomologicalComplex.cyclesMap b j) ≫ z =
      z₀ ≫ HomologicalComplex.cyclesMap (HomologicalComplex.tensorHom a b) (i + j) := by
    rw [← cancel_mono ((P ⊗ Q).iCycles (i + j))]
    simp only [Category.assoc, hz]
    rw [tensorHom_comp_tensorHom_assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.cyclesMap_i, ← tensorHom_comp_tensorHom_assoc]
    erw [HomologicalComplex.cyclesMap_i]
    erw [reassoc_of% hz₀]
    rw [HomologicalComplex.ι_mapBifunctorMap]
    simp only [curriedTensor_map_app, curriedTensor_obj_map, MonoidalCategory.tensorHom_def,
      Category.assoc]
  have hleft (X Y : CochainComplex (ModuleCat.{w} B) ℤ) (c : X ⟶ Y)
      (e : DerivedCategory.Q.obj Y ≅ DerivedCategory.Q.obj X)
      (hc : DerivedCategory.Q.map c = e.inv) (k : ℤ) :
      HomologicalComplex.cyclesMap c k ≫ Y.homologyπ k ≫
        (DerivedCategory.homologyFunctorFactors (ModuleCat B) k).inv.app Y ≫
        (DerivedCategory.homologyFunctor (ModuleCat B) k).map e.hom =
      X.homologyπ k ≫ (DerivedCategory.homologyFunctorFactors (ModuleCat B) k).inv.app X := by
    rw [← HomologicalComplex.homologyπ_naturality_assoc]
    congr 1
    have := (DerivedCategory.homologyFunctorFactors (ModuleCat B) k).inv.naturality c
    dsimp only [Functor.comp_map] at this
    erw [reassoc_of% this]
    rw [← Functor.map_comp, hc]
    simp
  have hL : (HomologicalComplex.cyclesMap a i ⊗ₘ HomologicalComplex.cyclesMap b j) ≫
      (P.homologyπ i ⊗ₘ Q.homologyπ j) ≫
      ((DerivedCategory.homologyFunctorFactors (ModuleCat B) i).inv.app P ⊗ₘ
        (DerivedCategory.homologyFunctorFactors (ModuleCat B) j).inv.app Q) ≫
      ((DerivedCategory.homologyFunctor (ModuleCat B) i).map eP.hom ⊗ₘ
        (DerivedCategory.homologyFunctor (ModuleCat B) j).map eQ.hom) =
      (P₀.homologyπ i ⊗ₘ Q₀.homologyπ j) ≫
      ((DerivedCategory.homologyFunctorFactors (ModuleCat B) i).inv.app P₀ ⊗ₘ
        (DerivedCategory.homologyFunctorFactors (ModuleCat B) j).inv.app Q₀) := by
    simp only [tensorHom_comp_tensorHom]
    rw [hleft P₀ P a eP ha, hleft Q₀ Q b eQ hb]
  have hR : (DerivedCategory.homologyFunctor (ModuleCat B) (i + j)).map
        (((canonicalDerivedTensorProductFunctor B).map eP.inv).app (DerivedCategory.Q.obj Q₀) ≫
          ((canonicalDerivedTensorProductFunctor B).obj (DerivedCategory.Q.obj P)).map eQ.inv ≫
          ((canonicalDerivedTensorProduct B).comparison P Q hP hQ).hom) ≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat B) (i + j)).hom.app (P ⊗ Q) =
      (DerivedCategory.homologyFunctor (ModuleCat B) (i + j)).map
        ((canonicalDerivedTensorProduct B).comparison P₀ Q₀ hP₀ hQ₀).hom ≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat B) (i + j)).hom.app (P₀ ⊗ Q₀) ≫
      HomologicalComplex.homologyMap (HomologicalComplex.tensorHom a b) (i + j) := by
    rw [hnat]
    rw [Functor.map_comp, Category.assoc]
    erw [DerivedCategory.homologyFunctorFactors_hom_naturality]
  have h1 := (HomologicalComplex.cyclesMap a i ⊗ₘ HomologicalComplex.cyclesMap b j) ≫= hE
  rw [reassoc_of% hcyc, reassoc_of% hL, hR] at h1
  rw [← cancel_mono (HomologicalComplex.homologyMap (HomologicalComplex.tensorHom a b) (i + j))]
  simp only [Category.assoc] at h1 ⊢
  rw [h1, HomologicalComplex.homologyπ_naturality]
  rfl

end KProjectiveModel

section Agreement
attribute [local instance] HasDerivedCategory.standard
variable {A : Type uA} [CommRing A]

public section

end

end Agreement

end TorCrossProduct

end
