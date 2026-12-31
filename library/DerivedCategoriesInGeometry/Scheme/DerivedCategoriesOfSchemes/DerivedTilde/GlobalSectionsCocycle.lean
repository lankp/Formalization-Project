/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DegreeZeroCohomology

/-!
# Derived global sections on an affine scheme, on cocycles

On $\operatorname{Spec} R$ the isomorphism $H^n(R\Gamma(D)) \cong \Gamma(\mathcal{H}^n(D))$ for an
object $D$ with quasi-coherent cohomology sheaves sends the class of a cocycle of global sections
of a complex representing $D$ to the section of the cohomology sheaf which it defines.

## Main definitions

* `AlgebraicGeometry.homologyGlobalSectionsToDerived`: the class in $H^n(R\Gamma(M))$ of a cocycle
  of global sections of a complex $M$.

## Main results

* `AlgebraicGeometry.homologyGlobalSectionsToDerived_comp_edge`: the isomorphism on the class of a
  cocycle.
* `AlgebraicGeometry.homologyToMapHomology_comp_inv_comp_map`: the inverse of the isomorphism,
  followed by the map induced by a morphism of complexes.

## References

* [Stacks, Tags 01XB, 06Z0]
-/

@[expose] public section

open CategoryTheory Opposite
open DCAG.Cohomology.RightDerivedCoEdge (homologyToMapHomology)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry

/-- For a scheme $f \colon X \to \operatorname{Spec}(A)$, the comparison $\Gamma(X, K) \to
R\Gamma(X, K)$ is natural in the complex $K$. -/
theorem globalSectionsComplexComparison_naturality {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) {K L : CochainComplex X.Modules ℤ} (g : K ⟶ L) :
    DerivedCategory.Q.map
        (((globalSectionsOver f).mapHomologicalComplex (ComplexShape.up ℤ)).map g) ≫
      globalSectionsComplexComparison f L =
    globalSectionsComplexComparison f K ≫
      (derivedGlobalSectionsOver f).map (DerivedCategory.Q.map g) := by
  have h := (globalSectionsComplexComparisonNatTrans f).naturality g
  rwa [globalSectionsComplexComparisonNatTrans_app, globalSectionsComplexComparisonNatTrans_app]
    at h

variable (R : CommRingCat.{u})

/-- For a complex $M$ of modules on $\operatorname{Spec} R$, the comparison
$H^n(\Gamma(\operatorname{Spec} R, M)) \to H^n(R\Gamma(\operatorname{Spec} R, M))$, which sends a
cocycle of global sections to its class. -/
def homologyGlobalSectionsToDerived (M : CochainComplex (Spec R).Modules ℤ) (n : ℤ) :
    (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj M).homology
        n ⟶ (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
      ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj (DerivedCategory.Q.obj M)) :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).inv.app _ ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
      (globalSectionsComplexComparison (𝟙 (Spec R)) M)

/-- The comparison `homologyGlobalSectionsToDerived` is natural in the complex. -/
theorem homologyGlobalSectionsToDerived_naturality {M N : CochainComplex (Spec R).Modules ℤ}
    (c : M ⟶ N) (n : ℤ) :
    HomologicalComplex.homologyMap (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map c) n ≫ homologyGlobalSectionsToDerived R N n =
      homologyGlobalSectionsToDerived R M n ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
          ((derivedGlobalSectionsOver (𝟙 (Spec R))).map (DerivedCategory.Q.map c)) := by
  have h1 := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).inv.naturality
    (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).map c)
  have h2 := globalSectionsComplexComparison_naturality (𝟙 (Spec R)) c
  have h3 := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map h2
  rw [Functor.map_comp, Functor.map_comp] at h3
  exact ((Category.assoc _ _ _).symm.trans (eq_whisker h1 _)).trans ((Category.assoc _ _ _).trans
    ((whisker_eq _ h3).trans (Category.assoc _ _ _).symm))

/-- For a K-injective complex $M$ of modules on $\operatorname{Spec} R$, every class in
$H^n(R\Gamma(\operatorname{Spec} R, M))$ is that of a unique cohomology class of the complex of
global sections. -/
theorem isIso_homologyGlobalSectionsToDerived (M : CochainComplex (Spec R).Modules ℤ)
    [hM : M.IsKInjective] (n : ℤ) : IsIso (homologyGlobalSectionsToDerived R M n) :=
  have := isIso_globalSectionsComplexComparison_of_isKInjective (𝟙 (Spec R)) hM
  IsIso.comp_isIso' (inferInstanceAs (IsIso
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).inv.app _)))
    (Functor.map_isIso (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n)
      (globalSectionsComplexComparison (𝟙 (Spec R)) M))

/-- The insertion of an isomorphism and its inverse in a composite. -/
private lemma comp_eq_of_cancel {C : Type*} [Category C] {a b c d e : C} {x : a ⟶ b} {y : b ⟶ c}
    {z : c ⟶ d} {f : d ⟶ e} {g : e ⟶ d} (h : f ≫ g = 𝟙 d) :
    (x ≫ y) ≫ z = (x ≫ y ≫ z ≫ f) ≫ g := by
  simp [h]

/-- For a complex $M$ of modules on $\operatorname{Spec} R$ representing an object $D$ with
quasi-coherent cohomology sheaves, the isomorphism $H^n(R\Gamma(D)) \cong \Gamma(\mathcal{H}^n(D))$
sends the class of a cocycle of global sections of $M$ to the global section of the cohomology
sheaf which it defines (`AlgebraicGeometry.globalSectionsHomologyComparison_eq`, [Stacks, Tag
06Z0]). -/
theorem homologyGlobalSectionsToDerived_comp_edge (M : CochainComplex (Spec R).Modules ℤ) (n : ℤ)
    {D : DerivedCategory (Spec R).Modules} (v : DerivedCategory.Q.obj M ≅ D)
    (hD : ∀ n, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj D).IsQuasicoherent) :
    homologyGlobalSectionsToDerived R M n ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
          ((derivedGlobalSectionsOver (𝟙 (Spec R))).map v.hom) ≫
          (homologyDerivedGlobalSectionsQuasicoherentObjIso R n ⟨D, hD⟩).hom =
    homologyToMapHomology (globalSectionsOver (𝟙 (Spec R))) M n ≫
      (globalSectionsOver (𝟙 (Spec R))).map
        ((DerivedCategory.homologyFunctorFactors (Spec R).Modules n).inv.app M ≫
          (DerivedCategory.homologyFunctor (Spec R).Modules n).map v.hom) := by
  have hM : ∀ n, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
      (DerivedCategory.Q.obj M)).IsQuasicoherent := fun n ↦
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).mapIso v.symm) (hD n)
  have h := globalSectionsHomologyComparison_eq R n M hM
  have h1 : homologyGlobalSectionsToDerived R M n ≫
      (homologyDerivedGlobalSectionsQuasicoherentObjIso R n ⟨DerivedCategory.Q.obj M, hM⟩).hom =
    homologyToMapHomology (globalSectionsOver (𝟙 (Spec R))) M n ≫
      (globalSectionsOver (𝟙 (Spec R))).map
        ((DerivedCategory.homologyFunctorFactors (Spec R).Modules n).inv.app M) := by
    rw [← h]
    exact comp_eq_of_cancel (((globalSectionsOver (𝟙 (Spec R))).map_comp _ _).symm.trans
      ((congrArg _ (Iso.hom_inv_id_app _ _)).trans (CategoryTheory.Functor.map_id _ _)))
  have h2 := (derivedGlobalSectionsQuasicoherentCompHomologyIso R n).hom.naturality
    (X := ⟨DerivedCategory.Q.obj M, hM⟩) (Y := ⟨D, hD⟩) (ObjectProperty.homMk v.hom)
  exact (whisker_eq _ h2).trans ((Category.assoc _ _ _).symm.trans ((eq_whisker h1 _).trans
    ((Category.assoc _ _ _).trans (whisker_eq _
      ((globalSectionsOver (𝟙 (Spec R))).map_comp _ _).symm))))

/-- The image of a commutative square under a functor, precomposed with a natural map. -/
private lemma map_comp_eq_of_square {C D : Type*} [Category C] [Category D] (H : D ⥤ C)
    {a b : C} {p q r s : D} {v : p ⟶ q} {θ : q ⟶ r} {c : p ⟶ s} {m : s ⟶ r}
    {x : a ⟶ H.obj p} {k : a ⟶ b} {y : b ⟶ H.obj s} (h : v ≫ θ = c ≫ m)
    (hn : k ≫ y = x ≫ H.map c) : x ≫ H.map v ≫ H.map θ = k ≫ y ≫ H.map m := by
  rw [← H.map_comp, h, H.map_comp, reassoc_of% hn]

/-- Let $M$ represent an object $D$ with quasi-coherent cohomology sheaves, let $N$ represent $D'$,
and let $\theta : D \to D'$ be the class of a morphism of complexes $c : M \to N$.  The composite
$\Gamma(\mathcal{H}^n(D)) \cong H^n(R\Gamma(D)) \to H^n(R\Gamma(D'))$ sends the section defined by a
cocycle $w$ of $\Gamma(M)$ to the class of the cocycle $c(w)$. -/
theorem homologyToMapHomology_comp_inv_comp_map {M N : CochainComplex (Spec R).Modules ℤ} (n : ℤ)
    {D D' : DerivedCategory (Spec R).Modules} (v : DerivedCategory.Q.obj M ≅ D)
    (hD : ∀ n, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj D).IsQuasicoherent)
    (θ : D ⟶ D') (c : M ⟶ N) (m : D' ≅ DerivedCategory.Q.obj N)
    (h : v.hom ≫ θ = DerivedCategory.Q.map c ≫ m.inv) :
    (homologyToMapHomology (globalSectionsOver (𝟙 (Spec R))) M n ≫
      (globalSectionsOver (𝟙 (Spec R))).map
        ((DerivedCategory.homologyFunctorFactors (Spec R).Modules n).inv.app M ≫
          (DerivedCategory.homologyFunctor (Spec R).Modules n).map v.hom)) ≫
      (homologyDerivedGlobalSectionsQuasicoherentObjIso R n ⟨D, hD⟩).inv ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
          ((derivedGlobalSectionsOver (𝟙 (Spec R))).map θ) =
    HomologicalComplex.homologyMap (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map c) n ≫ homologyGlobalSectionsToDerived R N n ≫
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
          ((derivedGlobalSectionsOver (𝟙 (Spec R))).map m.inv) := by
  rw [← homologyGlobalSectionsToDerived_comp_edge R M n v hD]
  simp only [Category.assoc]
  refine (whisker_eq _ (whisker_eq _ (Iso.hom_inv_id_assoc _ _))).trans ?_
  exact map_comp_eq_of_square (derivedGlobalSectionsOver (𝟙 (Spec R)) ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{u} R) n) h
    (homologyGlobalSectionsToDerived_naturality R c n)

end AlgebraicGeometry
