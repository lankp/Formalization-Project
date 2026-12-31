/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePseudoCoherentDerivedHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSheafHomOverRing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde.GlobalSections

/-!
# Derived Hom over an affine scheme

Let $R$ be a commutative ring, $K$ a pseudo-coherent object of $D(R)$ and $L$ a bounded below one.
The derived global sections on $\operatorname{Spec} R$ of $R\mathcal{H}om(\widetilde K, \widetilde
L) \cong \widetilde{R\operatorname{Hom}_R(K, L)}$ ([Stacks, Tag 0A6H]) are $R\operatorname{Hom}_R(K,
L)$, and the identification of their cohomology with the morphisms $\widetilde K \to \widetilde
L[n]$ ([Stacks, Tag 0B6A]) becomes $H^n(R\operatorname{Hom}_R(K, L)) \cong
\operatorname{Hom}_{D(R)}(K, L[n])$.

## Main definitions

* `AlgebraicGeometry.derivedGlobalSectionsDerivedSheafHomTildeIso`: the isomorphism
  $R\Gamma(\operatorname{Spec} R, R\mathcal{H}om(\widetilde K, \widetilde L)) \cong
  R\operatorname{Hom}_R(K, L)$.
* `AlgebraicGeometry.homologyDerivedHomLinearEquiv`: the isomorphism
  $H^n(R\operatorname{Hom}_R(K, L)) \cong \operatorname{Hom}_{D(R)}(K, L[n])$.

## Main results

* `AlgebraicGeometry.homologyDerivedHomLinearEquiv_map_hom`: the second isomorphism on the image of
  a class of the first.
* `AlgebraicGeometry.homologyDerivedHomLinearEquiv_map_derivedSheafHom`: the same for objects
  $\widetilde{R\Gamma(A)} \cong A$ and $\widetilde{R\Gamma(B)} \cong B$.

## Implementation notes

The derived categories are the standard model, at which the results of AxiomMath used here are
stated.

## References

* [Stacks, Tags 0A6H, 0B6A, 06Z0]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry

private lemma inv_comp_map_comp_commShiftIso_hom {C D : Type*} [Category C] [Category D]
    [HasShift C ℤ] [HasShift D ℤ] (G : C ⥤ D) [G.CommShift ℤ] (q : ℤ) {A A' B B' : C} (a : A' ⟶ A)
    (φ : A ⟶ B⟦q⟧) (b : B ⟶ B') (cA : G.obj A' ≅ G.obj A) (cB : G.obj B' ≅ G.obj B)
    (hA : G.map a = cA.hom) (hB : G.map b ≫ cB.hom = 𝟙 _) :
    cA.inv ≫ (G.map (a ≫ φ ≫ b⟦q⟧') ≫ (G.commShiftIso q).hom.app B') ≫ cB.hom⟦q⟧' =
      G.map φ ≫ (G.commShiftIso q).hom.app B := by
  have h := (G.commShiftIso q).hom.naturality b
  dsimp at h
  rw [Functor.map_comp, Functor.map_comp, hA]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h, ← Functor.map_comp, hB]
  simp

variable (R : CommRingCat.{u})

/-- Let $R$ be a commutative ring, $K$ a pseudo-coherent object of $D(R)$ and $L$ a bounded below
object of $D(R)$.  This is the isomorphism $R\Gamma(\operatorname{Spec} R,
R\mathcal{H}om(\widetilde K, \widetilde L)) \cong R\operatorname{Hom}_R(K, L)$: derived global
sections of $R\mathcal{H}om(\widetilde K, \widetilde L) \cong \widetilde{R\operatorname{Hom}_R(K,
L)}$, namely `AlgebraicGeometry.affinePseudoCoherentDerivedSheafHomIso` ([Stacks, Tag 0A6H]
(3)(a)), followed by $R\Gamma(\operatorname{Spec} R, \widetilde M) \cong M$. -/
def derivedGlobalSectionsDerivedSheafHomTildeIso (K L : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hL : (DerivedCategory.TStructure.t).plus L) :
    (derivedGlobalSectionsOver (𝟙 (Spec R))).obj
        (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
          (op ((tilde.functor R).mapDerivedCategory.obj K))).obj
            ((tilde.functor R).mapDerivedCategory.obj L)) ≅
      (DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj (op K, L) :=
  (derivedGlobalSectionsOver (𝟙 (Spec R))).mapIso
      (affinePseudoCoherentDerivedSheafHomIso R K L hK hL) ≪≫
    derivedGlobalSectionsTildeIso R _

/-- The isomorphism `derivedGlobalSectionsDerivedSheafHomTildeIso` is the composite of its two
steps. -/
theorem derivedGlobalSectionsDerivedSheafHomTildeIso_hom (K L : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hL : (DerivedCategory.TStructure.t).plus L) :
    (derivedGlobalSectionsDerivedSheafHomTildeIso R K L hK hL).hom =
      (derivedGlobalSectionsOver (𝟙 (Spec R))).map
          (affinePseudoCoherentDerivedSheafHomIso R K L hK hL).hom ≫
        (derivedGlobalSectionsTildeIso R _).hom :=
  rfl

/-- Let $R$ be a commutative ring, $K$ a pseudo-coherent object of $D(R)$ and $L$ a bounded below
object of $D(R)$.  This is the isomorphism of $R$-modules $H^n(R\operatorname{Hom}_R(K, L)) \cong
\operatorname{Hom}_{D(R)}(K, L[n])$, the composite of

* $H^n(R\operatorname{Hom}_R(K, L)) \cong H^n(R\Gamma(\operatorname{Spec} R,
  R\mathcal{H}om(\widetilde K, \widetilde L)))$, by `derivedGlobalSectionsDerivedSheafHomTildeIso`;
* $H^n(R\Gamma(\operatorname{Spec} R, R\mathcal{H}om(\widetilde K, \widetilde L))) \cong
  \operatorname{Hom}(\widetilde K, \widetilde L[n])$, the cohomology of the derived internal Hom
  ([Stacks, Tag 0B6A]);
* $\operatorname{Hom}(\widetilde K, \widetilde L[n]) \cong \operatorname{Hom}_{D(R)}(K, L[n])$, as
  $K \mapsto \widetilde K$ is fully faithful ([Stacks, Tag 06Z0]). -/
def homologyDerivedHomLinearEquiv (K L : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hL : (DerivedCategory.TStructure.t).plus L) (n : ℤ) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
      ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj (op K, L))) ≃ₗ[R]
      (K ⟶ L⟦n⟧) :=
  letI := Scheme.linearOver (A := R) (𝟙 (Spec R))
  ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).mapIso
      (derivedGlobalSectionsDerivedSheafHomTildeIso R K L hK hL)).symm.toLinearEquiv.trans <|
    (homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv (A := R) (𝟙 (Spec R)) _ _
      n).trans <|
    ((derivedGlobalSectionsHomShiftLinearEquiv R _ _
      (isQuasicoherent_homology_mapDerivedCategory_obj R K)
      (isQuasicoherent_homology_mapDerivedCategory_obj R L) n).trans
      (Linear.homCongr R (derivedGlobalSectionsTildeIso R K)
        ((shiftFunctor _ n).mapIso (derivedGlobalSectionsTildeIso R L))))

private lemma symm_toLinearEquiv_trans_hom_apply {M N : ModuleCat.{u} R} (e : M ≅ N) {P : Type*}
    [AddCommGroup P] [Module R P] (φ : M ≃ₗ[R] P) (z : M) :
    (e.symm.toLinearEquiv.trans φ) (e.hom z) = φ z :=
  congrArg φ (e.hom_inv_id_apply z)

/-- The isomorphism `homologyDerivedHomLinearEquiv` sends the class in $H^n(R\operatorname{Hom}_R(K,
L))$ which corresponds to $u \colon \widetilde K \to \widetilde L[n]$ to the morphism
$R\Gamma(u)$, read through $R\Gamma(\widetilde K) \cong K$ and $R\Gamma(\widetilde L) \cong L$. -/
theorem homologyDerivedHomLinearEquiv_map_hom (K L : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hL : (DerivedCategory.TStructure.t).plus L) (n : ℤ)
    (z : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
      ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
        (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
          (op ((tilde.functor R).mapDerivedCategory.obj K))).obj
            ((tilde.functor R).mapDerivedCategory.obj L)))) :
    homologyDerivedHomLinearEquiv R K L hK hL n
      (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
        (derivedGlobalSectionsDerivedSheafHomTildeIso R K L hK hL).hom).hom z) =
      (derivedGlobalSectionsTildeIso R K).inv ≫
        ((derivedGlobalSectionsOver (𝟙 (Spec R))).map
          (homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv (A := R)
            (𝟙 (Spec R)) _ _ n z) ≫
          ((derivedGlobalSectionsOver (𝟙 (Spec R))).commShiftIso n).hom.app _) ≫
        (derivedGlobalSectionsTildeIso R L).hom⟦n⟧' := by
  refine (symm_toLinearEquiv_trans_hom_apply R
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).mapIso
      (derivedGlobalSectionsDerivedSheafHomTildeIso R K L hK hL)) _ z).trans ?_
  refine (Linear.homCongr_apply R (derivedGlobalSectionsTildeIso R K)
    ((shiftFunctor _ n).mapIso (derivedGlobalSectionsTildeIso R L)) _).trans ?_
  refine (congrArg (fun y ↦ ((derivedGlobalSectionsTildeIso R K).inv ≫ y) ≫
    (derivedGlobalSectionsTildeIso R L).hom⟦n⟧') (derivedGlobalSectionsHomShiftLinearEquiv_apply
      R _ _ (isQuasicoherent_homology_mapDerivedCategory_obj R K)
      (isQuasicoherent_homology_mapDerivedCategory_obj R L) n _)).trans ?_
  exact Category.assoc _ _ _

/-- Let $A$ and $B$ be objects of $D(\mathcal{O}_{\operatorname{Spec} R})$ with quasi-coherent
cohomology sheaves, $R\Gamma(A)$ pseudo-coherent and $R\Gamma(B)$ bounded below.  Under
$H^n(R\Gamma(R\mathcal{H}om(A, B))) \cong H^n(R\operatorname{Hom}_R(R\Gamma(A), R\Gamma(B))) \cong
\operatorname{Hom}_{D(R)}(R\Gamma(A), R\Gamma(B)[n])$, a class which corresponds to $u \colon A \to
B[n]$ under $H^n(R\Gamma(R\mathcal{H}om(A, B))) \cong \operatorname{Hom}(A, B[n])$ is sent to
$R\Gamma(u)$. -/
theorem homologyDerivedHomLinearEquiv_map_derivedSheafHom (A B : DerivedCategory (Spec R).Modules)
    (hA : ∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj A).IsQuasicoherent)
    (hB : ∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj B).IsQuasicoherent)
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent
      ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj A))
    (hL : (DerivedCategory.TStructure.t).plus ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj B))
    (n : ℤ)
    (z : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj
      ((derivedGlobalSectionsOver (𝟙 (Spec R))).obj
        (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj (op A)).obj B))) :
    homologyDerivedHomLinearEquiv R _ _ hK hL n
        (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).map
          ((derivedGlobalSectionsOver (𝟙 (Spec R))).map
              (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).map
                  (tildeDerivedGlobalSectionsIso R A hA).hom.op).app B ≫
                ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj _).map
                  (tildeDerivedGlobalSectionsIso R B hB).inv) ≫
            (derivedGlobalSectionsDerivedSheafHomTildeIso R _ _ hK hL).hom)).hom z) =
      (derivedGlobalSectionsOver (𝟙 (Spec R))).map
          (homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv (A := R)
            (𝟙 (Spec R)) A B n z) ≫
        ((derivedGlobalSectionsOver (𝟙 (Spec R))).commShiftIso n).hom.app B := by
  have h1 := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (CategoryTheory.Functor.map_comp
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n)
      ((derivedGlobalSectionsOver (𝟙 (Spec R))).map
        (((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).map
            (tildeDerivedGlobalSectionsIso R A hA).hom.op).app B ≫
          ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj _).map
            (tildeDerivedGlobalSectionsIso R B hB).inv))
      (derivedGlobalSectionsDerivedSheafHomTildeIso R _ _ hK hL).hom)) z
  have h2 := homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv_naturality (A := R)
    (𝟙 (Spec R)) (tildeDerivedGlobalSectionsIso R A hA).hom
    (tildeDerivedGlobalSectionsIso R B hB).inv n z
  have h3 : (derivedGlobalSectionsOver (𝟙 (Spec R))).map
        (tildeDerivedGlobalSectionsIso R B hB).inv ≫
      (derivedGlobalSectionsTildeIso R _).hom = 𝟙 _ := by
    rw [← derivedGlobalSectionsOver_map_tildeDerivedGlobalSectionsIso_hom R B hB,
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  refine (congrArg _ h1).trans ((homologyDerivedHomLinearEquiv_map_hom R _ _ _ _ n _).trans ?_)
  refine (congrArg (fun y ↦ _ ≫ ((derivedGlobalSectionsOver (𝟙 (Spec R))).map y ≫ _) ≫ _)
    h2).trans ?_
  exact inv_comp_map_comp_commShiftIso_hom (derivedGlobalSectionsOver (𝟙 (Spec R))) n _ _ _ _ _
    (derivedGlobalSectionsOver_map_tildeDerivedGlobalSectionsIso_hom R A hA) h3

end AlgebraicGeometry
