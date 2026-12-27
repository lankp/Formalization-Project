/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CompleteIntersection.SheafExt
public import FourierMukai.ForStacks.AlgebraicGeometry.DerivedSheafHomCocycle
public import FourierMukai.ForStacks.AlgebraicGeometry.DerivedTilde.GlobalSectionsCocycle
public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.RestrictHomComplex

/-!
# Sections of sheaf Ext on an affine open subset, through cocycles

Let $X$ be a locally Noetherian scheme, $j \colon U = \operatorname{Spec}(R) \to X$ an open
immersion and $E, F \in D^b_{\mathrm{coh}}(X)$, represented by a complex $A$ and a K-injective
complex $I$.  A cocycle of sections over $U$ of the complex $\mathcal{H}om^\bullet(A, I)$ defines a
section over $U$ of $\mathcal{E}xt^q(E, F)$ and a morphism $E|_U \to F|_U[q]$; the isomorphism
$\Gamma(U, \mathcal{E}xt^q(E, F)) \cong \operatorname{Hom}(E|_U, F|_U[q])$ of [Lan26l, §2.6] carries
the first to the second.

## Main definitions

* `FourierMukai.CompleteIntersection.sheafExtSectionOfCocycle`: the section defined by a cocycle.
* `FourierMukai.CompleteIntersection.homRestrictOfCocycle`: the morphism defined by a cocycle.

## Main results

* `FourierMukai.CompleteIntersection.homRestrictLinearEquiv_sheafExtSectionOfCocycle`: the
  isomorphism on the section defined by a cocycle.
* `FourierMukai.CompleteIntersection.isIso_sheafExtSectionOfCocycle`: every section over $U$ comes
  from a cocycle, for the representatives of
  `FourierMukai.CompleteIntersection.exists_isKInjective_homComplex`.

## References

* [Lan26l], §2.6
* [Stacks, Tags 01XB, 08DL, 0B6A]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.Cohomology.RightDerivedCoEdge (homologyToMapHomology)
open Stacks.SheafOfModules (ringedSite)
open Stacks.SheafOfModules.Tensor (ringSheaf)
open scoped Stacks.Topology.SheafTensorAdditiveOnOpens

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace FourierMukai.CompleteIntersection

variable {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {E F : DerivedCategory X.Modules}
  {A I : CochainComplex X.Modules ℤ} [hI : I.IsKInjective]
  (eA : DerivedCategory.Q.obj A ≅ E) (eI : DerivedCategory.Q.obj I ≅ F)

/-- The complex $\mathcal{H}om^\bullet(P, J)$ of modules on a scheme.  It is an abbreviation of
`AlgebraicGeometry.RingedSite.sheafHomComplex`, so that its lemmas apply. -/
abbrev homComplex {Z : Scheme.{u}} (P J : CochainComplex Z.Modules ℤ) :
    CochainComplex Z.Modules ℤ :=
  (RingedSite.sheafHomComplex (ringedSite Z.sheaf) P J).obj

/-- The restriction of a complex to $U$.  It is an abbreviation so that the lemmas on
`CategoryTheory.Functor.mapHomologicalComplex` apply. -/
abbrev restrictComplex (A : CochainComplex X.Modules ℤ) : CochainComplex U.Modules ℤ :=
  ((Scheme.Modules.restrictFunctor j).mapHomologicalComplex (ComplexShape.up ℤ)).obj A

/-- The restriction of the complex $\mathcal{H}om^\bullet(A, I)$ to $U$.  It is an
abbreviation so that the lemmas on `restrictComplex` apply. -/
abbrev restrictHomComplex (A I : CochainComplex X.Modules ℤ) : CochainComplex U.Modules ℤ :=
  restrictComplex j (homComplex A I)

/-- For representatives $A$ of $E$ and $I$ of $F$, with $I$ K-injective, the complex
$\mathcal{H}om^\bullet(A, I)|_U$ represents $R\mathcal{H}om(E, F)|_U$. -/
def derivedSheafHomRestrictModelIso : DerivedCategory.Q.obj (restrictHomComplex j A I) ≅
    (Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj
        (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F) :=
  @Scheme.Hom.restrictHomComplexModelIso X U j _ A I hI E F eA eI

/-- The map of complexes $\mathcal{H}om^\bullet(A, I)|_U \to \mathcal{H}om^\bullet(A|_U, I|_U)$,
which sends a local homomorphism to itself
(`AlgebraicGeometry.RingedSite.sliceEquivTransportComplexMap_apply`). -/
def homComplexRestrictMap (A I : CochainComplex X.Modules ℤ) : restrictHomComplex j A I ⟶
    homComplex (restrictComplex j A) (restrictComplex j I) := j.restrictHomComplexMap A I

/-- The morphism `homComplexRestrictMap` is that of ringed sites, carried to schemes. -/
theorem homComplexRestrictMap_eq (A I : CochainComplex X.Modules ℤ) :
    homComplexRestrictMap j A I = j.restrictHomComplexMap A I :=
  rfl

/-- For representatives $A$ of $E$ and $I$ of $F$, with $I$ K-injective, the complex
$\mathcal{H}om^\bullet(A|_U, I|_U)$ represents $R\mathcal{H}om(E|_U, F|_U)$. -/
def derivedSheafHomRestrictComplexModelIso : ((Stacks.SheafOfModules.derivedSheafHom U.sheaf).obj
        (op ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E))).obj
          ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F) ≅
    DerivedCategory.Q.obj (homComplex (restrictComplex j A) (restrictComplex j I)) :=
  @Scheme.Hom.restrictedHomModelIso X U j _ A I hI E F eA eI

/-- The isomorphism $R\mathcal{H}om(E, F)|_U \cong R\mathcal{H}om(E|_U, F|_U)$ is the class of
`homComplexRestrictMap`. -/
theorem derivedSheafHomRestrictModelIso_hom_comp :
    (derivedSheafHomRestrictModelIso j eA eI).hom ≫ (derivedSheafHomRestrictIso E F j).hom =
      DerivedCategory.Q.map (homComplexRestrictMap j A I) ≫
        (derivedSheafHomRestrictComplexModelIso j eA eI).inv := by
  rw [derivedSheafHomRestrictIso_eq]
  exact @Scheme.Hom.restrictHomComplexModelIso_hom_comp X U j _ A I hI E F eA eI

variable (R : CommRingCat.{u}) (j : Spec R ⟶ X) [IsOpenImmersion j] (q : ℤ)

/-- For representatives $A$ of $E$ and $I$ of $F$, with $I$ K-injective, the section over $U$ of
$\mathcal{E}xt^q(E, F)$ defined by the class of a cocycle of sections of $\mathcal{H}om^\bullet(A,
I)$ over $U$. -/
def sheafExtSectionOfCocycle :
    (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (restrictHomComplex j A I)).homology q ⟶
      (globalSectionsOver (𝟙 (Spec R))).obj ((Scheme.Modules.restrictFunctor j).obj
        (Stacks.SheafOfModules.derivedSheafExt X.sheaf E F q)) :=
  (homologyToMapHomology (globalSectionsOver (𝟙 (Spec R))) (restrictHomComplex j A I) q ≫
    (globalSectionsOver (𝟙 (Spec R))).map
      ((DerivedCategory.homologyFunctorFactors (Spec R).Modules q).inv.app _ ≫
        (DerivedCategory.homologyFunctor (Spec R).Modules q).map
          (derivedSheafHomRestrictModelIso j eA eI).hom)) ≫
    (globalSectionsOver (𝟙 (Spec R))).map
        ((DerivedCategoryB.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor j) q).app
          _).hom

/-- The restriction to $U$ of a complex representing $E$ represents $E|_U$. -/
def restrictComplexIso {A : CochainComplex X.Modules ℤ} {E : DerivedCategory X.Modules}
    (eA : DerivedCategory.Q.obj A ≅ E) : DerivedCategory.Q.obj (restrictComplex j A) ≅
      (Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E :=
  @Scheme.Hom.restrictModelIso X (Spec R) j _ A E eA

/-- The map $H^q(\Gamma(U, \mathcal{H}om^\bullet(A, I))) \to H^q(\Gamma(U,
\mathcal{H}om^\bullet(A|_U, I|_U)))$ induced by `homComplexRestrictMap`. -/
def homologyHomComplexRestrictMap (A I : CochainComplex X.Modules ℤ) :
    (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (restrictHomComplex j A I)).homology q ⟶
      (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (homComplex (restrictComplex j A) (restrictComplex j I))).homology q :=
  HomologicalComplex.homologyMap (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (homComplexRestrictMap j A I)) q

/-- For representatives $A$ of $E$ and $I$ of $F$, the morphism $E|_U \to F|_U[q]$ defined by the
class of a cocycle of sections of $\mathcal{H}om^\bullet(A, I)$ over $U$. -/
def homRestrictOfCocycle
    (w : (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (restrictHomComplex j A I)).homology q) :
    (Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E ⟶
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F)⟦q⟧ :=
  (restrictComplexIso R j eA).inv ≫
    homOfHomologyGlobalSections (A := R) (𝟙 (Spec R)) (restrictComplex j A) (restrictComplex j I) q
      (homologyHomComplexRestrictMap R j q A I w) ≫
      (CategoryTheory.shiftFunctor _ q).map (restrictComplexIso R j eI).hom

/-- The isomorphism $H^q(R\Gamma(U, R\mathcal{H}om(E|_U, F|_U))) \cong \operatorname{Hom}(E|_U,
F|_U[q])$ of [Stacks, Tag 0B6A] on the class of a cocycle of sections of
$\mathcal{H}om^\bullet(A|_U, I|_U)$. -/
theorem homologyDerivedSheafHomLinearEquiv_restrictComplex
    (w : (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (homComplex (restrictComplex j A) (restrictComplex j I))).homology q) :
    homologyDerivedGlobalSectionsOverDerivedSheafHomLinearEquiv (A := R) (𝟙 (Spec R))
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E)
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj F) q
      ((homologyGlobalSectionsToDerived R _ q ≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).map
          ((derivedGlobalSectionsOver (𝟙 (Spec R))).map
            (derivedSheafHomRestrictComplexModelIso j eA eI).inv)).hom w) =
      (restrictComplexIso R j eA).inv ≫
        homOfHomologyGlobalSections (A := R) (𝟙 (Spec R)) (restrictComplex j A)
          (restrictComplex j I) q w ≫
        (CategoryTheory.shiftFunctor _ q).map (restrictComplexIso R j eI).hom := by
  exact @RingedSite.homologySectionsOverRingDerivedSheafHomAddEquiv_modelIso
    (ringedSite (Spec R).sheaf) (⊤ : Opens (Spec R).toTopCat) isTerminalTop R _
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (𝟙 (Spec R) : Spec R ⟶ Spec R).appTop).hom
    (derivedGlobalSectionsOver (𝟙 (Spec R))) (derivedGlobalSectionsOverUnit (𝟙 (Spec R)))
    (derivedGlobalSectionsOver_isRightDerivedFunctor (𝟙 (Spec R))) _ _ _ _ _ _ _ _ _
    (@Scheme.Hom.instIsKInjectiveRestrictTransportComplex X (Spec R) j _ I hI)
    (restrictComplexIso R j eA) (restrictComplexIso R j eI) q w

/-- Two objects of $D(\mathcal{O}_X)$ have representatives $A$ and $I$, with $I$ K-injective, for
which the complex $\mathcal{H}om^\bullet(A, I)$ is K-injective: a K-flat $A$ and a K-injective $I$
(`AlgebraicGeometry.RingedSite.isKInjective_sheafHomComplex_of_isKFlat`). -/
theorem exists_isKInjective_homComplex (E F : DerivedCategory X.Modules) :
    ∃ (A I : CochainComplex X.Modules ℤ) (_ : I.IsKInjective)
      (_ : CochainComplex.IsKInjective (homComplex A I)),
      Nonempty (DerivedCategory.Q.obj A ≅ E) ∧ Nonempty (DerivedCategory.Q.obj I ≅ F) :=
  have hI : CochainComplex.IsKInjective
      (show CochainComplex (SheafOfModules.{u} (ringSheaf (ringedSite X.sheaf).O)) ℤ from
        RingedSite.kInjectiveModel (ringedSite X.sheaf) F) :=
    Stacks.Injectives.kInjectiveResolutionFunctor_obj_isKInjective _ _
  ⟨RingedSite.kFlatModel (ringedSite X.sheaf) E, RingedSite.kInjectiveModel (ringedSite X.sheaf) F,
    hI,
    RingedSite.isKInjective_sheafHomComplex_of_isKFlat (ringedSite X.sheaf) _ _
      (RingedSite.isKFlat_kFlatModel (ringedSite X.sheaf) E),
    ⟨RingedSite.kFlatModelIso (ringedSite X.sheaf) E⟩,
    ⟨RingedSite.kInjectiveModelIso (ringedSite X.sheaf) F⟩⟩

variable [IsLocallyNoetherian X]
  (hE : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) E)
  (hF : DerivedCategoryB.derivedCategoryBBounded (fun M : X.Modules ↦ M.IsCoherent) F)

/-- The cancellation of an isomorphism of modules on elements. -/
private lemma inv_apply_comp_hom {R : Type u} [Ring R] {a b c : ModuleCat.{u} R}
    (α : b ≅ c) (x : a ⟶ b) (w : a) : α.inv.hom ((x ≫ α.hom).hom w) = x.hom w := by
  simp

omit [IsLocallyNoetherian X] in
/-- The section of $\mathcal{E}xt^q(E, F)$ over $U$ defined by a cocycle, as a section of the
cohomology of $R\mathcal{H}om(E, F)|_U$. -/
private lemma map_inv_sheafExtSectionOfCocycle
    (w : (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (restrictHomComplex j A I)).homology q) :
    ((globalSectionsOver (𝟙 (Spec R))).map
        ((DerivedCategoryB.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor j) q).app
          (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F)).inv).hom
        (sheafExtSectionOfCocycle eA eI R j q w) =
      (homologyToMapHomology (globalSectionsOver (𝟙 (Spec R))) (restrictHomComplex j A I) q ≫
        (globalSectionsOver (𝟙 (Spec R))).map
          ((DerivedCategory.homologyFunctorFactors (Spec R).Modules q).inv.app _ ≫
            (DerivedCategory.homologyFunctor (Spec R).Modules q).map
              (derivedSheafHomRestrictModelIso j eA eI).hom)).hom w :=
  inv_apply_comp_hom ((globalSectionsOver (𝟙 (Spec R))).mapIso
    ((DerivedCategoryB.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor j) q).app
      (((Stacks.SheafOfModules.derivedSheafHom X.sheaf).obj (op E)).obj F))) _ w

/-- The isomorphism $\Gamma(U, \mathcal{E}xt^q(E, F)) \cong \operatorname{Hom}(E|_U, F|_U[q])$ sends
the section defined by a cocycle of sections of $\mathcal{H}om^\bullet(A, I)$ over $U$ to the
morphism which this cocycle defines. -/
theorem homRestrictLinearEquiv_sheafExtSectionOfCocycle
    (w : (((globalSectionsOver (𝟙 (Spec R))).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (restrictHomComplex j A I)).homology q) :
    globalSectionsDerivedSheafExtHomRestrictLinearEquiv E F hE hF R j q
        (sheafExtSectionOfCocycle eA eI R j q w) = homRestrictOfCocycle eA eI R j q w := by
  have h := congrArg (fun f ↦ f.hom w) (homologyToMapHomology_comp_inv_comp_map R q
    (derivedSheafHomRestrictModelIso j eA eI)
    (isQuasicoherent_homology_restrictFunctor_derivedSheafHom E F hE hF R j)
    (derivedSheafHomRestrictIso E F j).hom (homComplexRestrictMap j A I)
    (derivedSheafHomRestrictComplexModelIso j eA eI)
    (derivedSheafHomRestrictModelIso_hom_comp j eA eI))
  have h2 := homologyDerivedSheafHomLinearEquiv_restrictComplex eA eI R j q
    (homologyHomComplexRestrictMap R j q A I w)
  rw [globalSectionsDerivedSheafExtHomRestrictLinearEquiv_apply, map_inv_sheafExtSectionOfCocycle]
  refine Eq.trans (congrArg _ ?_) h2
  exact h

include hE hF in
/-- For representatives $A$ and $I$ with $\mathcal{H}om^\bullet(A, I)$ K-injective, every section
over $U$ of $\mathcal{E}xt^q(E, F)$ is defined by a unique class of cocycles of sections of
$\mathcal{H}om^\bullet(A, I)$ over $U$. -/
theorem isIso_sheafExtSectionOfCocycle (hAI : CochainComplex.IsKInjective (homComplex A I)) :
    IsIso (sheafExtSectionOfCocycle eA eI R j q) := by
  have : CochainComplex.IsKInjective (restrictHomComplex j A I) :=
    @Scheme.Hom.instIsKInjectiveRestrictTransportComplex X (Spec R) j _ (homComplex A I) hAI
  have h4 := isIso_homologyGlobalSectionsToDerived R (restrictHomComplex j A I) q
  rw [sheafExtSectionOfCocycle, ← homologyGlobalSectionsToDerived_comp_edge R
    (restrictHomComplex j A I) q (derivedSheafHomRestrictModelIso j eA eI)
    (isQuasicoherent_homology_restrictFunctor_derivedSheafHom E F hE hF R j)]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' h4 (IsIso.comp_isIso'
      (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) q).mapIso
        ((derivedGlobalSectionsOver (𝟙 (Spec R))).mapIso
          (derivedSheafHomRestrictModelIso j eA eI))).isIso_hom) (Iso.isIso_hom _)))
    ((globalSectionsOver (𝟙 (Spec R))).mapIso
      ((DerivedCategoryB.mapDerivedCategoryHomologyIso (Scheme.Modules.restrictFunctor j) q).app
        _)).isIso_hom

end FourierMukai.CompleteIntersection
