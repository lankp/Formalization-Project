/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedCurryingOnModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.CurryingHomEquiv
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryingHomEquivNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsNaturality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorDual
public import Preliminaries.CohomologyOnSites.InternalHom.IntoAKInjectiveComplexGlobalValue
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison
import Preliminaries.CohomologyOfSheaves.KFlat.TensorProduct

/-!
# The derived tensor-Hom adjunction on complexes

Let `(C, O)` be a ringed site. The bijection between the morphisms `K ⟶ RSheafHom(L, M)` and the
morphisms `K ⊗ᴸ L ⟶ M` of `D(O)` is compared with the bijection between the morphisms of complexes
`A ⟶ SheafHom(B, C)` and `Tot(A ⊗ B) ⟶ C`.

## Main results

* `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_model`: the comparison for K-flat complexes `A`
  and `B` and a K-injective complex `C`.
* `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_Q_map_comp_strictlyPerfectHomComparison`: the
  comparison for all complexes.
* `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv_strictlyPerfectHomComparison`: the morphism
  `SheafHom(B, C) ⟶ RSheafHom(B, C)` corresponds to the evaluation of `SheafHom(B, C)`.

## References

* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
* [Stacks Project, Tag 08DM](https://stacks.math.columbia.edu/tag/08DM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite CochainComplex.HomComplex
open DCAG.Cohomology.ModuleSections
open DCAG.SheafOfModules.Tensor (ringSheaf tensorComplex)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- On `SheafHom(B, I)` with `B` K-flat and `I` K-injective the isomorphism
`RSheafHom(K, RSheafHom(L, M)) ≅ RSheafHom(K ⊗ᴸ L, M)` is the class of the isomorphism
`SheafHom(A, SheafHom(B, I)) ≅ SheafHom(Tot(A ⊗ B), I)`. -/
theorem derivedCurryIso_hom_model
    (A B I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hB : DCAG.SheafOfModules.IsKFlat X.O B) [I.IsKInjective] :
    haveI := isKInjective_sheafHomComplex_of_isKFlat X B I hB
    ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map
        (derivedSheafHomComparison X B I).inv ≫
      (derivedCurryIso X (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)
        (DerivedCategory.Q.obj I)).hom =
    (derivedSheafHomComparison X A (sheafHomComplex X B I).obj).hom ≫
      DerivedCategory.Q.map (sheafHomTensorCurryIso X A B I).hom ≫
        (derivedSheafHomComparison X
            (((tensorComplex X.O).obj A).obj B) I).inv ≫
          ((derivedSheafHomBifunctor X).map
            ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight A B
              hB).hom.op).app (DerivedCategory.Q.obj I) := by
  have := isKInjective_sheafHomComplex_of_isKFlat X B I hB
  rw [derivedCurryIso_eq_representativeCurryingIso X A B I hB]
  change ((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map
        (derivedSheafHomComparison X B I).inv ≫
      ((((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map
          (derivedSheafHomComparison X B I).hom ≫
          (derivedSheafHomComparison X A (sheafHomComplex X B I).obj).hom) ≫
        DerivedCategory.Q.map (sheafHomTensorCurryIso X A B I).hom ≫
          ((derivedSheafHomComparison X
              (((tensorComplex X.O).obj A).obj B) I).inv ≫
            ((derivedSheafHomBifunctor X).map
              ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight A B
                hB).hom.op).app (DerivedCategory.Q.obj I))) = _
  rw [Category.assoc, Iso.inv_hom_id_map_assoc]

/-- The class of a morphism `f : A ⟶ I`, with `A` K-flat and `I` K-injective, comes from an element
of `H⁰(RΓ(RSheafHom(A, I)))` which corresponds to `Q(f)`. -/
private theorem exists_comparison_eq_and_globalSectionsEquiv_eq
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) [I.IsKInjective]
    [((sheafHomComplex X A I).obj).IsKInjective] (f : A ⟶ I) :
    ∃ x, (derivedHomGlobalSectionsComparison X A I).hom x = globalHomologyClass X A I f ∧
      derivedSheafHomGlobalSectionsEquiv X (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj I) x =
        DerivedCategory.Q.map f := by
  refine ⟨(derivedHomGlobalSectionsComparison X A I).inv (globalHomologyClass X A I f),
    Iso.inv_hom_id_apply _ _, ?_⟩
  rw [derivedSheafHomGlobalSectionsEquiv_eq_ofKFlat X A I hA]
  change derivedSheafHomGlobalSectionsEquivOfKInjectiveHom X A I _ = _
  rw [derivedSheafHomGlobalSectionsEquivOfKInjectiveHom_eq_comparison, Iso.inv_hom_id_apply,
    sheafHomGlobalHomologyEquivDerivedCategoryHom_globalHomologyClass]

/-- The isomorphism `SheafHom(A, SheafHom(B, I)) ≅ SheafHom(Tot(A ⊗ B), I)` sends the class of `f`
to the class of the transpose of `f`. -/
theorem homologyMap_globalHomologyClass_curryHomEquiv
    (A B I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (f : A ⟶ (sheafHomComplex X B I).obj) :
    HomologicalComplex.homologyMap
        (globalSectionsComplexMap X (sheafHomTensorCurryIso X A B I).hom) 0
          (globalHomologyClass X A (sheafHomComplex X B I).obj f) =
      globalHomologyClass X _ I (curryHomEquiv X A B I f) := by
  refine homologyMap_globalHomologyClass X _ f _ ?_
  have h : ULift.up (Cochain.ofHom (curryHomEquiv X A B I f)) =
      (sheafHomComplex X (((tensorComplex X.O).obj A).obj B) I).globalSectionsIso.hom.f 0
        ((globalSectionsComplexMap X (sheafHomTensorCurryIso X A B I).hom).f 0
          (globalHomSection X A (sheafHomComplex X B I).obj f)) :=
    congrArg ULift.up (Cocycle.cochain_ofHom_homOf_eq_coe
      (curryCocycleEquiv X A B I 0 (Cocycle.ofHom f)))
  exact ((congrArg ((sheafHomComplex X (((tensorComplex X.O).obj A).obj B)
    I).globalSectionsIso.inv.f 0) h).trans (ConcreteCategory.congr_hom
      (congrArg (fun ψ ↦ HomologicalComplex.Hom.f ψ 0)
        (sheafHomComplex X (((tensorComplex X.O).obj A).obj B) I).globalSectionsIso.hom_inv_id)
          _)).symm

/-- Let `B` be K-flat, let `I` be K-injective and let `f : A ⟶ SheafHom(B, I)`. The isomorphism
`RSheafHom(A, RSheafHom(B, I)) ≅ RSheafHom(A ⊗ᴸ B, I)` sends the class of `f` to the class of the
transpose of `f`. -/
private lemma homologyMap_derivedCurryIso_eq
    (A B I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hB : DCAG.SheafOfModules.IsKFlat X.O B) [I.IsKInjective]
    [((sheafHomComplex X B I).obj).IsKInjective]
    [((sheafHomComplex X A (sheafHomComplex X B I).obj).obj).IsKInjective]
    [((sheafHomComplex X (((tensorComplex X.O).obj A).obj B) I).obj).IsKInjective]
    (f : A ⟶ (sheafHomComplex X B I).obj) {x y}
    (hx : (derivedHomGlobalSectionsComparison X A (sheafHomComplex X B I).obj).hom x =
      globalHomologyClass X A (sheafHomComplex X B I).obj f)
    (hy : (derivedHomGlobalSectionsComparison X (((tensorComplex X.O).obj A).obj B) I).hom y =
      globalHomologyClass X _ I (curryHomEquiv X A B I f)) :
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((derivedModuleGlobalSections X).map (derivedCurryIso X (DerivedCategory.Q.obj A)
          (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj I)).hom)
        ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
          ((derivedModuleGlobalSections X).map
            (((derivedSheafHomBifunctor X).obj (op (DerivedCategory.Q.obj A))).map
              (derivedSheafHomComparison X B I).inv)) x) =
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).map
        ((derivedModuleGlobalSections X).map (((derivedSheafHomBifunctor X).map
          ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight A B
            hB).hom.op).app (DerivedCategory.Q.obj I))) y := by
  have h₂ := (derivedHomGlobalSectionsComparison_naturality_map X
    (sheafHomTensorCurryIso X A B I).hom x).trans <| (congrArg _ hx).trans <|
      (homologyMap_globalHomologyClass_curryHomEquiv X A B I f).trans hy.symm
  have h₃ := (((derivedModuleGlobalSections X).map_commSq
    ⟨(derivedCurryIso_hom_model X A B I hB).trans ((congrArg (_ ≫ ·)
      (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)⟩).map
      (DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0)).w
  exact (ConcreteCategory.congr_hom h₃ x).trans
    (congrArg _ ((ConcreteCategory.bijective_of_isIso _).1 h₂))

/-- Let `A` and `B` be K-flat, let `I` be K-injective, and let `θ` be the class of
`f : A ⟶ SheafHom(B, I)`. The transpose of `θ` is `A ⊗ᴸ B ≅ Tot(A ⊗ B) ⟶ I`, where the second map
is the transpose of `f`. -/
private lemma derivedCurryHomEquiv_eq_of_isKFlat
    (A B I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (hB : DCAG.SheafOfModules.IsKFlat X.O B)
    [I.IsKInjective] (f : A ⟶ (sheafHomComplex X B I).obj)
    {θ : DerivedCategory.Q.obj A ⟶ ((derivedSheafHomBifunctor X).obj
      (op (DerivedCategory.Q.obj B))).obj (DerivedCategory.Q.obj I)}
    (hθ : θ = DerivedCategory.Q.map f ≫ (derivedSheafHomComparison X B I).inv) :
    derivedCurryHomEquiv X (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)
        (DerivedCategory.Q.obj I) θ =
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight A B hB).hom ≫
        DerivedCategory.Q.map (curryHomEquiv X A B I f) := by
  have hT := DCAG.SheafOfModules.kFlat_tensorComplex X.O hA hB
  have hH : ((sheafHomComplex X B I).obj).IsKInjective :=
    isKInjective_sheafHomComplex_of_isKFlat X B I hB
  have : ((sheafHomComplex X A (sheafHomComplex X B I).obj).obj).IsKInjective :=
    isKInjective_sheafHomComplex_of_isKFlat X A _ hA
  have : ((sheafHomComplex X (((tensorComplex X.O).obj A).obj B) I).obj).IsKInjective :=
    isKInjective_sheafHomComplex_of_isKFlat X _ I hT
  obtain ⟨x, hx, hxf⟩ := exists_comparison_eq_and_globalSectionsEquiv_eq X A _ hA f
  obtain ⟨y, hy, hyf⟩ := exists_comparison_eq_and_globalSectionsEquiv_eq X _ I hT
    (curryHomEquiv X A B I f)
  have h₁ := derivedSheafHomGlobalSectionsEquiv_naturality_target X (DerivedCategory.Q.obj A)
    (derivedSheafHomComparison X B I).inv x
  have h₃ := homologyMap_derivedCurryIso_eq X A B I hB f hx hy
  rw [hθ, ← hxf, ← h₁, derivedCurryHomEquiv_globalSections, h₃, ← hyf]
  exact derivedSheafHomGlobalSectionsEquiv_naturality_source X _ _ y

/-- Let `A` and `B` be K-flat, let `I` be K-injective and let `f : A ⟶ SheafHom(B, I)`. The
transpose of the class of `f` is `A ⊗ᴸ B ≅ Tot(A ⊗ B) ⟶ I`, where the second map is the transpose
of `f`. -/
theorem derivedCurryHomEquiv_model
    (A B I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hA : DCAG.SheafOfModules.IsKFlat X.O A) (hB : DCAG.SheafOfModules.IsKFlat X.O B)
    [I.IsKInjective] (f : A ⟶ (sheafHomComplex X B I).obj) :
    derivedCurryHomEquiv X (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)
        (DerivedCategory.Q.obj I)
        (DerivedCategory.Q.map f ≫ (derivedSheafHomComparison X B I).inv) =
      ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).comparisonRight A B hB).hom ≫
        DerivedCategory.Q.map (curryHomEquiv X A B I f) :=
  derivedCurryHomEquiv_eq_of_isKFlat X A B I hA hB f rfl

/-! ### All complexes -/

variable (A B C : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- If `a` and `v` are isomorphisms, `a ≫ x ≫ v = s ≫ k ≫ c ≫ v` and `a ≫ t = s ≫ k`, then
`x = t ≫ c`. -/
private lemma eq_comp_of_comp_comp_eq {D : Type*} [Category D] {P P' T T' Y Y' : D}
    {a : P' ⟶ P} [IsIso a] {v : Y ⟶ Y'} [IsIso v] {x : P ⟶ Y} {s : P' ⟶ T'} {k : T' ⟶ T}
    {c : T ⟶ Y} {t : P ⟶ T} (h : a ≫ x ≫ v = s ≫ k ≫ c ≫ v) (ht : a ≫ t = s ≫ k) :
    x = t ≫ c := by
  rw [← cancel_mono v, ← cancel_epi a, h, ← Category.assoc s, ← ht]
  simp only [Category.assoc]

/-- For morphisms of complexes `u : A' ⟶ A`, `φ : B' ⟶ B`, `v : C ⟶ C'` and `f : A ⟶ SheafHom(B, C)`
the transpose of `Q(u ≫ f ≫ SheafHom(φ, v))` is `u ⊗ᴸ φ`, followed by the transpose of `Q(f)` and by
`v`. -/
private lemma derivedCurryHomEquiv_Q_map_comp_naturality
    {A B C} {A' B' C' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (u : A' ⟶ A) (φ : B' ⟶ B) (v : C ⟶ C') (f : A ⟶ (sheafHomComplex X B C).obj)
    {θ : DerivedCategory.Q.obj A' ⟶ ((derivedSheafHomBifunctor X).obj
      (op (DerivedCategory.Q.obj B'))).obj (DerivedCategory.Q.obj C')}
    (hθ : θ = DerivedCategory.Q.map (u ≫ f ≫ homMap X φ v) ≫
      strictlyPerfectHomComparison X (derivedInternalHomOfBifunctor X) B' C') :
    derivedCurryHomEquiv X (DerivedCategory.Q.obj A') (DerivedCategory.Q.obj B')
        (DerivedCategory.Q.obj C') θ =
      (((DCAG.SheafOfModules.derivedTensorProductFunctor X).map
            (DerivedCategory.Q.map u)).app (DerivedCategory.Q.obj B') ≫
          ((DCAG.SheafOfModules.derivedTensorProductFunctor X).obj
            (DerivedCategory.Q.obj A)).map (DerivedCategory.Q.map φ)) ≫
        derivedCurryHomEquiv X (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)
          (DerivedCategory.Q.obj C) (DerivedCategory.Q.map f ≫
            strictlyPerfectHomComparison X (derivedInternalHomOfBifunctor X) B C) ≫
          DerivedCategory.Q.map v := by
  have h : DerivedCategory.Q.map (u ≫ f ≫ homMap X φ v) ≫
        strictlyPerfectHomComparison X (derivedInternalHomOfBifunctor X) B' C' =
      DerivedCategory.Q.map u ≫ (DerivedCategory.Q.map f ≫
          strictlyPerfectHomComparison X (derivedInternalHomOfBifunctor X) B C) ≫
        ((derivedSheafHomBifunctor X).map (DerivedCategory.Q.map φ).op).app _ ≫
          ((derivedSheafHomBifunctor X).obj _).map (DerivedCategory.Q.map v) := by
    simp only [Functor.map_comp, Category.assoc]
    exact congrArg (DerivedCategory.Q.map u ≫ DerivedCategory.Q.map f ≫ ·)
      (strictlyPerfectHomComparison_naturality X (derivedInternalHomOfBifunctor X) B B' C C' φ v)
  rw [hθ, h, derivedCurryHomEquiv_naturality]

/-- The transpose of `A ⟶ SheafHom(B, C) ⟶ RSheafHom(B, C)`, where the first map is a morphism of
complexes `f`, is `A ⊗ᴸ B ⟶ Tot(A ⊗ B) ⟶ C`, where the second map is the transpose of `f`. -/
theorem derivedCurryHomEquiv_Q_map_comp_strictlyPerfectHomComparison
    (f : A ⟶ (sheafHomComplex X B C).obj) :
    derivedCurryHomEquiv X (DerivedCategory.Q.obj A) (DerivedCategory.Q.obj B)
        (DerivedCategory.Q.obj C) (DerivedCategory.Q.map f ≫
          strictlyPerfectHomComparison X (derivedInternalHomOfBifunctor X) B C) =
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).toTensor A B ≫
        DerivedCategory.Q.map (curryHomEquiv X A B C f) := by
  obtain ⟨A', u, hA', hu⟩ := DCAG.SheafOfModules.exists_kFlat_quasiIso X A
  obtain ⟨B', φ, hB', hφ⟩ := DCAG.SheafOfModules.exists_kFlat_quasiIso X B
  have : IsIso (DerivedCategory.Q.map u) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hu
  have : IsIso (DerivedCategory.Q.map φ) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hφ
  obtain ⟨I, v, hI, hv⟩ : ∃ (I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
      (v : C ⟶ I), I.IsKInjective ∧ QuasiIso v :=
    ⟨_, (kInjectiveAugmentation X).app C, inferInstance, inferInstance⟩
  have : IsIso (DerivedCategory.Q.map v) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hv
  obtain ⟨θ, hθ⟩ : ∃ θ : DerivedCategory.Q.obj A' ⟶ ((derivedSheafHomBifunctor X).obj
      (op (DerivedCategory.Q.obj B'))).obj (DerivedCategory.Q.obj I),
      θ = DerivedCategory.Q.map (u ≫ f ≫ homMap X φ v) ≫
        (derivedSheafHomComparison X B' I).inv := ⟨_, rfl⟩
  have h := derivedCurryHomEquiv_eq_of_isKFlat X A' B' I hA' hB' _ hθ
  rw [← strictlyPerfectHomComparison_eq_homComparison_inv X
    (derivedInternalHomOfBifunctor X)] at hθ
  rw [derivedCurryHomEquiv_Q_map_comp_naturality X u φ v f hθ, curryHomEquiv_naturality] at h
  have ht := (Category.assoc _ _ _).trans <|
    ((DCAG.SheafOfModules.canonicalDerivedTensorProduct X).toTensor_naturality u φ).trans <|
      congrArg₂ (· ≫ DerivedCategory.Q.map ·) ((DCAG.SheafOfModules.canonicalDerivedTensorProduct
        X).toTensor_eq_comparisonRight A' B' hB')
          (HomologicalComplex.mapBifunctorMap_eq_map₂_comp _ _ u φ).symm
  exact eq_comp_of_comp_comp_eq (h.trans (congrArg (_ ≫ ·) ((DerivedCategory.Q.map_comp _ _).trans
    (congrArg (_ ≫ ·) (DerivedCategory.Q.map_comp _ _))))) ht

/-- The morphism `SheafHom(B, C) ⟶ RSheafHom(B, C)` corresponds to
`SheafHom(B, C) ⊗ᴸ B ⟶ Tot(SheafHom(B, C) ⊗ B) ⟶ C`, where the second map is the evaluation. -/
theorem derivedCurryHomEquiv_strictlyPerfectHomComparison :
    derivedCurryHomEquiv X (DerivedCategory.Q.obj (sheafHomComplex X B C).obj)
        (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj C)
        (strictlyPerfectHomComparison X (derivedInternalHomOfBifunctor X) B C) =
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct X).toTensor
          (sheafHomComplex X B C).obj B ≫
        DerivedCategory.Q.map (cochainEvaluation X B C) := by
  have h := derivedCurryHomEquiv_Q_map_comp_strictlyPerfectHomComparison X _ B C
    (𝟙 (sheafHomComplex X B C).obj)
  simpa [cochainEvaluation] using h

end AlgebraicGeometry.RingedSite

end
