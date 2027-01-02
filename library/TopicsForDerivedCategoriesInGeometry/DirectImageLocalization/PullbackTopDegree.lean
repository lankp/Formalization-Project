/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackTensorSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackTopDegree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedSingleCounit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGEOfIsLESingle
public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexFromSingle
public import Preliminaries.Injectives.Ext.SpectralSequenceIntoFunctoriality
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSpellingBridge
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCounit
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDevissage
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQCoh
import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaQCohCoproducts
import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaTriangles
import Preliminaries.CohomologyOnSites.DerivedTensor.ShiftedDegreeZero
import SchemeTheory.LimitsOfSchemes.TopDegreeTensorNaturality
import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
import SchemeTheory.PropertiesOfSchemes.FormalGeometry.CompletionCriteria.OpenExtension

/-!
# The top cohomology of a derived pullback

Let `f : Y ⟶ X` be a morphism of algebraic spaces.  The derived pullback `Lf^*` maps `D^{≤ m}(X)`
into `D^{≤ m}(Y)`, and the top cohomology `H^m(Lf^* E)` is `f^* H^m(E)`, naturally in `E`.  For
modules `F` on `X` and `G` on `Y` and `g : f^* F ⟶ G`, the morphism `Lf^* F ⟶ f^* F ⟶ G` is adjoint
to `F ⟶ f_* G ⟶ Rf_* G`.

## Main results

* `DCAG.DirectImageLocalization.exists_isFlat_isStrictlyLE_representative`: the objects of
  `D^{≤ m}(X)` are represented by complexes of flat modules in degrees at most `m`.
* `DCAG.DirectImageLocalization.isIso_pullbackComparison_app_of_isStrictlyLE`: on such a
  complex `Lf^*` is computed termwise.
* `DCAG.DirectImageLocalization.isLE_pull`: `Lf^*` preserves `D^{≤ m}`.
* `DCAG.DirectImageLocalization.pullTopHomologyIso`,
  `homologySmallEtaleDerivedModulePullbackTopDegreeMap_naturality`:
  the isomorphism `H^m(Lf^* E) ≅ f^* H^m(E)`, and that it is natural.
* `DCAG.DirectImageLocalization.exists_toOrdinaryPullbackSingle_comp_eq`: the image under
  `Lf^*` of a morphism from a module to a complex of flat modules.
* `DCAG.DirectImageLocalization.homEquiv_pullPushAdj_toOrdinary_comp`: the two adjoint
  composites.

## References

* [Lan26m] P. Lank, arXiv:2612.37725, Reminder 6.2.
* [Stacks Project, Tags 03EW, 05T7, 06YY, 07A6, 0FND]
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space DCAG.AlgebraicSpace

universe u

namespace DCAG.DirectImageLocalization

/-! ### Modules in one degree, for abstract data -/

section Abstract

variable {A C : Type*} [Category A] [Abelian A] [HasDerivedCategory A]
  [Category C] [Abelian C] [HasDerivedCategory C]

variable (P mp : C ⥤ A) [P.Additive] (κ : P ⟶ mp) (L : DerivedCategory C ⥤ DerivedCategory A)
  (cmp : DerivedCategory.Qh ⋙ L ⟶ P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)

/-- The morphism `L(M[-d]) ⟶ P(M)[-d] ⟶ mp(M)[-d]` given by a comparison `cmp` of `L` with the
termwise functor `P` and by `κ : P ⟶ mp`. -/
private noncomputable def singleComparison (M : C) (d : ℤ) :
    L.obj ((DerivedCategory.singleFunctor C d).obj M) ⟶
      (DerivedCategory.singleFunctor A d).obj (mp.obj M) :=
  L.map ((DerivedCategory.singleFunctorIsoCompQh C d).hom.app M) ≫
    cmp.app ((HomotopyCategory.singleFunctor C d).obj M) ≫
    DerivedCategory.Qh.map ((P.mapHomotopyCategorySingleFunctor d).hom.app M) ≫
    (DerivedCategory.singleFunctorIsoCompQh A d).inv.app (P.obj M) ≫
    (DerivedCategory.singleFunctor A d).map (κ.app M)

private theorem singleComparison_naturality {M M' : C} (φ : M ⟶ M') (d : ℤ) :
    L.map ((DerivedCategory.singleFunctor C d).map φ) ≫ singleComparison P mp κ L cmp M' d =
      singleComparison P mp κ L cmp M d ≫
        (DerivedCategory.singleFunctor A d).map (mp.map φ) := by
  have h₁ := (DerivedCategory.singleFunctorIsoCompQh C d).hom.naturality φ
  have h₂ := cmp.naturality ((HomotopyCategory.singleFunctor C d).map φ)
  have h₃ := (P.mapHomotopyCategorySingleFunctor d).hom.naturality φ
  have h₄ := (DerivedCategory.singleFunctorIsoCompQh A d).inv.naturality (P.map φ)
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂ h₃ h₄
  simp only [singleComparison, Category.assoc]
  rw [← L.map_comp_assoc, h₁, L.map_comp_assoc, reassoc_of% h₂, ← Functor.map_comp_assoc, h₃,
    Functor.map_comp_assoc, reassoc_of% h₄, ← Functor.map_comp, κ.naturality, Functor.map_comp]

omit [HasDerivedCategory A] [HasDerivedCategory C] in
/-- A natural transformation `κ : P ⟶ mp`, applied termwise to the complex `M[0]`. -/
private theorem mapHomologicalComplex_app_single [mp.Additive] (M : C) :
    (NatTrans.mapHomologicalComplex κ (ComplexShape.up ℤ)).app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M) ≫
        (HomologicalComplex.singleMapHomologicalComplex mp (ComplexShape.up ℤ) 0).hom.app M =
      (HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℤ) 0).hom.app M ≫
        (HomologicalComplex.single A (ComplexShape.up ℤ) 0).map (κ.app M) := by
  refine HomologicalComplex.to_single_hom_ext ?_
  have aux : ∀ (Z : C) (_ : Z = M) (W : A) (r : mp.obj M = W) (p : mp.obj Z = W)
      (q : P.obj Z = P.obj M), κ.app Z ≫ eqToHom p = eqToHom q ≫ κ.app M ≫ eqToHom r := by
    rintro Z rfl W rfl p q
    simp
  simp only [HomologicalComplex.singleMapHomologicalComplex, NatIso.ofComponents_hom_app,
    HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f, ↓reduceDIte,
    HomologicalComplex.single_map_f_self, HomologicalComplex.singleObjXSelf,
    HomologicalComplex.singleObjXIsoOfEq, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc]
  exact aux _ (by simp [HomologicalComplex.single]) _ _ _ _

/-- The comparison for the termwise functor `P` followed by `κ` is `singleComparison`. -/
private theorem singleComparison_eq [mp.Additive] (M : C) :
    singleComparison P mp κ L cmp M 0 =
      L.map ((DerivedCategory.quotientCompQhIso C).inv.app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M)) ≫
        cmp.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M)) ≫
        (DerivedCategory.quotientCompQhIso A).hom.app
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M)) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex κ (ComplexShape.up ℤ)).app
          ((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M)) ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex mp
          (ComplexShape.up ℤ) 0).hom.app M) := by
  have h₁ : (P.mapHomotopyCategorySingleFunctor 0).hom.app M =
      (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℤ) 0).hom.app M) :=
    (Iso.inv_eq_inv ((P.mapHomotopyCategorySingleFunctor 0).app M)
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).mapIso
        ((HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℤ) 0).app M))).1
      (DCAG.DerivedIndexing.mapHomotopyCategorySingleFunctor_inv_app P M)
  have h₂ := (DerivedCategory.quotientCompQhIso A).hom.naturality
    ((HomologicalComplex.singleMapHomologicalComplex P (ComplexShape.up ℤ) 0).hom.app M)
  rw [← Functor.map_comp, mapHomologicalComplex_app_single, Functor.map_comp, singleComparison,
    h₁, DCAG.DerivedIndexing.singleFunctorIsoCompQh_hom_app,
    DCAG.DerivedSingleCounit.singleFunctorIsoCompQh_inv_app]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))))

omit [HasDerivedCategory A] [HasDerivedCategory C] in
/-- Let `c : M ⟶ K⁰` be a morphism with `c ≫ d = 0` and let `mp(c)` factor as `π : mp(M) ⟶ W`
followed by `μ : W ⟶ mp(K⁰)`, with `π` an epimorphism.  Then `μ ≫ d = 0`, and `mp` maps the
morphism of complexes `M[0] ⟶ K` to the composite `mp(M[0]) ≅ mp(M)[0] ⟶ W[0] ⟶ mp(K)`. -/
private theorem exists_mapHomologicalComplex_map_mkHomFromSingle_eq [mp.Additive] {M : C}
    {K : CochainComplex C ℤ} (c : M ⟶ K.X 0)
    (hc : ∀ j, (ComplexShape.up ℤ).Rel 0 j → c ≫ K.d 0 j = 0) {W : A} (π : mp.obj M ⟶ W) [Epi π]
    (μ : W ⟶ mp.obj (K.X 0)) (h : π ≫ μ = mp.map c) :
    ∃ ν : (HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj W ⟶
        (mp.mapHomologicalComplex (ComplexShape.up ℤ)).obj K,
      (mp.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (HomologicalComplex.mkHomFromSingle c hc) =
        (HomologicalComplex.singleMapHomologicalComplex mp (ComplexShape.up ℤ) 0).hom.app M ≫
          (HomologicalComplex.single A (ComplexShape.up ℤ) 0).map π ≫ ν := by
  have hμ (j : ℤ) (hj : (ComplexShape.up ℤ).Rel 0 j) :
      μ ≫ ((mp.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).d 0 j = 0 := by
    refine (cancel_epi π).1 ?_
    rw [reassoc_of% h, Limits.comp_zero]
    exact (mp.map_comp _ _).symm.trans ((congrArg mp.map (hc j hj)).trans (mp.map_zero _ _))
  refine ⟨HomologicalComplex.mkHomFromSingle μ hμ, ?_⟩
  refine (Iso.inv_comp_eq ((HomologicalComplex.singleMapHomologicalComplex mp
    (ComplexShape.up ℤ) 0).app M)).1 (HomologicalComplex.from_single_hom_ext ?_)
  simp [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    HomologicalComplex.single_map_f_self, h, ← Functor.map_comp]

/-- Five commutative squares, of which the lower morphisms are isomorphisms. -/
private theorem comp_eq_of_squares {D : Type*} [Category* D] {S₀ S₁ S₂ S₃ S₄ K₀ K₁ K₂ K₃ K₄ T W : D}
    {f : S₀ ⟶ K₀} {f₁ : S₁ ⟶ K₁} {f₂ : S₂ ⟶ K₂} {f₃ : S₃ ⟶ K₃} {f₄ : S₄ ⟶ K₄} {i : S₀ ⟶ S₁}
    {c : S₁ ⟶ S₂} {q : S₂ ⟶ S₃} {k : S₃ ⟶ S₄} {i' : K₀ ⟶ K₁} {c' : K₁ ⟶ K₂} {q' : K₂ ⟶ K₃}
    {k' : K₃ ⟶ K₄} {i'' : K₁ ⟶ K₀} {c'' : K₂ ⟶ K₁} {q'' : K₃ ⟶ K₂} {k'' : K₄ ⟶ K₃} {s : S₄ ⟶ T}
    {p : T ⟶ W} {v : W ⟶ K₄} (h₁ : f ≫ i' = i ≫ f₁) (h₂ : f₁ ≫ c' = c ≫ f₂) (h₃ : f₂ ≫ q' = q ≫ f₃)
    (h₄ : f₃ ≫ k' = k ≫ f₄) (h₅ : f₄ = s ≫ p ≫ v) (hi : i' ≫ i'' = 𝟙 _) (hc : c' ≫ c'' = 𝟙 _)
    (hq : q' ≫ q'' = 𝟙 _) (hk : k' ≫ k'' = 𝟙 _) :
    (i ≫ c ≫ q ≫ k ≫ s) ≫ p ≫ v ≫ k'' ≫ q'' ≫ c'' ≫ i'' = f := by
  simp only [Category.assoc]
  rw [← reassoc_of% h₅, ← reassoc_of% h₄, reassoc_of% hk, ← reassoc_of% h₃, reassoc_of% hq,
    ← reassoc_of% h₂, reassoc_of% hc, ← reassoc_of% h₁, hi, Category.comp_id]

/-- Let `c : M ⟶ K⁰` be a morphism with `c ≫ d = 0`, for a complex `K` at which the comparison `cmp`
is an isomorphism, and let `mp(c)` factor through an epimorphism `π : mp(M) ⟶ W`.  Then `L` maps the
morphism `M[0] ⟶ K` to `L(M[0]) ⟶ mp(M)[0] ⟶ W[0]` followed by a morphism `W[0] ⟶ L(K)`. -/
private theorem exists_singleComparison_comp_eq (hmp : mp.Additive) (hκ : IsIso κ) {M : C}
    {K : CochainComplex C ℤ}
    (hK : IsIso (cmp.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K))) (c : M ⟶ K.X 0)
    (hc : ∀ j, (ComplexShape.up ℤ).Rel 0 j → c ≫ K.d 0 j = 0) {W : A} (π : mp.obj M ⟶ W)
    (hπ : Epi π) (μ : W ⟶ mp.obj (K.X 0)) (h : π ≫ μ = mp.map c) :
    ∃ m : (DerivedCategory.singleFunctor A 0).obj W ⟶ L.obj (DerivedCategory.Q.obj K),
      singleComparison P mp κ L cmp M 0 ≫ (DerivedCategory.singleFunctor A 0).map π ≫ m =
        L.map (DerivedCategory.Q.map (HomologicalComplex.mkHomFromSingle c hc)) := by
  obtain ⟨ν, hν⟩ := exists_mapHomologicalComplex_map_mkHomFromSingle_eq mp c hc π μ h
  let ψ := HomologicalComplex.mkHomFromSingle c hc
  let κK := (NatIso.mapHomologicalComplex (asIso κ) (ComplexShape.up ℤ)).app K
  obtain ⟨c'', hc'', -⟩ := hK.out
  refine ⟨DerivedCategory.Q.map ν ≫ DerivedCategory.Q.map κK.inv ≫
    (DerivedCategory.quotientCompQhIso A).inv.app _ ≫ c'' ≫
      L.map ((DerivedCategory.quotientCompQhIso C).hom.app K), ?_⟩
  rw [singleComparison_eq]
  exact comp_eq_of_squares
    ((L.map_comp _ _).symm.trans ((congrArg L.map
      ((DerivedCategory.quotientCompQhIso C).inv.naturality ψ)).trans (L.map_comp _ _)))
    (cmp.naturality ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map ψ))
    ((DerivedCategory.quotientCompQhIso A).hom.naturality
      ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map ψ))
    ((Functor.map_comp _ _ _).symm.trans ((congrArg DerivedCategory.Q.map
      ((NatTrans.mapHomologicalComplex κ (ComplexShape.up ℤ)).naturality ψ)).trans
        (Functor.map_comp _ _ _)))
    ((congrArg DerivedCategory.Q.map hν).trans ((Functor.map_comp _ _ _).trans
      (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))))
    ((L.map_comp _ _).symm.trans ((congrArg L.map (Iso.inv_hom_id_app _ _)).trans (L.map_id _)))
    hc'' (Iso.hom_inv_id_app _ _)
    ((Functor.map_comp _ _ _).symm.trans ((congrArg DerivedCategory.Q.map κK.hom_inv_id).trans
      (CategoryTheory.Functor.map_id _ _)))

variable {d : ℤ}

/-- The morphism `H^d(L(E)) ⟶ T(H^d(E))` for `E` in `D^{≤ d}`, induced by the truncation
`E ⟶ H^d(E)[-d]` and morphisms `c M : L(M[-d]) ⟶ T(M)[-d]`. -/
private noncomputable def topDegreeComparison (T : C ⥤ A)
    (c : ∀ M : C, L.obj ((DerivedCategory.singleFunctor C d).obj M) ⟶
      (DerivedCategory.singleFunctor A d).obj (T.obj M))
    (E : DerivedCategory C) (hE : E.IsLE d) :
    (DerivedCategory.homologyFunctor A d).obj (L.obj E) ⟶
      T.obj ((DerivedCategory.homologyFunctor C d).obj E) :=
  (DerivedCategory.homologyFunctor A d).map (L.map
      ((DerivedCategory.TStructure.t.truncGEπ d).app E ≫
        (DCAG.AlgebraicGeometry.TopDegreeBaseChange.truncGEIsoSingleHomology E d hE).hom)) ≫
    (DerivedCategory.homologyFunctor A d).map (c _) ≫
    (DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologySingleIso (T.obj _) d).hom

/-- Naturality of the composite of `E ⟶ H^d(E)[-d]` with a natural morphism at `H^d(E)`. -/
private theorem homology_map_comp_naturality (T : C ⥤ A)
    (c : ∀ M : C, L.obj ((DerivedCategory.singleFunctor C d).obj M) ⟶
      (DerivedCategory.singleFunctor A d).obj (T.obj M))
    (hc : ∀ {M M' : C} (φ : M ⟶ M'), L.map ((DerivedCategory.singleFunctor C d).map φ) ≫ c M' =
      c M ≫ (DerivedCategory.singleFunctor A d).map (T.map φ))
    {E E' : DerivedCategory C} (φ : E ⟶ E') (hE : E.IsLE d) (hE' : E'.IsLE d) :
    (DerivedCategory.homologyFunctor A d).map (L.map φ) ≫ topDegreeComparison L T c E' hE' =
      topDegreeComparison L T c E hE ≫
        T.map ((DerivedCategory.homologyFunctor C d).map φ) := by
  have h₁ := (DerivedCategory.TStructure.t.truncGEπ d).naturality φ
  have h₂ := DCAG.AlgebraicGeometry.TopDegreeBaseChange.truncGEIsoSingleHomology_hom_naturality
    φ d hE hE'
  have h : φ ≫ (DerivedCategory.TStructure.t.truncGEπ d).app E' ≫
        (DCAG.AlgebraicGeometry.TopDegreeBaseChange.truncGEIsoSingleHomology E' d hE').hom =
      ((DerivedCategory.TStructure.t.truncGEπ d).app E ≫
        (DCAG.AlgebraicGeometry.TopDegreeBaseChange.truncGEIsoSingleHomology E d hE).hom) ≫
        (DerivedCategory.singleFunctor C d).map ((DerivedCategory.homologyFunctor C d).map φ) := by
    rw [Category.assoc, ← h₂]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _))
  simp only [topDegreeComparison, Category.assoc]
  rw [← DCAG.AlgebraicGeometry.TopDegreeBaseChange.homologySingleIso_hom_naturality,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← L.map_comp, h, L.map_comp,
    Category.assoc, hc, Category.assoc]

omit [Abelian A] [HasDerivedCategory A] [Abelian C] [HasDerivedCategory C] in
/-- Let `l ⊣ r` and `L' ⊣ R` be adjunctions, `i` and `j` functors, and let `t : L'(i M) ⟶ j(l M)`
be natural in `M`.  If `v : i(r G) ⟶ R(j G)` satisfies `L'(v) ≫ ε = t ≫ j(ε)`, then `t ≫ j(g)` is
adjoint to `i(g') ≫ v` for `g : l F ⟶ G` with adjoint `g'`. -/
private theorem homEquiv_comp_map {D₁ D₂ : Type*} [Category D₁] [Category D₂] {l : C ⥤ A}
    {r : A ⥤ C} (adj : l ⊣ r) {L' : D₁ ⥤ D₂} {R : D₂ ⥤ D₁} (adj' : L' ⊣ R) (i : C ⥤ D₁)
    (j : A ⥤ D₂) (t : ∀ M : C, L'.obj (i.obj M) ⟶ j.obj (l.obj M))
    (ht : ∀ {M M' : C} (φ : M ⟶ M'), L'.map (i.map φ) ≫ t M' = t M ≫ j.map (l.map φ))
    {F : C} {G : A} (v : i.obj (r.obj G) ⟶ R.obj (j.obj G))
    (hv : L'.map v ≫ adj'.counit.app (j.obj G) = t (r.obj G) ≫ j.map (adj.counit.app G))
    (g : l.obj F ⟶ G) :
    adj'.homEquiv (i.obj F) (j.obj G) (t F ≫ j.map g) = i.map (adj.homEquiv F G g) ≫ v := by
  have h : l.map (adj.homEquiv F G g) ≫ adj.counit.app G = g :=
    (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv F G).symm_apply_apply g)
  rw [← Equiv.eq_symm_apply, Adjunction.homEquiv_counit, L'.map_comp, Category.assoc, hv,
    reassoc_of% ht, ← j.map_comp, h]

/-- Let `P ⊣ F` and `mp ⊣ w` be adjunctions with `F = w`, and let `L ⊣ R` be an adjunction whose
unit `u : F ⟶ R` and comparison `cmp : L ⟶ P` satisfy the counit identity: `L(u)` followed by the
counit of `L ⊣ R` is `cmp` followed by the counit of `P ⊣ F` (as in [Stacks, Tag 0FPI]).
Then the morphism `L(w(H)[0]) ⟶ L(R(H[0])) ⟶ H[0]` given by `u` and the counit
is `singleComparison` followed by the counit of `mp ⊣ w` at `H`. -/
private theorem map_singleUnit_comp_counit (hmp : mp.Additive) (F w : A ⥤ C) (hF₀ : F.Additive)
    (hw : w.Additive) (hF : F = w) (adjT : P ⊣ F) (adjM : mp ⊣ w)
    (hκ : κ = (adjT.leftAdjointUniq (adjM.ofNatIsoRight (eqToIso hF).symm)).hom)
    (R : DerivedCategory A ⥤ DerivedCategory C) (adjD : L ⊣ R)
    (u : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    (h0 : ∀ K, L.map (u.app K) ≫ adjD.counit.app (DerivedCategory.Qh.obj K) =
      cmp.app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Qh.map
          ((adjT.mapHomotopyCategoryAdjunction (ComplexShape.up ℤ)).counit.app K))
    (H : A) (v : (DerivedCategory.singleFunctor C 0).obj (w.obj H) ⟶
      R.obj ((DerivedCategory.singleFunctor A 0).obj H))
    (φ₁ : (DerivedCategory.singleFunctor C 0).obj (w.obj H) ⟶
      (DerivedCategory.singleFunctor C 0).obj (F.obj H))
    (φ₂ : (DerivedCategory.singleFunctor C 0).obj (F.obj H) ⟶
      R.obj ((DerivedCategory.singleFunctor A 0).obj H)) (hv : v = φ₁ ≫ φ₂)
    (hφ₁ : φ₁ =
      (Functor.isoWhiskerRight (eqToIso hF) (DerivedCategory.singleFunctor C 0)).inv.app H)
    (hφ₂ : φ₂ = (DCAG.DerivedFunctor.singleUnit F R u).app H) :
    L.map v ≫ adjD.counit.app ((DerivedCategory.singleFunctor A 0).obj H) =
      singleComparison P mp κ L cmp (w.obj H) 0 ≫
        (DerivedCategory.singleFunctor A 0).map (adjM.counit.app H) := by
  subst hF hκ hφ₁ hφ₂
  have hv' : v = (DCAG.DerivedFunctor.mapSingleQhIso F 0).inv.app H ≫
      (𝟙 _ ≫ u.app ((HomotopyCategory.singleFunctor A 0).obj H)) ≫
        R.map ((DerivedCategory.singleFunctorIsoCompQh A 0).inv.app H) := by
    rw [hv]
    simp [DCAG.DerivedFunctor.singleUnit]
  have h₁ := adjD.map_comp_map_comp_counit ((DCAG.DerivedFunctor.mapSingleQhIso F 0).inv.app H)
    (𝟙 _) (u.app ((HomotopyCategory.singleFunctor A 0).obj H))
    ((DerivedCategory.singleFunctorIsoCompQh A 0).inv.app H) (h0 _)
  have h₂ := DCAG.DerivedSingleCounit.single_counit F F rfl P mp adjT adjM L cmp rfl H
  have h₃ : (DerivedCategory.singleFunctorIsoCompQ C 0).hom.app (F.obj H) = 𝟙 _ := rfl
  have h₄ : (DerivedCategory.singleFunctorIsoCompQ A 0).inv.app (mp.obj (F.obj H)) = 𝟙 _ := rfl
  rw [hv', h₁, singleComparison_eq]
  refine h₂.trans ?_
  rw [h₃, h₄]
  simp only [Category.assoc]
  exact (congrArg (· ≫ _) (L.map_id _)).trans ((Category.id_comp _).trans
    (congrArg (fun t ↦ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ t) (Category.id_comp _)))

end Abstract

/-! ### The derived pullback of algebraic spaces -/

attribute [local instance 10000] HasDerivedCategory.standard

attribute [-instance] instAbelianModules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- **Reminder 6.2** (`remind:ascent-truncation`), representation by flat modules: an object of
`D^{≤ m}(X)` is represented by a complex of flat `𝒪_X`-modules concentrated in degrees at most `m`.

Source statement: "The objects of $D^{\leq m}(X)$ are represented by complexes of flat
$\mathcal{O}_X$-modules concentrated in degrees $\leq m$."

This is `AlgebraicGeometry.Space.exists_flat_representative_of_isLE` of AxiomMath (Stacks 03EW,
05T7). -/
@[paper Lan26m "remind:ascent-truncation" "(flat representatives)"]
theorem exists_isFlat_isStrictlyLE_representative (E : D B S hS X) (m : ℤ) (hE : E.IsLE m) :
    ∃ K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ,
      (∀ n : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
        (O := (smallEtaleRingedTopos B S hS X).O) (K.X n)) ∧
      K.IsStrictlyLE m ∧ Nonempty (DerivedCategory.Q.obj K ≅ E) :=
  exists_flat_representative_of_isLE E m hE

/-- **Reminder 6.2** (`remind:ascent-truncation`), the termwise computation: on a complex of flat
modules concentrated in degrees at most `m`, the canonical morphism from `Lf^*` to the termwise
pullback is an isomorphism.

Source statement: "On a bounded above complex of flat modules, $\mathbf{L}f^\ast$ is computed
termwise."

This is `AlgebraicGeometry.Space.isIso_smallEtaleDerivedModulePullbackComparison_app` of AxiomMath
(Stacks 06YY) for the K-flat complex `K`. -/
@[paper Lan26m "remind:ascent-truncation" "(termwise)"]
theorem isIso_pullbackComparison_app_of_isStrictlyLE (f : Y ⟶ X)
    (K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ) (m : ℤ)
    [K.IsStrictlyLE m]
    (hK : ∀ n : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS X).O) (K.X n)) :
    IsIso ((smallEtaleDerivedModulePullbackComparison B S hS f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) :=
  isIso_smallEtaleDerivedModulePullbackComparison_app B S hS f _
    (smallEtaleModuleKFlat_of_isStrictlyLE B S hS X K m hK)

/-- **Reminder 6.2** (`remind:ascent-truncation`), the derived pullback of `D^{≤ m}`: for a morphism
`f : Y ⟶ X` of algebraic spaces, `Lf^*` maps `D^{≤ m}(X)` into `D^{≤ m}(Y)`.

Source statement: "As $f^\ast$ is right exact, it follows that $\mathbf{L}f^\ast$ maps
$D^{\leq m}(X)$ into $D^{\leq m}(Y)$."

This is `AlgebraicGeometry.Space.isLE_smallEtaleDerivedModulePullback_obj` of AxiomMath. -/
@[paper Lan26m "remind:ascent-truncation" "(bound)"]
theorem isLE_pull (f : Y ⟶ X) {E : D B S hS X} {m : ℤ} (hE : E.IsLE m) :
    ((pull f).obj E).IsLE m :=
  isLE_smallEtaleDerivedModulePullback_obj f E m hE

/-- **Reminder 6.2** (`remind:ascent-truncation`), Equation (`eq:ascent-top`): the canonical
isomorphism `H^m(Lf^* E) ≅ f^* H^m(E)` for `E` in `D^{≤ m}(X)`.  For `E = F[0]` and `m = 0` it is
`H^0(Lf^* F) ≅ f^* F`.

Source statement: "for $E \in D^{\leq m}(X)$, there exist natural isomorphisms
$\mathcal{H}^m(\mathbf{L}f^\ast E) \cong f^\ast\mathcal{H}^m(E)$."  It is natural by
`homologySmallEtaleDerivedModulePullbackTopDegreeMap_naturality`.

The morphism and its invertibility are AxiomMath's
(`AlgebraicGeometry.Space.isIso_homologySmallEtaleDerivedModulePullbackTopDegreeMap`). -/
@[paper Lan26m "remind:ascent-truncation" "(top cohomology)", expose]
noncomputable def pullTopHomologyIso (f : Y ⟶ X) (E : D B S hS X) (m : ℤ) (hE : E.IsLE m) :
    (DerivedCategory.homologyFunctor _ m).obj ((pull f).obj E) ≅
      (modulePullback B S hS f).obj ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) m).obj E) :=
  @asIso _ _ _ _ (homologySmallEtaleDerivedModulePullbackTopDegreeMap f E m hE)
    (isIso_homologySmallEtaleDerivedModulePullbackTopDegreeMap f E m hE)

/-- The canonical morphism `Lf^*(M[-d]) ⟶ (f^* M)[-d]` as a case of `singleComparison`. -/
private theorem smallEtaleDerivedToOrdinaryPullbackSingle_eq (f : Y ⟶ X)
    (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) (d : ℤ) :
    smallEtaleDerivedToOrdinaryPullbackSingle f M d =
      singleComparison (DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
          (X := smallEtaleRingedTopos B S hS Y) (Y := smallEtaleRingedTopos B S hS X)
          (smallEtaleRingedToposHom B S hS f).toModulesHom)
        (modulePullback B S hS f) (pullbackModulesIsoModulePullback B S hS f).hom (pull f)
        (smallEtaleDerivedModulePullbackComparison B S hS f) M d :=
  rfl

/-- The canonical morphism `Lf^*(M[-d]) ⟶ (f^* M)[-d]` is natural in the module `M`. -/
theorem smallEtaleDerivedToOrdinaryPullbackSingle_naturality (f : Y ⟶ X)
    {M M' : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)} (φ : M ⟶ M') (d : ℤ) :
    (pull f).map ((DerivedCategory.singleFunctor _ d).map φ) ≫
        smallEtaleDerivedToOrdinaryPullbackSingle f M' d =
      smallEtaleDerivedToOrdinaryPullbackSingle f M d ≫
        (DerivedCategory.singleFunctor _ d).map ((modulePullback B S hS f).map φ) :=
  singleComparison_naturality _ _ (pullbackModulesIsoModulePullback B S hS f).hom _
    (smallEtaleDerivedModulePullbackComparison B S hS f) φ d

/-- Let `K` be a complex of flat `𝒪_X`-modules concentrated in degrees at most `m`, let `c : M ⟶ K⁰`
be a morphism with `c ≫ d = 0` and let `f^*(c)` factor as an epimorphism `π : f^*M ⟶ W` followed by
`μ : W ⟶ f^*(K⁰)`.  Then `μ` is a morphism of complexes `W[0] ⟶ f^*K`, and its composite with
`Lf^*M ⟶ f^*M ⟶ W` is the image of `c : M[0] ⟶ K` under `Lf^*`.  This is Equation (`eq:ascent-mu`)
in the proof of [Lan26m, Theorem 6.6]. -/
theorem exists_toOrdinaryPullbackSingle_comp_eq (f : Y ⟶ X)
    {M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)}
    (K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ) (m : ℤ)
    [K.IsStrictlyLE m]
    (hK : ∀ n : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS X).O) (K.X n)) (c : M ⟶ K.X 0)
    (hc : ∀ j, (ComplexShape.up ℤ).Rel 0 j → c ≫ K.d 0 j = 0)
    {W : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)}
    (π : (modulePullback B S hS f).obj M ⟶ W) (hπ : Epi π)
    (μ : W ⟶ (modulePullback B S hS f).obj (K.X 0)) (h : π ≫ μ = (modulePullback B S hS f).map c) :
    ∃ k : (DerivedCategory.singleFunctor _ 0).obj W ⟶ (pull f).obj (DerivedCategory.Q.obj K),
      smallEtaleDerivedToOrdinaryPullbackSingle f M 0 ≫
          (DerivedCategory.singleFunctor _ 0).map π ≫ k =
        (pull f).map (DerivedCategory.Q.map (HomologicalComplex.mkHomFromSingle c hc)) :=
  exists_singleComparison_comp_eq _ _ (pullbackModulesIsoModulePullback B S hS f).hom _
    (smallEtaleDerivedModulePullbackComparison B S hS f) (modulePullback_additive f)
    (Iso.isIso_hom _) (isIso_pullbackComparison_app_of_isStrictlyLE f K m hK) c hc
      π hπ μ h

/-- **Reminder 6.2** (`remind:ascent-truncation`), naturality of Equation (`eq:ascent-top`): the
isomorphism `H^m(Lf^* E) ≅ f^* H^m(E)` is compatible with the morphisms of `D^{≤ m}(X)`.

Source statement: "both sides are the cokernel of $f^\ast K^{m-1} \to f^\ast K^m$, compatibly with
morphisms of such complexes. Moreover, a morphism of $D^{\leq m}(X)$ is a fraction of morphisms of
such complexes." -/
@[paper Lan26m "remind:ascent-truncation" "(top cohomology, natural)"]
theorem homologySmallEtaleDerivedModulePullbackTopDegreeMap_naturality (f : Y ⟶ X)
    {E E' : D B S hS X} (φ : E ⟶ E') (m : ℤ) (hE : E.IsLE m) (hE' : E'.IsLE m) :
    (DerivedCategory.homologyFunctor _ m).map ((pull f).map φ) ≫
        homologySmallEtaleDerivedModulePullbackTopDegreeMap f E' m hE' =
      homologySmallEtaleDerivedModulePullbackTopDegreeMap f E m hE ≫
        (modulePullback B S hS f).map ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) m).map φ) :=
  homology_map_comp_naturality (pull f) (modulePullback B S hS f)
    (fun M ↦ smallEtaleDerivedToOrdinaryPullbackSingle f M m)
    (fun ψ ↦ smallEtaleDerivedToOrdinaryPullbackSingle_naturality f ψ m) φ hE hE'

/-- The canonical morphism `Lf^*((f_* G)[0]) ⟶ Lf^* Rf_*(G[0]) ⟶ G[0]` is the canonical morphism
to `(f^* f_* G)[0]` followed by the counit of `f^* ⊣ f_*` at `G`. -/
theorem pull_map_modulePushforwardSingleToDerived_comp_counit (f : Y ⟶ X)
    (G : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) :
    (pull f).map ((modulePushforwardSingleToDerived B S hS f).app G) ≫
        (pullPushAdj f).counit.app ((DerivedCategory.singleFunctor _ 0).obj G) =
      smallEtaleDerivedToOrdinaryPullbackSingle f ((modulePushforward B S hS f).obj G) 0 ≫
        (DerivedCategory.singleFunctor _ 0).map
          ((modulePullbackAdjunction B S hS f).counit.app G) := by
  have h := NatTrans.congr_app (modulePushforwardSingleToDerived_eq_singleUnit f) G
  have h' := (congrArg (spaceToToposDerived X).map (h.trans (NatTrans.comp_app _ _ G))).trans
    ((spaceToToposDerived X).map_comp _ _)
  have h₁ := @map_singleUnit_comp_counit
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) _ (SheafOfModules.instAbelian _)
    (HasDerivedCategory.standard _) _ (SheafOfModules.instAbelian _) (HasDerivedCategory.standard _)
    (smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules (modulePullback B S hS f)
    (RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHom B S hS f))
    (pullbackModulesIsoModulePullback B S hS f).hom (smallEtaleDerivedModulePullback B S hS f)
    (smallEtaleDerivedModulePullbackComparison B S hS f) (modulePullback_additive f)
    (smallEtaleRingedToposHom B S hS f).pushforwardModules (modulePushforward B S hS f)
    (RingedToposHom.pullbackAdjPushforwardModules
      (smallEtaleRingedToposHom B S hS f)).right_adjoint_additive
    (modulePushforward_additive B S hS f) (pushforwardModules_eq_modulePushforward B S hS f)
    (RingedToposHom.pullbackAdjPushforwardModules (smallEtaleRingedToposHom B S hS f))
    (modulePullbackAdjunction B S hS f)
    (by
      rw [← pushforwardModulesIsoModulePushforward_eq_eqToIso, pullbackModulesIsoModulePullback]
      rfl)
    (DCAG.Cohomology.DerivedPushforward.derivedPushforward (X := smallEtaleRingedTopos B S hS Y)
      (Y := smallEtaleRingedTopos B S hS X) (smallEtaleRingedToposHom B S hS f))
    (smallEtaleDerivedModuleAdjunction B S hS f) _
    (smallEtaleDerivedModuleAdjunction_counit_fac B S hS f) G _ _ _ h'
    (spaceToToposDerived_map X _) (spaceToToposDerived_map X _)
  have h₂ := smallEtaleDerivedToOrdinaryPullbackSingle_eq f ((modulePushforward B S hS f).obj G) 0
  exact h₁.trans (congrArg (· ≫ _) h₂.symm)

/-- **Reminder 6.2** (`remind:ascent-truncation`), Equation (`eq:ascent-adjoint`): for an
`𝒪_X`-module `F`, an `𝒪_Y`-module `G` and `g : f^* F ⟶ G`, the composites `Lf^* F ⟶ f^* F ⟶ G` and
`F ⟶ f_* G ⟶ Rf_* G` correspond to each other under the adjunction of `Lf^*` and `Rf_*`.

Source statement: "Then the two composites
$\mathbf{L}f^\ast\mathcal{F} \to f^\ast\mathcal{F} \xrightarrow{g} \mathcal{G}$ and
$\mathcal{F} \to f_\ast\mathcal{G} \to \mathbf{R}f_\ast\mathcal{G}$ correspond to each other under
the adjunction between $\mathbf{L}f^\ast$ and $\mathbf{R}f_\ast$. Here the unlabelled arrows are,
from left to right, the truncation, the adjoint of $g$, and the canonical morphism."

The truncation is `AlgebraicGeometry.Space.smallEtaleDerivedToOrdinaryPullbackSingle`, which is an
isomorphism on `H^0`
(`AlgebraicGeometry.Space.isIso_homologySmallEtaleDerivedModulePullbackSingleMap`). -/
@[paper Lan26m "remind:ascent-truncation" "(adjoint composites)"]
theorem homEquiv_pullPushAdj_toOrdinary_comp (f : Y ⟶ X)
    (F : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
    (G : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
    (g : (modulePullback B S hS f).obj F ⟶ G) :
    (pullPushAdj f).homEquiv ((DerivedCategory.singleFunctor _ 0).obj F)
        ((DerivedCategory.singleFunctor _ 0).obj G)
        (smallEtaleDerivedToOrdinaryPullbackSingle f F 0 ≫
          (DerivedCategory.singleFunctor _ 0).map g) =
      (DerivedCategory.singleFunctor _ 0).map ((modulePullbackAdjunction B S hS f).homEquiv F G g) ≫
        (modulePushforwardSingleToDerived B S hS f).app G :=
  homEquiv_comp_map (modulePullbackAdjunction B S hS f) (pullPushAdj f) _ _
    (fun M ↦ smallEtaleDerivedToOrdinaryPullbackSingle f M 0)
    (fun φ ↦ smallEtaleDerivedToOrdinaryPullbackSingle_naturality f φ 0) _
    (pull_map_modulePushforwardSingleToDerived_comp_counit f G) g

end DCAG.DirectImageLocalization
