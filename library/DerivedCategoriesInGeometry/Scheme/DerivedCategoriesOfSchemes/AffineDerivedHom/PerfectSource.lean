/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffineDerivedHom/PerfectSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.CohomologyOnSites.DerivedTensor.ShortComplexDiagramHomology
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove
public import Preliminaries.MoreOnAlgebra.KFlat.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedHom.HomComplexTilde
public import Preliminaries.Categories.IsoNaturality
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexComparison
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomFiniteFree
public import Preliminaries.DerivedCategories.DerivedCategory.HomToInjectiveSingle
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.Perfect.Defs

/-!
# The derived internal Hom from a perfect complex on an affine scheme

Let `K` and `L` be objects of `D(R)` and `K` perfect. Then `Rℋom(K̃, L̃) ≅ RHom_R(K, L)~` on
`Spec R` [Stacks, Tag 0A6H], part (3)(b). For a bounded complex of finite projective modules this is
the isomorphism of Hom complexes `affineHomComplexTildeIso`. It is natural for maps of complexes,
and every morphism of `D(R)` between suitable representatives is given by one.

## Main definitions

* `AlgebraicGeometry.tildeDer`: the functor `D(R) ⥤ D(𝒪_{Spec R})`.
* `AlgebraicGeometry.affinePerfectDerivedSheafHomIso`: the isomorphism
  `Rℋom(K̃, L̃) ≅ RHom_R(K, L)~` for a perfect object `K`.

## Main results

* `AlgebraicGeometry.tilde_isFiniteFreeSummand`: the sheaf attached to a finite projective module is
  a direct summand of a finite free one.

## References

* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
* [Stacks Project, Tag 0A66](https://stacks.math.columbia.edu/tag/0A66)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry.RingedSite DCAG.SheafOfModules

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
  AlgebraicGeometry.tilde.preservesFiniteLimits
  DCAG.AffineTilde.preservesFiniteColimits_tildeFunctor

/-! ### The sheaves attached to finite projective modules -/

/-- The sheaf attached to a finite projective `R`-module is a direct summand of a finite free
`𝒪_{Spec R}`-module. -/
lemma tilde_isFiniteFreeSummand (R : CommRingCat.{u}) (M : ModuleCat.{u} R)
    [Module.Finite R M] [Projective M] :
    IsFiniteFreeSummand (specSite R) ((tilde.functor R).obj M) := by
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' R M
  let eI : ModuleCat.of R (ULift.{u} (Fin k) →₀ R) ≅ ModuleCat.of R (Fin k → R) :=
    ((Finsupp.domLCongr (Equiv.ulift.{u} (α := Fin k))).trans
      (Finsupp.linearEquivFunOnFinite R R (Fin k))).toModuleIso
  have : Epi (ModuleCat.ofHom f) := (ModuleCat.epi_iff_surjective _).mpr hf
  let p : ModuleCat.of R (ULift.{u} (Fin k) →₀ R) ⟶ M := eI.hom ≫ ModuleCat.ofHom f
  have : Epi p := epi_comp _ _
  let r : Retract M (ModuleCat.of R (ULift.{u} (Fin k) →₀ R)) :=
    ⟨Projective.factorThru (𝟙 M) p, p, Projective.factorThru_comp _ _⟩
  exact isFiniteFreeSummand_of_retract_free (specSite R) (ULift.{u} (Fin k))
    ((r.map (tilde.functor R)).trans
      (Retract.ofIso (tildeFinsupp (R := R) (ULift.{u} (Fin k)))))

/-- For a bounded complex `P` of finite projective `R`-modules the complex `P̃` is bounded and its
terms are direct summands of finite free modules. -/
lemma tildeComplex_bounded_isFiniteFreeSummand (R : CommRingCat.{u})
    (P : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Module.Finite R (P.X i)] [∀ i, Projective (P.X i)]
    (hP : {i : ℤ | ¬ IsZero (P.X i)}.Finite) :
    {i : ℤ | ¬ IsZero (((tildeCx R).obj P).X i)}.Finite ∧
      ∀ i : ℤ, IsFiniteFreeSummand (specSite R) (((tildeCx R).obj P).X i) :=
  ⟨hP.subset (tildeC_support_subset R P), fun i ↦ tilde_isFiniteFreeSummand R (P.X i)⟩

/-- The global sections of `M̃` given by elements of `M` are natural in `M`. -/
private lemma tilde_toOpen_map_app_apply {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (h : M ⟶ N) (α : M) :
    (tilde.map h).val.app (op (⊤ : Opens (PrimeSpectrum.Top R)))
        (tilde.toOpen M ⊤ α) = tilde.toOpen N ⊤ (h.hom α) :=
  ConcreteCategory.congr_hom (tilde.toOpen_map_app h ⊤) α

/-- The inverse of `affineHomComplexTildeIso` is natural in both complexes. -/
private lemma affineHomComplexTildeIso_inv_naturality (R : CommRingCat.{u})
    (P P' L L' : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Projective (P.X i)] [∀ i, Module.Finite R (P.X i)]
    [∀ i, Projective (P'.X i)] [∀ i, Module.Finite R (P'.X i)]
    (hP : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (hP' : {i : ℤ | ¬ IsZero (P'.X i)}.Finite)
    (f : P' ⟶ P) (g : L ⟶ L') :
    (tildeCx R).map (DCAG.HomComplex.TensorHomMap.map P P' L L' f g) ≫
        (affineHomComplexTildeIso R P' L' hP').inv =
      (affineHomComplexTildeIso R P L hP).inv ≫
        homMap (specSite R) ((tildeCx R).map f) ((tildeCx R).map g) := by
  ext n : 1
  apply tildeHom_ext_globalSections R
  intro α
  apply ((sheafHomComplex (specSite R) ((tildeCx R).obj P')
    ((tildeCx R).obj L')).sectionsEquiv ⊤ n).injective
  apply CochainComplex.HomComplex.Cochain.ext
  intro p q hpq
  refine Eq.trans (congrArg (fun z ↦
      (((sheafHomComplex (specSite R) ((tildeCx R).obj P')
          ((tildeCx R).obj L')).sectionsEquiv ⊤ n)
        (((affineHomComplexTildeIso R P' L' hP').inv.f n).val.app (op ⊤) z)).v p q hpq)
    (tilde_toOpen_map_app_apply
      ((DCAG.HomComplex.TensorHomMap.map P P' L L' f g).f n) α)) ?_
  trans (tildeTop R).map (f.f p) ≫ (tildeTop R).map (α.v p q hpq) ≫ (tildeTop R).map (g.f q)
  · refine (affineHomComplexTildeIso_inv_toOpen R P' L' hP' n p q hpq _).trans ?_
    refine (congrArg (fun h ↦ (tildeTop R).map h)
      (DCAG.HomComplex.TensorHomMap.mapDeg_v P P' L L' f g n α p q hpq)).trans ?_
    exact ((tildeTop R).map_comp _ _).trans
      (congrArg (fun v ↦ (tildeTop R).map (f.f p) ≫ v) ((tildeTop R).map_comp _ _))
  · refine Eq.trans (congrArg (fun v ↦ (tildeTop R).map (f.f p) ≫ v ≫
      (tildeTop R).map (g.f q))
        (affineHomComplexTildeIso_inv_toOpen R P L hP n p q hpq α).symm) ?_
    exact (sectionsIso_homMap_v (specSite R) ((tildeCx R).map f) ((tildeCx R).map g) ⊤ n p q hpq
      _).symm

/-- A bounded complex has finitely many nonzero terms. -/
private lemma finite_support_of_bounds {R : CommRingCat.{u}}
    (P : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] :
    {i : ℤ | ¬ IsZero (P.X i)}.Finite :=
  (Set.finite_Icc a b).subset fun i hi ↦
    ⟨not_lt.1 fun h ↦ hi (P.isZero_of_isStrictlyGE a i h),
      not_lt.1 fun h ↦ hi (P.isZero_of_isStrictlyLE b i h)⟩

/-- The derived internal Hom on `Spec R`. It is reducible, for the lemmas on
`RingedSite.DerivedInternalHom`. -/
abbrev specRHom (R : CommRingCat.{u}) :
    RingedSite.DerivedInternalHom.{u, u + 1} (specSite R) :=
  DCAG.SheafOfModules.derivedInternalHom (Spec R).sheaf

/-- The derived internal Hom on `Spec R` as a functor of a pair. -/
private abbrev sheafDerivedHom (R : CommRingCat.{u}) :=
  CategoryTheory.Functor.uncurry.obj (specRHom R).hom

private instance kInjectiveResolution_isKInjective (R : CommRingCat.{u})
    (F : CochainComplex ((Spec R).Modules) ℤ) :
    ((kInjectiveResolution (specSite R)).obj F).IsKInjective :=
  DCAG.Injectives.kInjectiveResolutionFunctor_obj_isKInjective _ F

private instance kInjectiveAugmentation_quasiIso (R : CommRingCat.{u})
    (F : CochainComplex ((Spec R).Modules) ℤ) :
    QuasiIso ((kInjectiveAugmentation (specSite R)).app F) :=
  DCAG.Injectives.kInjectiveResolutionInclusion_quasiIso _ F

private instance isIso_Q_map_kInjectiveAugmentation (R : CommRingCat.{u})
    (F : CochainComplex ((Spec R).Modules) ℤ) :
    IsIso (DerivedCategory.Q.map ((kInjectiveAugmentation (specSite R)).app F)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance

/-! ### The isomorphism for bounded complexes of finite projective modules -/

/-- The functor `D(R) ⥤ D(𝒪_{Spec R})` attached to `M ↦ M̃`. It is reducible, for the instances of
`mapDerivedCategory`. -/
abbrev tildeDer (R : CommRingCat.{u}) :=
  (tilde.functor R).mapDerivedCategory

/-- The functor `(K, L) ↦ Rℋom(K̃, L̃)`. -/
private abbrev affineSheafDerivedHom (R : CommRingCat.{u}) :=
  ((tildeDer R).op.prod (tildeDer R)) ⋙ sheafDerivedHom R

/-- The functor `(K, L) ↦ RHom_R(K, L)~`. -/
private abbrev affineModuleDerivedHom (R : CommRingCat.{u}) :=
  (DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom ⋙ tildeDer R

/-- For a bounded complex `P` of finite projective modules the internal Hom complex of `P̃` and `L̃`
computes `Rℋom(P̃, L̃)` [Stacks, Tag 08JH]. -/
private lemma isIso_strictlyPerfectHomComparison_tilde (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ)
    [∀ i, Projective (P.X i)] [∀ i, Module.Finite R (P.X i)]
    (hP : {i : ℤ | ¬ IsZero (P.X i)}.Finite) :
    IsIso (strictlyPerfectHomComparison (specSite R) (specRHom R)
      ((tildeCx R).obj P) ((tildeCx R).obj L)) :=
  strictlyPerfectHomComparison_isIso (specSite R) (specRHom R) _ _
    (tildeComplex_bounded_isFiniteFreeSummand R P hP).1
    (tildeComplex_bounded_isFiniteFreeSummand R P hP).2

/-- The isomorphism `Rℋom(P̃, L̃) ≅ RHom_R(P, L)~` for a bounded complex `P` of finite projective
modules. -/
private def affineModelIso (R : CommRingCat.{u})
    (P L : CochainComplex (ModuleCat.{u} R) ℤ) (b : ℤ)
    [P.IsStrictlyLE b] [∀ i, Projective (P.X i)] [∀ i, Module.Finite R (P.X i)]
    (hP : {i : ℤ | ¬ IsZero (P.X i)}.Finite) :
    (affineSheafDerivedHom R).obj
        (op (DerivedCategory.Q.obj P), DerivedCategory.Q.obj L) ≅
      (affineModuleDerivedHom R).obj
        (op (DerivedCategory.Q.obj P), DerivedCategory.Q.obj L) := by
  have := isIso_strictlyPerfectHomComparison_tilde R P L hP
  exact (sheafDerivedHom R).mapIso
      (Iso.prod ((tilde.functor R).mapDerivedCategoryFactors.app P).symm.op
        ((tilde.functor R).mapDerivedCategoryFactors.app L)) ≪≫
    (asIso (strictlyPerfectHomComparison (specSite R) (specRHom R)
      ((tildeCx R).obj P) ((tildeCx R).obj L))).symm ≪≫
    DerivedCategory.Q.mapIso (affineHomComplexTildeIso R P L hP) ≪≫
    ((tilde.functor R).mapDerivedCategoryFactors.app (CochainComplex.HomComplexR R P L)).symm ≪≫
    (tildeDer R).mapIso (DCAG.DerivedHom.projectiveHomComparison.iso P L b).symm

/-- The naturality square of a morphism `u` is the one of `v` if `u = v`. -/
private lemma naturality_of_hom_eq {C D : Type*} [Category* C] [Category* D]
    (F G : C ⥤ D) {Y Z : C} {u v : Y ⟶ Z} (huv : u = v)
    (eY : F.obj Y ⟶ G.obj Y) (eZ : F.obj Z ⟶ G.obj Z)
    (h : F.map u ≫ eZ = eY ≫ G.map u) : F.map v ≫ eZ = eY ≫ G.map v :=
  huv ▸ h

/-- If `(a ≫ b) ≫ c = d` and `b` is an identity, then `a ≫ c = d`. -/
lemma comp_eq_of_snd_eq_id {C : Type*} [Category* C] {Y Z W : C}
    {a : Y ⟶ Z} {b : Z ⟶ Z} (hb : b = 𝟙 Z) {c : Z ⟶ W} {d : Y ⟶ W}
    (h : (a ≫ b) ≫ c = d) : a ≫ c = d := by
  simpa only [hb, Category.comp_id] using h

/-- A functor preserves commutative squares. -/
lemma map_comp_naturality {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A B A' B' : C} {u : A ⟶ A'} {v : B ⟶ B'} {a : A ⟶ B} {b : A' ⟶ B'}
    (h : u ≫ b = a ≫ v) : F.map u ≫ F.map b = F.map a ≫ F.map v :=
  (F.map_comp _ _).symm.trans ((congrArg F.map h).trans (F.map_comp _ _))

/-- Five commutative squares side by side form a commutative square. -/
private lemma paste_five_squares {C : Type*} [Category* C]
    {S₀ S₁ S₂ S₃ S₄ S₅ T₀ T₁ T₂ T₃ T₄ T₅ : C}
    {u : S₀ ⟶ T₀} {a : S₀ ⟶ S₁} {a' : T₀ ⟶ T₁} {u₁ : S₁ ⟶ T₁}
    {b : S₁ ⟶ S₂} {b' : T₁ ⟶ T₂} {u₂ : S₂ ⟶ T₂}
    {c : S₂ ⟶ S₃} {c' : T₂ ⟶ T₃} {u₃ : S₃ ⟶ T₃}
    {d : S₃ ⟶ S₄} {d' : T₃ ⟶ T₄} {u₄ : S₄ ⟶ T₄}
    {e : S₄ ⟶ S₅} {e' : T₄ ⟶ T₅} {v : S₅ ⟶ T₅}
    (h₁ : u ≫ a' = a ≫ u₁) (h₂ : u₁ ≫ b' = b ≫ u₂) (h₃ : u₂ ≫ c' = c ≫ u₃)
    (h₄ : u₃ ≫ d' = d ≫ u₄) (h₅ : u₄ ≫ e' = e ≫ v) :
    u ≫ a' ≫ b' ≫ c' ≫ d' ≫ e' = (a ≫ b ≫ c ≫ d ≫ e) ≫ v := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, h₅]
  simp only [Category.assoc]

/-- The isomorphism `affineModelIso` is natural for maps of complexes. -/
private lemma affineModelIso_naturality (R : CommRingCat.{u})
    (P P' L L' : CochainComplex (ModuleCat.{u} R) ℤ) (b b' : ℤ)
    [P.IsStrictlyLE b] [P'.IsStrictlyLE b']
    [∀ i, Projective (P.X i)] [∀ i, Module.Finite R (P.X i)]
    [∀ i, Projective (P'.X i)] [∀ i, Module.Finite R (P'.X i)]
    (hP : {i : ℤ | ¬ IsZero (P.X i)}.Finite)
    (hP' : {i : ℤ | ¬ IsZero (P'.X i)}.Finite)
    (f : P' ⟶ P) (g : L ⟶ L') :
    (affineSheafDerivedHom R).map ((DerivedCategory.Q.map f).op, DerivedCategory.Q.map g) ≫
        (affineModelIso R P' L' b' hP').hom =
      (affineModelIso R P L b hP).hom ≫
        (affineModuleDerivedHom R).map
          ((DerivedCategory.Q.map f).op, DerivedCategory.Q.map g) := by
  have := isIso_strictlyPerfectHomComparison_tilde R P L hP
  have := isIso_strictlyPerfectHomComparison_tilde R P' L' hP'
  let S := sheafDerivedHom R
  let c := (tilde.functor R).mapDerivedCategoryFactors
  let e := CategoryTheory.Functor.isoWhiskerRight
    (NatIso.prod (NatIso.op c.symm) c) S
  have h₁ := e.hom.naturality (show (op P, L) ⟶ (op P', L') from (f.op, g))
  have h₂ := iso_inv_naturality
    (asIso (strictlyPerfectHomComparison (specSite R) (specRHom R)
      ((tildeCx R).obj P) ((tildeCx R).obj L)))
    (asIso (strictlyPerfectHomComparison (specSite R) (specRHom R)
      ((tildeCx R).obj P') ((tildeCx R).obj L')))
    _ _ (RingedSite.strictlyPerfectHomComparison_naturality (specSite R) (specRHom R)
      ((tildeCx R).obj P) ((tildeCx R).obj P') ((tildeCx R).obj L) ((tildeCx R).obj L')
      ((tildeCx R).map f) ((tildeCx R).map g))
  have h₃ := map_comp_naturality DerivedCategory.Q
    (iso_inv_naturality (affineHomComplexTildeIso R P L hP).symm
      (affineHomComplexTildeIso R P' L' hP').symm _ _
      (affineHomComplexTildeIso_inv_naturality R P P' L L' hP hP' f g))
  have h₄ := c.inv.naturality
    (DCAG.HomComplex.TensorHomMap.map P P' L L' f g)
  have h₅ := map_comp_naturality (tildeDer R)
    (iso_inv_naturality (DCAG.DerivedHom.projectiveHomComparison.iso P L b)
      (DCAG.DerivedHom.projectiveHomComparison.iso P' L' b') _ _
      (DCAG.DerivedHom.projectiveHomComparison.naturality P P' L L' b b' f g))
  exact paste_five_squares h₁ h₂ h₃ h₄ h₅

/-! ### Extension to perfect objects -/

/-- A bounded complex of finite projective modules, as a representative of a perfect object. -/
private structure PerfectModel (R : CommRingCat.{u}) where
  /-- The representing complex. -/
  complex : CochainComplex (ModuleCat.{u} R) ℤ
  /-- An upper bound for its support. -/
  bound : ℤ
  /-- The complex vanishes above `bound`. -/
  upper : complex.IsStrictlyLE bound
  /-- Every term is projective. -/
  projective : ∀ i, Projective (complex.X i)
  /-- Every term is a finite module. -/
  finite : ∀ i, Module.Finite R (complex.X i)
  /-- The complex has finite support. -/
  bdd : {i : ℤ | ¬ IsZero (complex.X i)}.Finite
  /-- Its class in the derived category is perfect. -/
  perfect : DCAG.Perfect.IsPerfect (DerivedCategory.Q.obj complex)

attribute [local instance] PerfectModel.upper PerfectModel.projective PerfectModel.finite

/-- The category of perfect objects of `D(R)`. -/
private abbrev PerfectObjects (R : CommRingCat.{u}) :=
  ObjectProperty.FullSubcategory (DCAG.Perfect.IsPerfect (R := R))

/-- The inclusion of the pairs `(K, L)` with `K` perfect into all pairs. -/
private abbrev perfectPairInclusion (R : CommRingCat.{u}) :=
  (ObjectProperty.ι (DCAG.Perfect.IsPerfect (R := R))).op.prod
    (𝟭 (DerivedCategory (ModuleCat.{u} R)))

/-- The pairs of a bounded complex of finite projective modules and a K-injective complex. -/
private abbrev affineModels (R : CommRingCat.{u}) :=
  PerfectModel R × {I : CochainComplex (ModuleCat.{u} R) ℤ // I.IsKInjective}

private abbrev affineModelObject (R : CommRingCat.{u}) (A : affineModels R) :
    (PerfectObjects R)ᵒᵖ × DerivedCategory (ModuleCat.{u} R) :=
  (op ⟨DerivedCategory.Q.obj A.1.complex, A.1.perfect⟩, DerivedCategory.Q.obj A.2.val)

private abbrev affineModelsFunctor (R : CommRingCat.{u}) :=
  inducedFunctor (affineModelObject R)

private lemma affineModelsFunctor_essSurj (R : CommRingCat.{u}) :
    (affineModelsFunctor R).EssSurj := by
  constructor
  rintro ⟨K, L⟩
  obtain ⟨P, a, b, ha, hb, hfin, hproj, ⟨eP⟩⟩ := K.unop.property
  have (i : ℤ) : Projective (P.X i) := inferInstance
  let p : PerfectModel R :=
    ⟨P, b, hb, inferInstance, hfin, finite_support_of_bounds P a b,
      ⟨P, a, b, ha, hb, hfin, hproj, ⟨Iso.refl _⟩⟩⟩
  obtain ⟨I, i, hi, hI⟩ := CochainComplex.exists_quasiIso_isKInjective
    (DerivedCategory.Q.objPreimage L)
  let eI : DerivedCategory.Q.obj I ≅ L :=
    (asIso (DerivedCategory.Q.map i)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso L
  exact ⟨(p, ⟨I, hI⟩),
    ⟨Iso.prod (ObjectProperty.isoMk (DCAG.Perfect.IsPerfect (R := R)) eP).op eI⟩⟩

/-- An isomorphism of functors on the image of an essentially surjective functor extends to all
objects. -/
private def extendNatIso {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (J : C ⥤ D) [J.EssSurj] (F G : D ⥤ E)
    (e : ∀ Y, F.obj (J.obj Y) ≅ G.obj (J.obj Y))
    (he : ∀ {Y Z} (f : J.obj Y ⟶ J.obj Z), F.map f ≫ (e Z).hom = (e Y).hom ≫ G.map f) :
    F ≅ G :=
  NatIso.ofComponents (fun Y ↦ F.mapIso (J.objObjPreimageIso Y).symm ≪≫
    e (J.objPreimage Y) ≪≫ G.mapIso (J.objObjPreimageIso Y)) (by
      intro Y Z f
      have h := he ((J.objObjPreimageIso Y).hom ≫ f ≫ (J.objObjPreimageIso Z).inv)
      apply (cancel_epi (F.map (J.objObjPreimageIso Y).hom)).mp
      dsimp
      simp only [Category.assoc, ← F.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
      rw [reassoc_of% h]
      simp only [← G.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- The isomorphism `affineModelIso` is natural for all morphisms in the derived category between
the chosen pairs. -/
private lemma affineModelIso_naturality_models (R : CommRingCat.{u})
    {A B : affineModels R}
    (f : (affineModelsFunctor R).obj A ⟶ (affineModelsFunctor R).obj B) :
    (perfectPairInclusion R ⋙ affineSheafDerivedHom R).map f ≫
        (affineModelIso R B.1.complex B.2.val B.1.bound B.1.bdd).hom =
      (affineModelIso R A.1.complex A.2.val A.1.bound A.1.bdd).hom ≫
        (perfectPairInclusion R ⋙ affineModuleDerivedHom R).map f := by
  have := B.2.property
  have := CochainComplex.isKProjective_of_projective B.1.complex B.1.bound
  obtain ⟨k, hk⟩ := CochainComplex.IsKProjective.Q_map_surjective B.1.complex A.1.complex
    f.1.unop.hom
  obtain ⟨g, hg⟩ := DerivedCategory.Q_map_surjective_of_isKInjective A.2.val B.2.val f.2
  have h := affineModelIso_naturality R A.1.complex B.1.complex A.2.val B.2.val
    A.1.bound B.1.bound A.1.bdd B.1.bdd k g
  have hm : (((DerivedCategory.Q.map k).op, DerivedCategory.Q.map g) :
        (op (DerivedCategory.Q.obj A.1.complex), DerivedCategory.Q.obj A.2.val) ⟶
          (op (DerivedCategory.Q.obj B.1.complex), DerivedCategory.Q.obj B.2.val)) =
      (f.1.unop.hom.op, f.2) := by rw [hk, hg]
  exact naturality_of_hom_eq (affineSheafDerivedHom R) (affineModuleDerivedHom R) hm _ _ h

/-- The isomorphism `Rℋom(K̃, L̃) ≅ RHom_R(K, L)~` of functors of pairs `(K, L)` with `K` perfect.
-/
private def affinePerfectComparison (R : CommRingCat.{u}) :
    perfectPairInclusion R ⋙ affineSheafDerivedHom R ≅
      perfectPairInclusion R ⋙ affineModuleDerivedHom R :=
  have := affineModelsFunctor_essSurj R
  extendNatIso (affineModelsFunctor R) _ _
    (fun A ↦ affineModelIso R A.1.complex A.2.val A.1.bound A.1.bdd)
    (fun {_ _} f ↦ affineModelIso_naturality_models R f)

/-! ### The isomorphism -/

/-- Let `K` and `L` be objects of `D(R)` and `K` perfect. Then `Rℋom(K̃, L̃) ≅ RHom_R(K, L)~`. -/
@[stacks 0A6H "part (3)(b)", no_expose]
def affinePerfectDerivedSheafHomIso (R : CommRingCat.{u})
    (K L : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.Perfect.IsPerfect K) :
    ((DCAG.SheafOfModules.derivedSheafHom (Spec R).sheaf).obj
        (op ((tildeDer R).obj K))).obj ((tildeDer R).obj L) ≅
      (tildeDer R).obj
        ((DCAG.DerivedHom.derivedHomAdjunction (R := R)).hom.obj (op K, L)) :=
  (affinePerfectComparison R).app (op ⟨K, hK⟩, L)

end AlgebraicGeometry

end
