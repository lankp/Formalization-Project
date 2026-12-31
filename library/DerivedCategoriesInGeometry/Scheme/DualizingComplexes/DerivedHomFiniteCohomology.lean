/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomFiniteCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.Localization.IndexCategory
public import Preliminaries.DerivedCategories.Localization.Resolutions
public import Preliminaries.MoreOnAlgebra.KFlat.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.Homology.InjectiveDimension
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent

/-!
# Finite cohomology of derived Hom

Let `A` be a Noetherian ring and `K`, `L` objects of `D(A)` with finite cohomology modules. If `L`
has finite injective dimension, then the cohomology modules of `RHom(K, L)` are finite.

## Main results

* `Dualizing.finite_homology_homComplexR`: the statement for the Hom complex into a bounded
  K-injective complex.
* `Dualizing.derivedHom_finiteCohomology`: the statement in the derived category.

## References

* [Stacks Project, Tag 0G4H](https://stacks.math.columbia.edu/tag/0G4H)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex CochainComplex.HomComplex

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

/-! ### Finite modules -/

section ModuleFiniteness

universe u

variable {R : Type u} [CommRing R]

/-- A submodule of a finite module over a Noetherian ring is finite. -/
private theorem finite_of_mono {M N : ModuleCat.{u} R} [IsNoetherianRing R] (f : M ⟶ N) [Mono f]
    (hN : Module.Finite R N) : Module.Finite R M :=
  Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).1 ‹Mono f›)

/-- A quotient of a finite module is finite. -/
private theorem finite_of_epi {M N : ModuleCat.{u} R} (f : M ⟶ N) [Epi f]
    (hM : Module.Finite R M) : Module.Finite R N :=
  Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).1 ‹Epi f›)

/-- Over a Noetherian ring the cohomology of a complex is finite in a degree in which the complex is
finite. -/
private theorem finite_homology_of_finite_X [IsNoetherianRing R]
    (C : CochainComplex (ModuleCat.{u} R) ℤ) (j : ℤ) (h : Module.Finite R (C.X j)) :
    Module.Finite R (C.homology j) :=
  finite_of_epi (C.homologyπ j) (finite_of_mono (C.iCycles j) h)

end ModuleFiniteness

/-! ### Finiteness of the Hom complex -/

section CochainFiniteness

universe u

variable {R : Type u} [CommRing R]

/-- A cochain into a complex concentrated in degrees `[a, b]` is determined by its components into
these degrees. -/
private theorem cochain_injective_restrict (P G : CochainComplex (ModuleCat.{u} R) ℤ) (a b j : ℤ)
    (hGa : G.IsStrictlyGE a) (hGb : G.IsStrictlyLE b)
    (z z' : Cochain P G j)
    (h : ∀ q ∈ Finset.Icc a b, z.v (q - j) q (by lia) = z'.v (q - j) q (by lia)) :
    z = z' := by
  apply Cochain.ext
  intro p q hpq
  by_cases hq : q ∈ Finset.Icc a b
  · obtain rfl : p = q - j := by lia
    exact h q hq
  · simp only [Finset.mem_Icc, not_and, not_le] at hq
    rcases lt_or_ge q a with hq' | hq'
    · exact (G.isZero_of_isStrictlyGE a q hq').eq_of_tgt _ _
    · exact (G.isZero_of_isStrictlyLE b q (hq hq')).eq_of_tgt _ _

/-- The Hom complex from a complex of finite free modules into a complex of finite modules
concentrated in degrees `[a, b]` has finite terms. -/
private theorem finite_cochain [IsNoetherianRing R]
    (P G : CochainComplex (ModuleCat.{u} R) ℤ) (a b j : ℤ)
    (hGa : G.IsStrictlyGE a) (hGb : G.IsStrictlyLE b)
    (hP : ∀ p : ℤ, Module.Finite R (P.X p) ∧ Module.Free R (P.X p))
    (hG : ∀ q : ℤ, Module.Finite R (G.X q)) :
    Module.Finite R (Cochain P G j) := by
  classical
  let T : Type u := ∀ q : (Finset.Icc a b : Finset ℤ), (P.X ((q : ℤ) - j) ⟶ G.X (q : ℤ))
  have hT : Module.Finite R T := by
    refine Module.Finite.pi (h := fun q ↦ ?_)
    have := (hP ((q : ℤ) - j)).1
    have := (hP ((q : ℤ) - j)).2
    have := hG (q : ℤ)
    have : Module.Finite R (↑(P.X ((q : ℤ) - j)) →ₗ[R] ↑(G.X (q : ℤ))) :=
      Module.Finite.linearMap R R _ _
    exact Module.Finite.equiv (ModuleCat.homLinearEquiv (S := R)).symm
  let f : Cochain P G j →ₗ[R] T :=
    { toFun z := fun q ↦ z.v ((q : ℤ) - j) (q : ℤ) (by lia)
      map_add' z z' := rfl
      map_smul' r z := rfl }
  have hf : Function.Injective f := fun z z' hz ↦
    cochain_injective_restrict P G a b j hGa hGb z z' fun q hq ↦ congrFun hz ⟨q, hq⟩
  have : IsNoetherian R (Cochain P G j) := isNoetherian_of_injective f hf
  exact Module.IsNoetherian.finite R _

end CochainFiniteness

/-! ### Precomposition with a morphism -/

section Precomp

universe u

variable {R : Type u} [CommRing R]

/-- Let `Y ⟶ F` be an isomorphism in the degrees below `n` and `G` zero above `b`. Then
`Hom(F, G) ⟶ Hom(Y, G)` is bijective in the degrees `j` with `b < n + j`. -/
private theorem bijective_precomp_f (Y F G : CochainComplex (ModuleCat.{u} R) ℤ) (ι : Y ⟶ F)
    (n b j : ℤ) (hG : G.IsStrictlyLE b) (hnj : b < n + j)
    (hiso : ∀ p : ℤ, p < n → IsIso (ι.f p)) :
    Function.Bijective ((DCAG.HomComplex.TensorHomMap.precomp R Y F G ι).f j).hom := by
  have hvanish : ∀ p q : ℤ, p + j = q → n ≤ p → Limits.IsZero (G.X q) := fun p q _ hp ↦
    G.isZero_of_isStrictlyLE b q (by lia)
  have hcomp : ∀ (z : Cochain F G j) (p q : ℤ) (hpq : p + j = q),
      (((DCAG.HomComplex.TensorHomMap.precomp R Y F G ι).f j).hom z).v p q hpq = ι.f p ≫ z.v p q
        hpq := by
    intro z p q hpq
    rw [DCAG.HomComplex.TensorHomMap.precomp_f_apply, Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v]
  classical
  constructor
  · intro z z' hz
    apply Cochain.ext
    intro p q hpq
    have hv : ι.f p ≫ z.v p q hpq = ι.f p ≫ z'.v p q hpq := by
      rw [← hcomp z p q hpq, ← hcomp z' p q hpq, hz]
    rcases lt_or_ge p n with hp | hp
    · have := hiso p hp
      exact (cancel_epi (ι.f p)).1 hv
    · exact (hvanish p q hpq hp).eq_of_tgt _ _
  · intro w
    refine ⟨Cochain.mk fun p q hpq ↦
      if hp : p < n then (@inv _ _ _ _ (ι.f p) (hiso p hp)) ≫ w.v p q hpq else 0, ?_⟩
    apply Cochain.ext
    intro p q hpq
    rw [hcomp, Cochain.mk_v]
    split_ifs with hp
    · have := hiso p hp
      rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    · rw [Limits.comp_zero]
      exact ((hvanish p q hpq (by lia)).eq_of_tgt _ _).symm

end Precomp

/-! ### Cohomology in the derived category -/

section DerivedHomology

universe w

variable {R : Type w} [CommRing R]

/-- The cohomology of a complex is the cohomology of its image in the derived category. -/
private def homologyQObjIso (X : CochainComplex (ModuleCat.{w} R) ℤ) (p : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{w} R) p).obj (DerivedCategory.Q.obj X) ≅
      X.homology p :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{w} R) p).app X

/-- If the cohomology of a complex is finite, then so is that of its image in the derived category.
-/
private theorem finite_homologyFunctor_Q_obj (X : CochainComplex (ModuleCat.{w} R) ℤ) (p : ℤ)
    (h : Module.Finite R (X.homology p)) :
    Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{w} R) p).obj
      (DerivedCategory.Q.obj X)) :=
  Module.Finite.equiv (homologyQObjIso X p).toLinearEquiv.symm

/-- If the cohomology of the image of a complex in the derived category is finite, then so is that
of the complex. -/
private theorem finite_homology_of_finite_homologyFunctor (X : CochainComplex (ModuleCat.{w} R) ℤ)
    (p : ℤ) (h : Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{w} R) p).obj
      (DerivedCategory.Q.obj X))) :
    Module.Finite R (X.homology p) :=
  Module.Finite.equiv (homologyQObjIso X p).toLinearEquiv

/-- If a morphism is an isomorphism on cohomology and the cohomology of its target is finite, then
so is that of its source. -/
private theorem finite_homology_of_isIso_homologyMap {X Y : CochainComplex (ModuleCat.{w} R) ℤ}
    (φ : X ⟶ Y) (i : ℤ) [IsIso (HomologicalComplex.homologyMap φ i)]
    (h : Module.Finite R (Y.homology i)) : Module.Finite R (X.homology i) :=
  Module.Finite.equiv (asIso (HomologicalComplex.homologyMap φ i)).toLinearEquiv.symm

end DerivedHomology

/-! ### Complexes with finite terms -/

section Models

universe w

variable {R : Type w} [CommRing R] [IsNoetherianRing R]

open DCAG.PseudoCoherence

/-- Over a Noetherian ring a complex that is bounded above and has finite cohomology is
quasi-isomorphic to a bounded-above complex of finite free modules. -/
private theorem exists_finiteFree_model (X : CochainComplex (ModuleCat.{w} R) ℤ) (n : ℤ)
    (hXn : X.IsStrictlyLE n) (hX : ∀ p : ℤ, Module.Finite R (X.homology p)) :
    ∃ P : CochainComplex (ModuleCat.{w} R) ℤ, IsBoundedAboveFiniteFree P ∧
      Nonempty (DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj X) := by
  refine (pseudoCoherent_iff_boundedAbove_finite_homology
    (DerivedCategory.Q.obj X) 0 R).2.1.2 ⟨⟨n, fun p hp ↦ ?_⟩, fun p ↦ ?_⟩
  · exact DerivedCategory.isZero_of_isLE _ n p hp
  · exact finite_homologyFunctor_Q_obj X p (hX p)

/-- Over a Noetherian ring a complex concentrated in degrees `[a, b]` with finite cohomology is
quasi-isomorphic to a bounded complex of finite modules that is zero below `a`. -/
private theorem exists_finiteTerms_model (J : CochainComplex (ModuleCat.{w} R) ℤ) (a b : ℤ)
    (hJa : J.IsStrictlyGE a) (hJb : J.IsStrictlyLE b)
    (hJ : ∀ p : ℤ, Module.Finite R (J.homology p)) :
    ∃ (J' : CochainComplex (ModuleCat.{w} R) ℤ) (c : ℤ), J'.IsStrictlyGE a ∧ J'.IsStrictlyLE c ∧
      (∀ q : ℤ, Module.Finite R (J'.X q)) ∧
      Nonempty (DerivedCategory.Q.obj J' ≅ DerivedCategory.Q.obj J) := by
  obtain ⟨E, hE, ⟨eE⟩⟩ := exists_finiteFree_model J b hJb hJ
  obtain ⟨c, hc⟩ := hE.upperBound
  have hEGE : E.IsGE a := by
    rw [CochainComplex.isGE_iff]
    intro p hp
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    refine Limits.IsZero.of_iso ?_ (homologyQObjIso E p).symm
    exact Limits.IsZero.of_iso (DerivedCategory.isZero_of_isGE (DerivedCategory.Q.obj J) a p hp)
      ((DerivedCategory.homologyFunctor (ModuleCat.{w} R) p).mapIso eE)
  have := hEGE
  have hepi : ∀ q : ℤ, Epi ((E.πTruncGE a).f q) := fun q ↦ by
    change Epi ((HomologicalComplex.πTruncGE E (ComplexShape.embeddingUpIntGE a)).f q)
    infer_instance
  have hisoπ : IsIso (DerivedCategory.Q.map (E.πTruncGE a)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{w} R) (E.πTruncGE a)).mpr inferInstance
  refine ⟨E.truncGE a, c, inferInstance, ?_, fun q ↦ ?_,
    ⟨(asIso (DerivedCategory.Q.map (E.πTruncGE a))).symm ≪≫ eE⟩⟩
  · rw [CochainComplex.isStrictlyLE_iff]
    intro q hq
    have := hepi q
    rw [Limits.IsZero.iff_id_eq_zero, ← cancel_epi ((E.πTruncGE a).f q), Category.comp_id,
      Limits.comp_zero]
    exact (E.isZero_of_isStrictlyLE c q hq).eq_of_src _ _
  · have := hepi q
    exact finite_of_epi ((E.πTruncGE a).f q) (hE.finiteFree q).1

end Models

section Core

universe w

variable {R : Type w} [CommRing R] [IsNoetherianRing R]

open DCAG.DerivedHom DCAG.PseudoCoherence

omit [IsNoetherianRing R] in
/-- The canonical truncation of a complex with finite cohomology has finite cohomology. -/
private theorem finite_homology_truncLE (F : CochainComplex (ModuleCat.{w} R) ℤ) (n : ℤ)
    (hF : ∀ p : ℤ, Module.Finite R (F.homology p)) (p : ℤ) :
    Module.Finite R ((F.truncLE n).homology p) := by
  rcases le_or_gt p n with hp | hp
  · have : IsIso (HomologicalComplex.homologyMap (F.ιTruncLE n) p) :=
      (quasiIsoAt_iff_isIso_homologyMap _ p).1 (CochainComplex.quasiIsoAt_ιTruncLE F n p hp)
    exact finite_homology_of_isIso_homologyMap (F.ιTruncLE n) p (hF p)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (CochainComplex.isZero_of_isLE (F.truncLE n) n p hp)
    infer_instance

omit [IsNoetherianRing R] in
/-- Let `J` be zero above `b` and `b < n + i - 1`. If the cohomology of `Hom(τ_{≤ n} F, J)` in
degree `i` is finite, then so is that of `Hom(F, J)`. -/
private theorem finite_homology_homComplexR_of_truncLE
    (F J : CochainComplex (ModuleCat.{w} R) ℤ) (n b i : ℤ) (hJb : J.IsStrictlyLE b)
    (hbn : b < n + i - 1)
    (h : Module.Finite R ((CochainComplex.HomComplexR R (F.truncLE n) J).homology i)) :
    Module.Finite R ((CochainComplex.HomComplexR R F J).homology i) := by
  have hφ : ∀ j : ℤ, i - 1 ≤ j →
      IsIso ((DCAG.HomComplex.TensorHomMap.precomp R (F.truncLE n) F J (F.ιTruncLE n)).f j) := by
    intro j hj
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_precomp_f _ F J _ n b j hJb (by lia) fun p hp ↦ F.isIso_ιTruncLE_f_of_lt n p hp
  have : IsIso (HomologicalComplex.homologyMap
      (DCAG.HomComplex.TensorHomMap.precomp R (F.truncLE n) F J (F.ιTruncLE n)) i) :=
    CochainComplex.isIso_homologyMap_of_isIso_f _ i (hφ _ (by lia)) (hφ _ (by lia)) (hφ _ (by lia))
  exact finite_homology_of_isIso_homologyMap
    (DCAG.HomComplex.TensorHomMap.precomp R (F.truncLE n) F J (F.ιTruncLE n)) i h

/-- Over a Noetherian ring let `F` be a complex with finite cohomology and `J` a K-injective complex
concentrated in degrees `[a, b]` with finite cohomology. Then the complex `Hom(F, J)` has finite
cohomology. -/
theorem finite_homology_homComplexR
    (F J : CochainComplex (ModuleCat.{w} R) ℤ) (a b : ℤ)
    (hJa : J.IsStrictlyGE a) (hJb : J.IsStrictlyLE b) (hJK : J.IsKInjective)
    (hF : ∀ p : ℤ, Module.Finite R (F.homology p))
    (hJ : ∀ p : ℤ, Module.Finite R (J.homology p))
    (i : ℤ) :
    Module.Finite R ((CochainComplex.HomComplexR R F J).homology i) := by
  refine finite_homology_homComplexR_of_truncLE F J (b - i + 2) b i hJb (by lia) ?_
  obtain ⟨P, hP, ⟨eP⟩⟩ := exists_finiteFree_model (F.truncLE (b - i + 2)) (b - i + 2)
    inferInstance (finite_homology_truncLE F _ hF)
  obtain ⟨c, hc⟩ := hP.upperBound
  have hProj : ∀ p : ℤ, Projective (P.X p) := fun p ↦ by
    have := (hP.finiteFree p).2
    infer_instance
  obtain ⟨J', c', hJ'a, hJ'c, hJ'fin, ⟨eJ'⟩⟩ := exists_finiteTerms_model J a b hJa hJb hJ
  have key : DerivedCategory.Q.obj (CochainComplex.HomComplexR R (F.truncLE (b - i + 2)) J) ≅
      DerivedCategory.Q.obj (CochainComplex.HomComplexR R P J') :=
    ((derivedHomAdjunction (R := R)).homIso (F.truncLE (b - i + 2)) J).symm ≪≫
      (derivedHomAdjunction (R := R)).hom.mapIso (Iso.prod eP.op eJ'.symm) ≪≫
      (projectiveHomComparison (R := R)).iso P J' c
  have hfin : Module.Finite R ((CochainComplex.HomComplexR R P J').homology i) :=
    finite_homology_of_finite_X _ i (finite_cochain P J' a c' i hJ'a hJ'c hP.finiteFree hJ'fin)
  have := finite_homologyFunctor_Q_obj _ i hfin
  exact finite_homology_of_finite_homologyFunctor _ i (Module.Finite.equiv
    (((DerivedCategory.homologyFunctor (ModuleCat.{w} R) i).mapIso key).toLinearEquiv).symm)

end Core

/-! ### Modules over `ULift A` -/

section ScalarFiniteness

universe u v

open DCAG.DerivedHom

variable (A : Type u) [CommRing A]

/-- The equivalence between complexes of modules over `ULift A` and over `A`. It is reducible so
that the lemmas on `Functor.mapHomologicalComplex` apply. -/
abbrev scalarComplexEquivalence :
    CochainComplex (ModuleCat.{max u v} (ULift.{v} A)) ℤ ≌
      CochainComplex (ModuleCat.{max u v} A) ℤ :=
  (uliftModuleEquivalence.{u, max u v, v} A).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The equivalences between modules over `ULift A` and over `A` on complexes and on derived
categories commute with localization. -/
def scalarFactors (F : CochainComplex (ModuleCat.{max u v} (ULift.{v} A)) ℤ) :
    (derivedScalarEquivalence.{u, v} A).functor.obj (DerivedCategory.Q.obj F) ≅
      DerivedCategory.Q.obj ((scalarComplexEquivalence.{u, v} A).functor.obj F) :=
  (uliftModuleEquivalence.{u, max u v, v} A).functor.mapDerivedCategoryFactors.app F

/-- A functor that preserves zero morphisms sends a complex that is zero below `n` to such a
complex. -/
theorem isStrictlyGE_mapHomologicalComplex {C : Type*} {D : Type*} [Category C] [Category D]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] (Φ : C ⥤ D)
    [Φ.PreservesZeroMorphisms] (K : CochainComplex C ℤ) (n : ℤ) (hK : K.IsStrictlyGE n) :
    CochainComplex.IsStrictlyGE ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n :=
  HomologicalComplex.map_isStrictlySupported _ _ _

/-- A functor that preserves zero morphisms sends a complex that is zero above `n` to such a
complex. -/
theorem isStrictlyLE_mapHomologicalComplex {C : Type*} {D : Type*} [Category C] [Category D]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] (Φ : C ⥤ D)
    [Φ.PreservesZeroMorphisms] (K : CochainComplex C ℤ) (n : ℤ) (hK : K.IsStrictlyLE n) :
    CochainComplex.IsStrictlyLE ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n :=
  HomologicalComplex.map_isStrictlySupported _ _ _

/-- An object of `D(A)` of injective amplitude in `[a, b]` is the image of a K-injective complex of
`ULift A`-modules concentrated in degrees `[a, b]`. -/
theorem exists_scalarModel_isKInjective
    (X : DerivedCategory (ModuleCat.{max u v} A)) (a b : ℤ)
    (hX : DCAG.InjectiveDimension.HasInjectiveAmplitude X a b) :
    ∃ J : CochainComplex (ModuleCat.{max u v} (ULift.{v} A)) ℤ,
      J.IsStrictlyGE a ∧ J.IsStrictlyLE b ∧ J.IsKInjective ∧
      Nonempty (X ≅ (derivedScalarEquivalence.{u, v} A).functor.obj
        (DerivedCategory.Q.obj J)) := by
  obtain ⟨I, hIa, hIb, hIinj, ⟨iI⟩⟩ := hX
  have hGE : CochainComplex.IsStrictlyGE
      ((scalarComplexEquivalence.{u, v} A).inverse.obj I) a :=
    isStrictlyGE_mapHomologicalComplex
      (uliftModuleEquivalence.{u, max u v, v} A).inverse I a hIa
  refine ⟨(scalarComplexEquivalence.{u, v} A).inverse.obj I, hGE,
    isStrictlyLE_mapHomologicalComplex
      (uliftModuleEquivalence.{u, max u v, v} A).inverse I b hIb, ?_,
    ⟨iI ≪≫ ?_⟩⟩
  · have hinj : ∀ i : ℤ,
        Injective (((scalarComplexEquivalence.{u, v} A).inverse.obj I).X i) := fun i ↦
      ((uliftModuleEquivalence.{u, max u v, v} A).symm.map_injective_iff (I.X i)).2 (hIinj i)
    have := hinj
    exact CochainComplex.isKInjective_of_injective
      ((scalarComplexEquivalence.{u, v} A).inverse.obj I) a
  · exact (DerivedCategory.Q.mapIso ((scalarComplexEquivalence.{u, v} A).counitIso.app I)).symm ≪≫
      (scalarFactors.{u, v} A ((scalarComplexEquivalence.{u, v} A).inverse.obj I)).symm

/-- A finite module over `ULift A` is finite over `A`. -/
private theorem finite_restrictScalars (M : ModuleCat.{max u v} (ULift.{v} A))
    (h : Module.Finite (ULift.{v} A) M) :
    Module.Finite A ((uliftModuleEquivalence.{u, max u v, v} A).functor.obj M) :=
  Module.Finite.of_surjective
    (show M →ₛₗ[(ULift.ringEquiv : ULift.{v} A ≃+* A).toRingHom]
        ((uliftModuleEquivalence.{u, max u v, v} A).functor.obj M) from
      { toFun := id
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }) Function.surjective_id

/-- A module over `ULift A` that is finite over `A` is finite. -/
private theorem finite_of_finite_restrictScalars (M : ModuleCat.{max u v} (ULift.{v} A))
    (h : Module.Finite A ((uliftModuleEquivalence.{u, max u v, v} A).functor.obj M)) :
    Module.Finite (ULift.{v} A) M :=
  Module.Finite.of_surjective
    (show ((uliftModuleEquivalence.{u, max u v, v} A).functor.obj M) →ₛₗ[(ULift.ringEquiv :
        ULift.{v} A ≃+* A).symm.toRingHom] M from
      { toFun := id
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }) Function.surjective_id

/-- Cohomology commutes with the equivalence between `D(ULift A)` and `D(A)`. -/
private def scalarHomologyIso (X : DerivedCategory (ModuleCat.{max u v} (ULift.{v} A))) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj
        ((derivedScalarEquivalence.{u, v} A).functor.obj X) ≅
      (uliftModuleEquivalence.{u, max u v, v} A).functor.obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (ULift.{v} A)) i).obj X) :=
  (DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso
    (uliftModuleEquivalence.{u, max u v, v} A).functor i).app X

/-- Every object of `D(A)` is the image of a complex of `ULift A`-modules. -/
private theorem exists_scalarModel (X : DerivedCategory (ModuleCat.{max u v} A)) :
    ∃ F : CochainComplex (ModuleCat.{max u v} (ULift.{v} A)) ℤ,
      Nonempty (X ≅ (derivedScalarEquivalence.{u, v} A).functor.obj
        (DerivedCategory.Q.obj F)) := by
  refine ⟨(scalarComplexEquivalence.{u, v} A).inverse.obj (DerivedCategory.Q.objPreimage X),
    ⟨(DerivedCategory.Q.objObjPreimageIso X).symm ≪≫ ?_⟩⟩
  exact (DerivedCategory.Q.mapIso ((scalarComplexEquivalence.{u, v} A).counitIso.app
      (DerivedCategory.Q.objPreimage X))).symm ≪≫
    (scalarFactors.{u, v} A ((scalarComplexEquivalence.{u, v} A).inverse.obj
      (DerivedCategory.Q.objPreimage X))).symm

/-- If an object of `D(A)` has finite cohomology, then so has every complex of `ULift A`-modules
that represents it. -/
private theorem finite_homology_scalarModel
    (X : DerivedCategory (ModuleCat.{max u v} A))
    (F : CochainComplex (ModuleCat.{max u v} (ULift.{v} A)) ℤ)
    (e : X ≅ (derivedScalarEquivalence.{u, v} A).functor.obj (DerivedCategory.Q.obj F))
    (hX : ∀ i : ℤ, Module.Finite A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).obj X))
    (i : ℤ) : Module.Finite (ULift.{v} A) (F.homology i) := by
  refine finite_homology_of_finite_homologyFunctor F i
    (finite_of_finite_restrictScalars A _ ?_)
  have := hX i
  exact Module.Finite.equiv
    (((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).mapIso e ≪≫
      scalarHomologyIso.{u, v} A (DerivedCategory.Q.obj F) i).toLinearEquiv)

end ScalarFiniteness

/-! ### The derived category -/

section Main

universe u v

open DCAG.DerivedHom

/-- Let `A` be a Noetherian ring and `K`, `L` objects of `D(A)` with finite cohomology modules. If
`L` has finite injective dimension, then the cohomology modules of `RHom(K, L)` are finite. -/
@[stacks 0G4H, sga "5 I App.7.3" "affine case"]
theorem derivedHom_finiteCohomology
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K L : DerivedCategory (ModuleCat.{max u v} A))
    (hK : DerivedCategoryB.derivedCategoryB
      (fun M : ModuleCat.{max u v} A ↦ Module.Finite A M) K)
    (hL : DerivedCategoryB.derivedCategoryB
      (fun M : ModuleCat.{max u v} A ↦ Module.Finite A M) L)
    (hLinj : DCAG.InjectiveDimension.HasFiniteInjectiveDimension L) :
    DerivedCategoryB.derivedCategoryB
      (fun M : ModuleCat.{max u v} A ↦ Module.Finite A M)
      ((derivedHomAdjunctionOverRing A).hom.obj (.op K, L)) := by
  obtain ⟨a, b, hamp⟩ := hLinj
  obtain ⟨J, hJa, hJb, hJK, ⟨iJ⟩⟩ := exists_scalarModel_isKInjective.{u, v} A L a b hamp
  obtain ⟨F, ⟨iF⟩⟩ := exists_scalarModel.{u, v} A K
  have key : (derivedHomAdjunctionOverRing A).hom.obj (.op K, L) ≅
      (derivedScalarEquivalence.{u, v} A).functor.obj
        (DerivedCategory.Q.obj (CochainComplex.HomComplexR (ULift.{v} A) F J)) :=
    (derivedHomAdjunctionOverRing A).hom.mapIso (Iso.prod iF.symm.op iJ) ≪≫
      derivedHomModelIso.{u, v} A F J
  intro i
  have hfinB := finite_homologyFunctor_Q_obj (CochainComplex.HomComplexR (ULift.{v} A) F J) i
    (finite_homology_homComplexR F J a b hJa hJb hJK
      (finite_homology_scalarModel.{u, v} A K F iF hK)
      (finite_homology_scalarModel.{u, v} A L J iJ hL) i)
  have hfinA := finite_restrictScalars A _ hfinB
  exact Module.Finite.equiv
    (((DerivedCategory.homologyFunctor (ModuleCat.{max u v} A) i).mapIso key ≪≫
      scalarHomologyIso.{u, v} A
        (DerivedCategory.Q.obj (CochainComplex.HomComplexR (ULift.{v} A) F J))
          i).toLinearEquiv).symm

end Main

end Dualizing

end
