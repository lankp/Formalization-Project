/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Resolution/NatIntBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Extend
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend

/-!
# Injective resolutions indexed by `ℕ` and by `ℤ`

An injective resolution `CategoryTheory.InjectiveResolution X` of an object `X` is a cochain complex
indexed by `ℕ`; an injective resolution `CochainComplex.InjectiveResolution K` of a complex `K` is
indexed by `ℤ`. Extension by zero and restriction to `ℕ` compare the two for `K = X[0]`. Statements
on K-injective complexes and on adapted classes of objects follow for complexes indexed by `ℕ`.

## Main definitions

* `CategoryTheory.InjectiveResolution.toCochainComplexResolution`: an injective resolution of `X` as
  an injective resolution of `X[0]`.
* `CochainComplex.InjectiveResolution.toNatResolution`: an injective resolution of `X[0]` that
  vanishes in negative degrees as an injective resolution of `X`.
* `CategoryTheory.InjectiveResolution.isoRightDerivedObjOfQuasiIso`: `(F.rightDerived n).obj X` is
  the cohomology of `F` applied to a resolution of `X` by objects adapted to `F`.

## Main results

* `CochainComplex.exists_desc_of_quasiIso`, `CochainComplex.nonempty_homotopy_of_precomp_quasiIso`:
  a morphism from `Z[0]` to a complex of injective objects extends along a quasi-isomorphism
  `Z[0] ⟶ K`, uniquely up to homotopy.
* `CategoryTheory.Functor.RightAcyclicCriterion.map_quasiIso_nat`: an additive functor maps a
  quasi-isomorphism between complexes with adapted terms to a quasi-isomorphism.
* `CategoryTheory.InjectiveResolution.exactAt_mapHomologicalComplex_cochainComplex`: the image of an
  injective resolution of a right acyclic object is exact in nonzero degrees.

## References

* [Stacks Project, Tag 013I](https://stacks.math.columbia.edu/tag/013I)
* [Stacks Project, Tag 013P](https://stacks.math.columbia.edu/tag/013P)
* [Stacks Project, Tag 013S](https://stacks.math.columbia.edu/tag/013S)
* [Stacks Project, Tag 05T8](https://stacks.math.columbia.edu/tag/05T8)
-/

@[expose] public noncomputable section

universe v v' u u'

open CategoryTheory Category Limits ZeroObject HomologicalComplex

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- A lift along an embedding of complex shapes is an isomorphism if the lifted morphism is an
isomorphism in each degree and the source vanishes outside the image of the embedding. -/
lemma isIso_liftExtend {K : HomologicalComplex C c'} {L : HomologicalComplex C c}
    (e : c.Embedding c') [e.IsRelIff] (φ : K.restriction e ⟶ L) (hφ : e.HasLift φ)
    [∀ i, IsIso (φ.f i)] (h : ∀ i', (∀ i, e.f i ≠ i') → IsZero (K.X i')) :
    IsIso (e.liftExtend φ hφ) := by
  have h' : ∀ i', IsIso ((e.liftExtend φ hφ).f i') := fun i' ↦ by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, rfl⟩ := hi'
      rw [e.isIso_liftExtend_f_iff φ hφ rfl]
      infer_instance
    · have h₁ := h i' (by simpa using hi')
      have h₂ := HomologicalComplex.isZero_extend_X L e i' (by simpa using hi')
      exact ⟨⟨0, h₁.eq_of_src _ _, h₂.eq_of_src _ _⟩⟩
  exact HomologicalComplex.Hom.isIso_of_components _

end ComplexShape.Embedding

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- For a cochain complex `K` that vanishes in negative degrees, the canonical morphism from `K` to
the extension by zero of its restriction to `ℕ`. -/
def toExtendRestrictionUpNat (K : CochainComplex C ℤ) [K.IsStrictlyGE 0] :
    K ⟶ (K.restriction ComplexShape.embeddingUpNat).extend ComplexShape.embeddingUpNat :=
  ComplexShape.embeddingUpNat.liftExtend (𝟙 (K.restriction ComplexShape.embeddingUpNat))
    (fun j hj i' hi' ↦ by
      have hneg : i' < 0 := by
        by_contra h
        obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h)
        exact hj.notMem hi' k (by simp)
      exact (K.isZero_of_isStrictlyGE 0 i' hneg).eq_of_src _ _)

/-- For a cochain complex vanishing in the negative degrees, the canonical morphism to the
extension of its restriction along `ComplexShape.embeddingUpNat` is an isomorphism. -/
instance (K : CochainComplex C ℤ) [K.IsStrictlyGE 0] : IsIso K.toExtendRestrictionUpNat :=
  ComplexShape.Embedding.isIso_liftExtend _ _ _ (fun i' hi' ↦
    K.isZero_of_isStrictlyGE 0 i' (by
      by_contra h
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h)
      exact hi' k (by simp)))

/-- A cochain complex that vanishes in negative degrees is isomorphic to the extension by zero of
its restriction to `ℕ`. -/
def extendRestrictionUpNatIso (K : CochainComplex C ℤ) [K.IsStrictlyGE 0] :
    K ≅ (K.restriction ComplexShape.embeddingUpNat).extend ComplexShape.embeddingUpNat :=
  asIso K.toExtendRestrictionUpNat

end CochainComplex

section Bridge

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- An injective resolution of an object `X`, extended by zero to negative degrees, as an injective
resolution of the complex `X[0]`. -/
@[stacks 013I "from resolutions of objects to resolutions of complexes"]
def toCochainComplexResolution (R : InjectiveResolution X) :
    CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor C 0).obj X) where
  cocomplex := R.cochainComplex
  boundedBelow := ⟨0, inferInstance⟩
  ι := R.ι'

/-- The resolving complex of `R.toCochainComplexResolution` is `R.cochainComplex`. -/
@[simp]
lemma toCochainComplexResolution_cocomplex (R : InjectiveResolution X) :
    R.toCochainComplexResolution.cocomplex = R.cochainComplex := rfl

/-- The resolution map of `R.toCochainComplexResolution` is `R.ι'`. -/
@[simp]
lemma toCochainComplexResolution_ι (R : InjectiveResolution X) :
    R.toCochainComplexResolution.ι = R.ι' := rfl

/-- The resolving complex of `R.toCochainComplexResolution` vanishes in the negative degrees. -/
instance (R : InjectiveResolution X) :
    R.toCochainComplexResolution.cocomplex.IsStrictlyGE 0 := by
  rw [toCochainComplexResolution_cocomplex]
  infer_instance

end CategoryTheory.InjectiveResolution

namespace CochainComplex.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

/-- An injective resolution of the complex `X[0]` that vanishes in negative degrees, restricted to
`ℕ`, as an injective resolution of the object `X`. -/
@[stacks 013I "from resolutions of complexes to resolutions of objects"]
def toNatResolution
    (R : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor C 0).obj X))
    [R.cocomplex.IsStrictlyGE 0] : CategoryTheory.InjectiveResolution X where
  cocomplex := R.cocomplex.restriction ComplexShape.embeddingUpNat
  injective n := R.injective _
  ι := (ComplexShape.embeddingUpNat.fullyFaithfulExtendFunctor C).preimage
    ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 (by simp)).hom ≫
      R.ι ≫ R.cocomplex.extendRestrictionUpNatIso.hom)
  quasiIso := by
    rw [← HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat]
    have h : HomologicalComplex.extendMap
        ((ComplexShape.embeddingUpNat.fullyFaithfulExtendFunctor C).preimage
          ((HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 (by simp)).hom ≫
            R.ι ≫ R.cocomplex.extendRestrictionUpNatIso.hom)) ComplexShape.embeddingUpNat =
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat X 0 0 (by simp)).hom ≫
          R.ι ≫ R.cocomplex.extendRestrictionUpNatIso.hom :=
      (ComplexShape.embeddingUpNat.fullyFaithfulExtendFunctor C).map_preimage _
    rw [h, quasiIso_iff_comp_left, quasiIso_iff_comp_right]
    infer_instance

/-- The resolving complex of `toNatResolution R` is the restriction of that of `R` along
`ComplexShape.embeddingUpNat`. -/
@[simp]
lemma toNatResolution_cocomplex
    (R : CochainComplex.InjectiveResolution ((CochainComplex.singleFunctor C 0).obj X))
    [R.cocomplex.IsStrictlyGE 0] :
    (toNatResolution R).cocomplex = R.cocomplex.restriction ComplexShape.embeddingUpNat := rfl

end CochainComplex.InjectiveResolution

end Bridge

section Descent

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A quasi-isomorphism from the complex `Z[0]` to a cochain complex indexed by `ℕ` is a
monomorphism in every degree. -/
instance mono_f_of_quasiIso_single₀ {Z : C} {K : CochainComplex C ℕ}
    (ε : (single₀ C).obj Z ⟶ K) [QuasiIso ε] (n : ℕ) : Mono (ε.f n) := by
  match n with
  | 0 =>
    have h : IsIso (HomologicalComplex.homologyMap ε 0) := by
      have h' : QuasiIsoAt ε 0 := inferInstance
      rwa [quasiIsoAt_iff_isIso_homologyMap] at h'
    have h' : IsIso (HomologicalComplex.cyclesMap ε 0) := by
      have e : ((single₀ C).obj Z).isoHomologyπ₀.hom ≫
          HomologicalComplex.homologyMap ε 0 ≫ K.isoHomologyπ₀.inv =
            HomologicalComplex.cyclesMap ε 0 := by
        rw [CochainComplex.isoHomologyπ₀_inv_naturality ε, Iso.hom_inv_id_assoc]
      rw [← e]
      infer_instance
    have h₀ : ε.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 Z).hom ≫
        (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℕ) 0 Z).inv ≫
          HomologicalComplex.cyclesMap ε 0 ≫ K.iCycles 0 := by
      rw [HomologicalComplex.cyclesMap_i,
        HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles_assoc, Iso.hom_inv_id_assoc]
    rw [h₀]
    infer_instance
  | k + 1 =>
    exact (HomologicalComplex.isZero_single_obj_X _ _ Z (k + 1) (by simp)).mono _

variable {Z : C} {K L : CochainComplex C ℕ}

/-- Let `ε : Z[0] ⟶ K` be a quasi-isomorphism of cochain complexes indexed by `ℕ`, and let `L` be a
complex of injective objects. Every morphism `γ : Z[0] ⟶ L` is `ε ≫ β` for some `β : K ⟶ L`. -/
@[stacks 013P "(2), for complexes indexed by `ℕ` and a source quasi-isomorphic to `Z[0]`"]
theorem exists_desc_of_quasiIso [∀ n, Injective (L.X n)] (ε : (single₀ C).obj Z ⟶ K) [QuasiIso ε]
    (γ : (single₀ C).obj Z ⟶ L) : ∃ β : K ⟶ L, ε ≫ β = γ := by
  have hmono (n : ℤ) :
      Mono ((HomologicalComplex.extendMap ε ComplexShape.embeddingUpNat).f n) := by
    cases n with
    | ofNat k =>
      rw [HomologicalComplex.extendMap_f ε ComplexShape.embeddingUpNat (i := k) (by simp)]
      infer_instance
    | negSucc k => exact (CochainComplex.isZero_of_isStrictlyGE _ 0 _ (by lia)).mono _
  obtain ⟨β, hβ⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso
    (I := L.extend ComplexShape.embeddingUpNat)
    (HomologicalComplex.extendMap ε ComplexShape.embeddingUpNat)
    (HomologicalComplex.extendMap γ ComplexShape.embeddingUpNat)).2
  refine ⟨(ComplexShape.embeddingUpNat.fullyFaithfulExtendFunctor C).preimage β, ?_⟩
  apply (ComplexShape.embeddingUpNat.extendFunctor C).map_injective
  exact (Functor.map_comp _ _ _).trans ((congrArg (_ ≫ ·)
    ((ComplexShape.embeddingUpNat.fullyFaithfulExtendFunctor C).map_preimage β)).trans hβ)

/-- Let `ε : Z[0] ⟶ K` be a quasi-isomorphism of cochain complexes indexed by `ℕ`, and let `L` be a
complex of injective objects. Two morphisms `β₁, β₂ : K ⟶ L` with `ε ≫ β₁` homotopic to `ε ≫ β₂` are
homotopic. -/
@[stacks 013S "for complexes indexed by `ℕ` and a source quasi-isomorphic to `Z[0]`"]
theorem nonempty_homotopy_of_precomp_quasiIso [∀ n, Injective (L.X n)]
    (ε : (single₀ C).obj Z ⟶ K) [QuasiIso ε] {β₁ β₂ : K ⟶ L}
    (h : Homotopy (ε ≫ β₁) (ε ≫ β₂)) : Nonempty (Homotopy β₁ β₂) := by
  obtain ⟨h'⟩ := CochainComplex.IsKInjective.nonempty_homotopy_of_precomp_quasiIso
    (I := L.extend ComplexShape.embeddingUpNat)
    (HomologicalComplex.extendMap ε ComplexShape.embeddingUpNat)
    (β₁ := HomologicalComplex.extendMap β₁ ComplexShape.embeddingUpNat)
    (β₂ := HomologicalComplex.extendMap β₂ ComplexShape.embeddingUpNat)
    (((Homotopy.ofEq (by simp)).trans (h.extend ComplexShape.embeddingUpNat)).trans
      (Homotopy.ofEq (by simp)))
  exact ⟨h'.ofExtend⟩

end CochainComplex

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {Y Z : C}

/-- Let `I` be an injective resolution of `Y` and `ε : Z[0] ⟶ K` a quasi-isomorphism. Every morphism
`f : Z ⟶ Y` extends to a morphism `K ⟶ I`. -/
theorem exists_desc_of_quasiIso (f : Z ⟶ Y) (I : InjectiveResolution Y) {K : CochainComplex C ℕ}
    (ε : (CochainComplex.single₀ C).obj Z ⟶ K) [QuasiIso ε] :
    ∃ β : K ⟶ I.cocomplex, ε ≫ β = (CochainComplex.single₀ C).map f ≫ I.ι :=
  CochainComplex.exists_desc_of_quasiIso ε _

/-- Let `I` be an injective resolution of `Y` and `ε : Z[0] ⟶ K` a quasi-isomorphism. Two morphisms
`β₁, β₂ : K ⟶ I` with `ε ≫ β₁ = ε ≫ β₂` are homotopic. -/
theorem nonempty_descHomotopy_of_quasiIso (I : InjectiveResolution Y) {K : CochainComplex C ℕ}
    (ε : (CochainComplex.single₀ C).obj Z ⟶ K) [QuasiIso ε] {β₁ β₂ : K ⟶ I.cocomplex}
    (w : ε ≫ β₁ = ε ≫ β₂) : Nonempty (Homotopy β₁ β₂) :=
  CochainComplex.nonempty_homotopy_of_precomp_quasiIso ε (Homotopy.ofEq w)

end CategoryTheory.InjectiveResolution

end Descent

section Acyclic

namespace CategoryTheory.Functor.RightAcyclicCriterion

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]

/-- Call a class `I` of objects *adapted to `F`* if every object embeds into one of `I`, and if for
a short exact sequence with first and second term in `I` the third is in `I` and `F` preserves the
exactness ([Stacks, Tag 05T8]). An adapted class is closed under isomorphisms. -/
lemma prop_of_iso (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact)
    {A B : C} (u : A ≅ B) (hA : I A) : I B := by
  have hI₀ : ∀ {Z : C}, IsZero Z → I Z := zero_mem F I hI₁ hI₂
  refine (hI₂ (ShortComplex.mk (0 : (0 : C) ⟶ A) u.hom (by simp)) ?_
    (hI₀ (isZero_zero C)) hA).1
  exact { mono_f := (isZero_zero C).mono _
          epi_g := inferInstance
          exact := (ShortComplex.exact_iff_mono _ rfl).2 inferInstance }

/-- Let `F` be an additive functor between abelian categories and `I` a class of objects adapted to
`F`, as in `prop_of_iso`. Then `F` maps a quasi-isomorphism between cochain complexes indexed by `ℕ`
with terms in `I` to a quasi-isomorphism. -/
@[stacks 05T8 "the quasi-isomorphism half, for `ℕ`-indexed complexes"]
lemma map_quasiIso_nat (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact)
    {K L : CochainComplex C ℕ} (f : K ⟶ L) [QuasiIso f]
    (hIK : ∀ n, I (K.X n)) (hIL : ∀ n, I (L.X n)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) := by
  have hI₀ : ∀ {Z : C}, IsZero Z → I Z := zero_mem F I hI₁ hI₂
  have hext (M : CochainComplex C ℕ) (hIM : ∀ n, I (M.X n)) (n : ℤ) :
      I ((M.extend ComplexShape.embeddingUpNat).X n) := by
    cases n with
    | ofNat k =>
      exact prop_of_iso F I hI₁ hI₂
        (M.extendXIso ComplexShape.embeddingUpNat (i := k) (by simp)).symm (hIM k)
    | negSucc k => exact hI₀ (CochainComplex.isZero_of_isStrictlyGE _ 0 _ (by lia))
  have hz := map_quasiIso F I hI₁ hI₂
    (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)
    ⟨0, inferInstance⟩ ⟨0, inferInstance⟩ (hext K hIK) (hext L hIL)
  rw [← HomologicalComplex.quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat]
  have h : HomologicalComplex.extendMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map f) ComplexShape.embeddingUpNat =
        (DCAG.DerivedIndexing.mapExtendIsoSymm F ComplexShape.embeddingUpNat K).inv ≫
          (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat) ≫
          (DCAG.DerivedIndexing.mapExtendIsoSymm F ComplexShape.embeddingUpNat L).hom :=
    (Iso.eq_inv_comp _).2
      (DCAG.DerivedIndexing.mapExtendIsoSymm_naturality F ComplexShape.embeddingUpNat f).symm
  rw [h]
  infer_instance

end CategoryTheory.Functor.RightAcyclicCriterion

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]

/-- Let `I` be a class of objects adapted to `F`, as in `prop_of_iso`, let `J` be an
injective resolution of `X` with terms in `I`, and let `ε : X[0] ⟶ K` be a quasi-isomorphism to a
complex with terms in `I`. A morphism `β : K ⟶ J` with `ε ≫ β = J.ι` induces isomorphisms on the
cohomology of the images under `F`. -/
@[stacks 05T8 "for resolutions indexed by `ℕ`"]
lemma isIso_homologyMap_map_of_desc {X : C} (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₁ : ∀ Y : C, ∃ (Z : C) (_ : I Z) (i : Y ⟶ Z), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact)
    (J : InjectiveResolution X) {K : CochainComplex C ℕ}
    (ε : (CochainComplex.single₀ C).obj X ⟶ K) [QuasiIso ε] (β : K ⟶ J.cocomplex)
    (hβ : ε ≫ β = J.ι) (hIK : ∀ n, I (K.X n)) (hIJ : ∀ n, I (J.cocomplex.X n)) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map β) n) := by
  have : QuasiIso (ε ≫ β) := by rw [hβ]; infer_instance
  have : QuasiIso β := _root_.quasiIso_of_comp_left ε β
  have := Functor.RightAcyclicCriterion.map_quasiIso_nat F I hI₁ hI₂ β hIK hIJ
  rw [← quasiIsoAt_iff_isIso_homologyMap]
  infer_instance

/-- The isomorphism of `(F.rightDerived n).obj X` with the cohomology in degree `n` of `F` applied
to a resolution `K` of `X` by objects adapted to `F`, given by a morphism `β` from `K` to an
injective resolution of `X`. -/
def isoRightDerivedObjOfQuasiIso [HasInjectiveResolutions C] {X : C} (F : C ⥤ D)
    [F.Additive] (I : ObjectProperty C) (hI₁ : ∀ Y : C, ∃ (Z : C) (_ : I Z) (i : Y ⟶ Z), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact)
    (J : InjectiveResolution X) {K : CochainComplex C ℕ}
    (ε : (CochainComplex.single₀ C).obj X ⟶ K) [QuasiIso ε] (β : K ⟶ J.cocomplex)
    (hβ : ε ≫ β = J.ι) (hIK : ∀ n, I (K.X n)) (hIJ : ∀ n, I (J.cocomplex.X n)) (n : ℕ) :
    (F.rightDerived n).obj X ≅
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) n).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) :=
  have := isIso_homologyMap_map_of_desc F I hI₁ hI₂ J ε β hβ hIK hIJ n
  J.isoRightDerivedObj F n ≪≫
    (asIso (HomologicalComplex.homologyMap
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map β) n)).symm

end CategoryTheory.InjectiveResolution

end Acyclic

section AcyclicExactness

namespace CategoryTheory.InjectiveResolution

/-- If `F` is right acyclic for `G`, then the image under `G` of an injective resolution of `F` is
exact in nonzero degrees. -/
lemma exactAt_mapHomologicalComplex_cochainComplex {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasInjectiveResolutions A] (G : A ⥤ B) [G.Additive] {F : A}
    (J : InjectiveResolution F) (hG : ∀ n : ℕ, 0 < n → IsZero ((G.rightDerived n).obj F))
    (q : ℤ) (hq : q ≠ 0) :
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj J.cochainComplex).ExactAt q := by
  rcases lt_trichotomy q 0 with h | h | h
  · exact HomologicalComplex.ExactAt.of_isZero
      (G.map_isZero (J.cochainComplex.isZero_of_isStrictlyGE 0 q h))
  · exact absurd h hq
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ℤ) = q := ⟨q.toNat, by lia⟩
    have hm : 0 < m := by lia
    refine HomologicalComplex.ExactAt.of_iso ?_
      (DCAG.DerivedIndexing.mapExtendIsoSymm G ComplexShape.embeddingUpNat J.cocomplex).symm
    refine (HomologicalComplex.extend_exactAt_iff
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex)
      ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f m)).2 ?_
    refine (HomologicalComplex.exactAt_iff_isZero_homology _ m).2 ?_
    exact (hG m hm).of_iso (J.isoRightDerivedObj G m).symm

end CategoryTheory.InjectiveResolution

end AcyclicExactness

end
