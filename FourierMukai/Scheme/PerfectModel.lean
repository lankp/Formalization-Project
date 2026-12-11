/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.Scheme.Derived
import FourierMukai.Scheme.Perfect
import FourierMukai.Scheme.PerfectRing
import FourierMukai.Scheme.AffineDictionary
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact

/-!
# Perfect objects: the thick-envelope model and bounded projective models

* The thick envelope of a singleton depends only on the isomorphism class of the object
  (`triangEnvelope_isoClosure_singleton`), and the affine thick envelope of the structure sheaf
  is the envelope of `𝒪` in degree zero (`affineThickGenerated_eq`).
* Complementary stupid truncations of a complex form a short exact sequence
  (`stupidTruncShortComplex_shortExact`).
-/
@[expose] public section
namespace RelativeFM
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated AlgebraicGeometry
open scoped ZeroObject
universe vC vD uC uD u w₁ w₂ w₃
namespace AffinePerfect
section Transport
variable {C : Type uC} [Category.{vC} C] [HasZeroObject C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [CategoryTheory.IsTriangulated C]
  {D : Type uD} [Category.{vD} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [CategoryTheory.IsTriangulated D]

/-- An iso-closed singleton and its iso-closure generate the same thick
subcategory. -/
theorem triangEnvelope_isoClosure_singleton {C : Type uC} [Category.{vC} C]
    [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [CategoryTheory.IsTriangulated C] (G : C) :
    (ObjectProperty.singleton G).isoClosure.triangEnvelope =
      (ObjectProperty.singleton G).triangEnvelope := by
  apply le_antisymm
  · rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.isoClosure_le_iff,
      ObjectProperty.singleton_le_iff]
    exact ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.ofObj_apply _ Unit.unit)
  · exact ObjectProperty.monotone_triangEnvelope (ObjectProperty.le_isoClosure _)

end Transport

section CohomologyGenerator

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasDerivedCategory.{w₁} C] (P : ObjectProperty C)
  [P.IsClosedUnderIsomorphisms] [P.ContainsZero]

end CohomologyGenerator

section AffineDictionary

attribute [local instance] HasDerivedCategory.standard

variable (A : CommRingCat.{u})

end AffineDictionary

section AllSheavesBridge

attribute [local instance] HasDerivedCategory.standard

variable (A : CommRingCat.{u})

/-- The structure sheaf in degree zero, in the derived category of all module
sheaves. -/
noncomputable def affineUnitDerived : DerivedCategory (Spec A).Modules :=
  (DerivedCategory.singleFunctor (Spec A).Modules 0).obj
    (SheafOfModules.unit (Spec A).ringCatSheaf)

/-- Existing `affineUnitGenerators` is precisely the iso-closure of the
singleton of `affineUnitDerived`. -/
theorem affineUnitGenerators_eq_isoClosure :
    affineUnitGenerators A = (ObjectProperty.singleton (affineUnitDerived A)).isoClosure := by
  ext E
  constructor
  · rintro ⟨e⟩
    exact ⟨affineUnitDerived A, (ObjectProperty.singleton_iff _ _).2 rfl, ⟨e⟩⟩
  · rintro ⟨Y, hY, ⟨e⟩⟩
    have h : affineUnitDerived A = Y := (ObjectProperty.singleton_iff _ _).1 hY
    subst Y
    exact ⟨e⟩

/-- The original all-sheaves affine envelope equals the envelope of the literal
structure-sheaf object. -/
theorem affineThickGenerated_eq :
    affineThickGenerated A = (ObjectProperty.singleton (affineUnitDerived A)).triangEnvelope := by
  rw [affineThickGenerated, affineUnitGenerators_eq_isoClosure,
    triangEnvelope_isoClosure_singleton]

end AllSheavesBridge

section FiniteProjective

attribute [local instance] HasDerivedCategory.standard

variable (A : Type u) [CommRing A]

end FiniteProjective

section BrutalFiltration

variable {C : Type u} [Category.{vC} C] [Abelian C]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

noncomputable section

/-- Proved differential formula on a supported stupid-truncation index. -/
lemma stupidTrunc_d_of_mem (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsRelIff] {i j : ι} {i' j' : ι'}
    (hi : e.f i = i') (hj : e.f j = j') :
    (K.stupidTrunc e).d i' j' = (K.stupidTruncXIso e hi).hom ≫ K.d i' j' ≫
      (K.stupidTruncXIso e hj).inv := by
  subst i'
  subst j'
  change ((K.restriction e).extend e).d _ _ =
    (((K.restriction e).extendXIso e rfl ≪≫ eqToIso rfl).hom ≫ K.d _ _ ≫
      ((K.restriction e).extendXIso e rfl ≪≫ eqToIso rfl).inv)
  rw [(K.restriction e).extend_d_eq e rfl rfl, K.restriction_d_eq e rfl rfl]
  simp [HomologicalComplex.restrictionXIso, HomologicalComplex.restriction, Category.assoc]

open scoped Classical in
/-- The components of the inclusion of a stupid truncation bounded below. -/
noncomputable def stupidTruncιGEF (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsRelIff] (i' : ι') : (K.stupidTrunc e).X i' ⟶ K.X i' :=
  if hi : ∃ i, e.f i = i' then (K.stupidTruncXIso e hi.choose_spec).hom else 0

/-- On the support, the inclusion is the canonical component isomorphism; proved directly from
the definition. -/
lemma stupidTruncιGEF_of_mem (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsRelIff] {i : ι} {i' : ι'} (hi : e.f i = i') :
    stupidTruncιGEF K e i' = (K.stupidTruncXIso e hi).hom := by
  let h : ∃ j, e.f j = i' := ⟨i, hi⟩
  have hh : h.choose = i := e.injective_f (h.choose_spec.trans hi.symm)
  simp only [stupidTruncιGEF, dite_eq_left h]
  simp [hh]

/-- Off the support, the inclusion vanishes; proved directly from the definition. -/
lemma stupidTruncιGEF_of_not_mem (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsRelIff] (i' : ι') (hi : ∀ i, e.f i ≠ i') :
    stupidTruncιGEF K e i' = 0 := by
  simp only [stupidTruncιGEF, dite_eq_right (not_exists.mpr hi)]

/-- The inclusion of a stupid truncation bounded below. -/
noncomputable def stupidTruncιGE (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsTruncGE] : K.stupidTrunc e ⟶ K where
  f := stupidTruncιGEF K e
  comm' i' j' hij := by
    by_cases hi : ∃ i, e.f i = i'
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨j, rfl⟩ := e.mem_next hij
      rw [stupidTruncιGEF_of_mem K e rfl, stupidTruncιGEF_of_mem K e rfl,
        stupidTrunc_d_of_mem K e (i := i) (j := j) rfl rfl]
      simp
    · have hzi : IsZero ((K.stupidTrunc e).X i') :=
        K.isZero_stupidTrunc_X e i' (by simpa using hi)
      rw [stupidTruncιGEF_of_not_mem K e i' (by simpa using hi), zero_comp]
      by_cases hj : ∃ j, e.f j = j'
      · obtain ⟨j, rfl⟩ := hj
        rw [stupidTruncιGEF_of_mem K e rfl]
        exact hzi.eq_of_src _ _
      · rw [stupidTruncιGEF_of_not_mem K e j' (by simpa using hj), comp_zero]

open scoped Classical in
/-- The components of the projection onto a stupid truncation bounded above. -/
noncomputable def stupidTruncπLEF (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsRelIff] (i' : ι') : K.X i' ⟶ (K.stupidTrunc e).X i' :=
  if hi : ∃ i, e.f i = i' then (K.stupidTruncXIso e hi.choose_spec).inv else 0

/-- On the support, the projection is the inverse canonical component isomorphism; proved
directly from the definition. -/
lemma stupidTruncπLEF_of_mem (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsRelIff] {i : ι} {i' : ι'} (hi : e.f i = i') :
    stupidTruncπLEF K e i' = (K.stupidTruncXIso e hi).inv := by
  let h : ∃ j, e.f j = i' := ⟨i, hi⟩
  have hh : h.choose = i := e.injective_f (h.choose_spec.trans hi.symm)
  simp only [stupidTruncπLEF, dite_eq_left h]
  simp [hh]

/-- Off the support, the projection vanishes; proved directly from the definition. -/
lemma stupidTruncπLEF_of_not_mem (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsRelIff] (i' : ι') (hi : ∀ i, e.f i ≠ i') :
    stupidTruncπLEF K e i' = 0 := by
  simp only [stupidTruncπLEF, dite_eq_right (not_exists.mpr hi)]

/-- The projection onto a stupid truncation bounded above. -/
noncomputable def stupidTruncπLE (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsTruncLE] : K ⟶ K.stupidTrunc e where
  f := stupidTruncπLEF K e
  comm' i' j' hij := by
    by_cases hj : ∃ j, e.f j = j'
    · obtain ⟨j, rfl⟩ := hj
      obtain ⟨i, rfl⟩ := e.mem_prev hij
      rw [stupidTruncπLEF_of_mem K e rfl, stupidTruncπLEF_of_mem K e rfl,
        stupidTrunc_d_of_mem K e (i := i) (j := j) rfl rfl]
      simp
    · have hzj : IsZero ((K.stupidTrunc e).X j') :=
        K.isZero_stupidTrunc_X e j' (by simpa using hj)
      rw [stupidTruncπLEF_of_not_mem K e j' (by simpa using hj), comp_zero]
      by_cases hi : ∃ i, e.f i = i'
      · obtain ⟨i, rfl⟩ := hi
        rw [stupidTruncπLEF_of_mem K e rfl]
        exact hzj.eq_of_tgt _ _
      · rw [stupidTruncπLEF_of_not_mem K e i' (by simpa using hi), zero_comp]

/-- The brutal-filtration short complex attached to complementary embeddings. -/
noncomputable def stupidTruncShortComplex (K : HomologicalComplex C c')
    {ι₁ ι₂ : Type*} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}
    (e₁ : c₁.Embedding c') (e₂ : c₂.Embedding c')
    [e₁.IsTruncGE] [e₂.IsTruncLE] (ac : e₁.AreComplementary e₂) :
    ShortComplex (HomologicalComplex C c') :=
  ShortComplex.mk (stupidTruncιGE K e₁) (stupidTruncπLE K e₂) (by
    ext i
    change stupidTruncιGEF K e₁ i ≫ stupidTruncπLEF K e₂ i = 0
    obtain ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ := ac.union i
    · have h₂ : ∀ i₂, e₂.f i₂ ≠ e₁.f i₁ := by
        intro i₂ hi
        exact ac.disjoint i₁ i₂ hi.symm
      rw [stupidTruncιGEF_of_mem K e₁ rfl,
        stupidTruncπLEF_of_not_mem K e₂ _ h₂, comp_zero]
    · have h₁ : ∀ i₁, e₁.f i₁ ≠ e₂.f i₂ := by
        intro i₁ hi
        exact ac.disjoint i₁ i₂ hi
      rw [stupidTruncιGEF_of_not_mem K e₁ _ h₁, zero_comp])

/-- The brutal-filtration sequence is degreewise split exact, hence short exact. -/
theorem stupidTruncShortComplex_shortExact (K : HomologicalComplex C c')
    {ι₁ ι₂ : Type*} {c₁ : ComplexShape ι₁} {c₂ : ComplexShape ι₂}
    (e₁ : c₁.Embedding c') (e₂ : c₂.Embedding c')
    [e₁.IsTruncGE] [e₂.IsTruncLE] (ac : e₁.AreComplementary e₂) :
    (stupidTruncShortComplex K e₁ e₂ ac).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  obtain ⟨i₁, rfl⟩ | ⟨i₂, rfl⟩ := ac.union i
  · have h₂ : ∀ i₂, e₂.f i₂ ≠ e₁.f i₁ := by
      intro i₂ hi
      exact ac.disjoint i₁ i₂ hi.symm
    have hz : IsZero ((K.stupidTrunc e₂).X (e₁.f i₁)) :=
      K.isZero_stupidTrunc_X e₂ _ h₂
    have hg : (stupidTruncπLE K e₂).f (e₁.f i₁) = 0 :=
      stupidTruncπLEF_of_not_mem K e₂ _ h₂
    change (ShortComplex.mk ((stupidTruncιGE K e₁).f (e₁.f i₁))
      ((stupidTruncπLE K e₂).f (e₁.f i₁)) (by rw [hg, comp_zero])).ShortExact
    refine
      { exact := (ShortComplex.exact_iff_epi _ hg).2 (by
          change Epi (stupidTruncιGEF K e₁ (e₁.f i₁))
          rw [stupidTruncιGEF_of_mem K e₁ rfl]
          infer_instance)
        mono_f := by
          change Mono (stupidTruncιGEF K e₁ (e₁.f i₁))
          rw [stupidTruncιGEF_of_mem K e₁ rfl]
          infer_instance
        epi_g := hz.epi _ }
  · have h₁ : ∀ i₁, e₁.f i₁ ≠ e₂.f i₂ := by
      intro i₁ hi
      exact ac.disjoint i₁ i₂ hi
    have hz : IsZero ((K.stupidTrunc e₁).X (e₂.f i₂)) :=
      K.isZero_stupidTrunc_X e₁ _ h₁
    have hf : (stupidTruncιGE K e₁).f (e₂.f i₂) = 0 :=
      stupidTruncιGEF_of_not_mem K e₁ _ h₁
    change (ShortComplex.mk ((stupidTruncιGE K e₁).f (e₂.f i₂))
      ((stupidTruncπLE K e₂).f (e₂.f i₂)) (by rw [hf, zero_comp])).ShortExact
    refine
      { exact := (ShortComplex.exact_iff_mono _ hf).2 (by
          change Mono (stupidTruncπLEF K e₂ (e₂.f i₂))
          rw [stupidTruncπLEF_of_mem K e₂ rfl]
          infer_instance)
        mono_f := hz.mono _
        epi_g := by
          change Epi (stupidTruncπLEF K e₂ (e₂.f i₂))
          rw [stupidTruncπLEF_of_mem K e₂ rfl]
          infer_instance }

section DerivedFiltration

open ComplexShape
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

variable [HasDerivedCategory C]
  (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
  (T : ObjectProperty (DerivedCategory C)) [T.IsTriangulated]
  [T.IsClosedUnderIsomorphisms]

end DerivedFiltration

end

end BrutalFiltration

section BoundedProjectiveApplication

attribute [local instance] HasDerivedCategory.standard

variable (A : Type u) [CommRing A]

end BoundedProjectiveApplication

end AffinePerfect
end RelativeFM
