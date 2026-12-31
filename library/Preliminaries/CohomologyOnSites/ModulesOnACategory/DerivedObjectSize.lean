/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/DerivedObjectSizeSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.QuasiCoherentObjects

/-!
# The size of an object of the derived category of modules on a category

Let `C` be a category with the chaotic topology and `O` a presheaf of rings on `C`. The size of an
object of `D(O)` is the least number of sections of a complex that represents it. The objects of
bounded size form a small family up to isomorphism, for the terms of a complex with few sections are
quotients of one fixed module.

## Main definitions

* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.complexSectionSize`: the number of sections of a
  complex.
* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.derivedObjectSize`: the size of an object of
  `D(O)`.

## Main results

* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.exists_small_family_of_derivedObjectSize_le`:
  the objects of size at most `κ` form a small family up to isomorphism.

## References

* [Stacks Project, Tag 0GYZ](https://stacks.math.columbia.edu/tag/0GYZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.ModulesOnACategory.QuasiCoherentEquivalence

universe w u v r

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{r})

/-- Presheaves of `O`-modules form a Grothendieck abelian category. -/
scoped instance isGrothendieckAbelian_presheafOfModules :
    IsGrothendieckAbelian.{max u v r w} (PresheafOfModules.{max u v r w} O) :=
  DCAG.SheafOfModules.presheafModulesGrothendieck.{u, v, r, w} O

/-! ### Every module with few sections is a quotient of one fixed module -/

/-- The free `O`-module on the presheaf represented by `U`. The morphisms from it to a module `M`
are the sections of `M` over `U`. -/
noncomputable def freeRepresentableModule (U : C) : PresheafOfModules.{max u v r w} O :=
  DCAG.SheafOfModules.tensorPresheaf.{u, v, max u v w, r} O
    (DCAG.SheafOfModules.freeRepresentable.{u, v, max r w} U)

/-- The section of `freeRepresentableModule O U` over `U` that belongs to the identity of `U`. -/
noncomputable def freeRepresentableModuleGen (U : C) :
    (freeRepresentableModule.{w} O U).obj (op U) :=
  (1 : O.obj (op U)) ⊗ₜ[ℤ]
    (FreeAbelianGroup.of (ULift.up (𝟙 U)) :
      (DCAG.SheafOfModules.freeRepresentable.{u, v, max r w} U).obj (op U))

/-- The direct sum of the free modules on the presheaves represented by the objects of `C`, with one
copy for each element of `T`. -/
noncomputable def sectionBoundObject (T : Type (max u v r w)) :
    PresheafOfModules.{max u v r w} O :=
  ∐ (fun p : C × T ↦ freeRepresentableModule.{w} O p.1)

/-- If each module of sections of `M` has at most `|T|` elements, then `M` is a quotient of
`sectionBoundObject O T`. -/
theorem exists_epi_sectionBoundObject (T : Type (max u v r w))
    (M : PresheafOfModules.{max u v r w} O)
    (hM : ∀ U : C, Nonempty ((M.obj (op U)) ↪ T)) :
    ∃ a : sectionBoundObject.{w} O T ⟶ M, Epi a := by
  classical
  have e : ∀ U : C, (M.obj (op U)) ↪ T := fun U ↦ (hM U).some
  have hne : ∀ U : C, Nonempty (M.obj (op U)) := fun U ↦ ⟨0⟩
  let sec : ∀ U : C, T → (M.obj (op U)) := fun U ↦ @Function.invFun _ _ (hne U) (e U)
  have hsec : ∀ (U : C) (y : M.obj (op U)), sec U (e U y) = y := fun U y ↦
    @Function.leftInverse_invFun _ _ (hne U) _ (e U).injective y
  have hlift : ∀ (U : C) (m : M.obj (op U)), ∃ a : freeRepresentableModule.{w} O U ⟶ M,
      (ConcreteCategory.hom (a.app (op U))) (freeRepresentableModuleGen.{w} O U) = m :=
    fun U m ↦ DCAG.SheafOfModules.exists_tensorPresheafLift_eval.{u, v, r, w} O U M m
  choose pick hpick using hlift
  refine ⟨Sigma.desc (fun p : C × T ↦ pick p.1 (sec p.1 p.2)), ?_⟩
  apply PresheafOfModules.epi_of_surjective
  intro X y
  let p : C × T := (X.unop, e X.unop y)
  let f (p : C × T) : freeRepresentableModule.{w} O p.1 ⟶ M := pick p.1 (sec p.1 p.2)
  have h : (Sigma.ι (fun p : C × T ↦ freeRepresentableModule.{w} O p.1) p ≫ Sigma.desc f).app X
      (freeRepresentableModuleGen.{w} O X.unop) = y := by
    rw [Sigma.ι_comp_desc]
    exact (hpick _ _).trans (hsec _ _)
  rw [PresheafOfModules.comp_app, ConcreteCategory.comp_apply] at h
  exact ⟨_, h⟩

/-! ### Quotients of a fixed module are classified by its subobjects -/

variable {O}

/-- The quotient of `P` by a subobject of it. -/
noncomputable def subobjectQuotient {P : PresheafOfModules.{max u v r w} O} (s : Subobject P) :
    PresheafOfModules.{max u v r w} O :=
  cokernel s.arrow

/-- A quotient of `P` is the quotient by a subobject of `P`. -/
theorem exists_subobject_iso_of_epi {P M : PresheafOfModules.{max u v r w} O} (a : P ⟶ M)
    [Epi a] : ∃ s : Subobject P, Nonempty (subobjectQuotient.{w} s ≅ M) := by
  refine ⟨Subobject.mk (kernel.ι a), ⟨?_⟩⟩
  refine (cokernel.mapIso (Subobject.mk (kernel.ι a)).arrow (kernel.ι a)
    (Subobject.underlyingIso (kernel.ι a)) (Iso.refl P) ?_).trans
      (asIso (Abelian.factorThruCoimage a))
  simp [Subobject.underlyingIso_hom_comp_eq_mk]

/-! ### Complexes whose terms are quotients of a fixed module -/

/-- A complex whose terms are quotients of `P`: a subobject of `P` for every degree, and
differentials between the quotients. -/
abbrev BoundedComplexIndex (P : PresheafOfModules.{max u v r w} O) : Type _ :=
  Σ o : ℤ → Subobject P,
    {d : ∀ i : ℤ, subobjectQuotient.{w} (o i) ⟶ subobjectQuotient.{w} (o (i + 1)) //
      ∀ i : ℤ, d i ≫ d (i + 1) = 0}

/-- The cochain complex presented by `BoundedComplexIndex` data. -/
noncomputable def boundedComplexOfIndex {P : PresheafOfModules.{max u v r w} O}
    (D : BoundedComplexIndex.{w} P) : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ where
  X i := subobjectQuotient.{w} (D.1 i)
  d i j := if h : i + 1 = j then D.2.1 i ≫ eqToHom (by rw [h]) else 0
  shape i j h := dite_eq_right h
  d_comp_d' i j k hij hjk := by
    subst hij hjk
    simp [D.2.2 i]

/-- There are only module-universe-many presentation data. -/
lemma small_boundedComplexIndex (P : PresheafOfModules.{max u v r w} O) :
    Small.{max u v r w} (BoundedComplexIndex.{w} P) := by
  have : Small.{max u v r w} (ℤ → Subobject P) := inferInstance
  exact small_sigma _

/-- A complex whose modules of sections have at most `|T|` elements is isomorphic to one whose terms
are quotients of `sectionBoundObject O T`. -/
theorem exists_boundedComplexIndex_iso (T : Type (max u v r w))
    (F : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ)
    (hF : ∀ (i : ℤ) (U : C), Nonempty ((F.X i).obj (op U) ↪ T)) :
    ∃ D : BoundedComplexIndex.{w} (sectionBoundObject.{w} O T),
      Nonempty (boundedComplexOfIndex.{w} D ≅ F) := by
  classical
  have hstep : ∀ i : ℤ, ∃ s : Subobject (sectionBoundObject.{w} O T),
      Nonempty (subobjectQuotient.{w} s ≅ F.X i) := by
    intro i
    obtain ⟨a, ha⟩ := exists_epi_sectionBoundObject.{w} O T (F.X i) (hF i)
    have := ha
    exact exists_subobject_iso_of_epi.{w} a
  choose s hs using hstep
  have e : ∀ i : ℤ, subobjectQuotient.{w} (s i) ≅ F.X i := fun i ↦ (hs i).some
  refine ⟨⟨s, fun i ↦ (e i).hom ≫ F.d i (i + 1) ≫ (e (i + 1)).inv, ?_⟩, ⟨?_⟩⟩
  · exact fun i ↦ by simp
  · refine HomologicalComplex.Hom.isoOfComponents e ?_
    rintro i _ rfl
    simp [boundedComplexOfIndex]

/-! ### The size of an object of the derived category -/

variable (O)

/-- The number of sections of a complex of `O`-modules, over all objects of `C` and in all
degrees. -/
noncomputable def complexSectionSize
    (F : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) : Cardinal.{max u v r w} :=
  Cardinal.mk (Σ i : ℤ, Σ U : C, (F.X i).obj (op U))

/-- The size of an object of `D(O)`: the least number of sections of a complex that represents
it. -/
noncomputable def derivedObjectSize (K : DMod.{w} O) : Cardinal.{max u v r w} :=
  sInf {c | ∃ F : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ,
    Nonempty (DerivedCategory.Q.obj F ≅ K) ∧ c = complexSectionSize.{w} O F}

/-- The size of an object of `D(O)` only depends on its isomorphism class. -/
lemma derivedObjectSize_of_iso {K K' : DMod.{w} O} (e : K ≅ K') :
    derivedObjectSize.{w} O K = derivedObjectSize.{w} O K' := by
  have hset :
      {c : Cardinal.{max u v r w} | ∃ F : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ,
        Nonempty (DerivedCategory.Q.obj F ≅ K) ∧ c = complexSectionSize.{w} O F} =
      {c : Cardinal.{max u v r w} | ∃ F : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ,
        Nonempty (DerivedCategory.Q.obj F ≅ K') ∧ c = complexSectionSize.{w} O F} := by
    ext c
    exact ⟨fun ⟨F, hF, hc⟩ ↦ ⟨F, ⟨hF.some.trans e⟩, hc⟩,
      fun ⟨F, hF, hc⟩ ↦ ⟨F, ⟨hF.some.trans e.symm⟩, hc⟩⟩
  exact congrArg sInf hset

/-- Every object of `D(O)` is represented by a complex with as many sections as the size of the
object. -/
theorem exists_representative_of_derivedObjectSize (K : DMod.{w} O) :
    ∃ F : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ,
      Nonempty (DerivedCategory.Q.obj F ≅ K) ∧
        complexSectionSize.{w} O F = derivedObjectSize.{w} O K := by
  classical
  obtain ⟨F, hF, hc⟩ := csInf_mem (show
    {c : Cardinal.{max u v r w} | ∃ F : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ,
      Nonempty (DerivedCategory.Q.obj F ≅ K) ∧ c = complexSectionSize.{w} O F}.Nonempty from
    ⟨_, (DerivedCategory.Q (C := PresheafOfModules.{max u v r w} O)).objPreimage K,
      ⟨(DerivedCategory.Q (C := PresheafOfModules.{max u v r w} O)).objObjPreimageIso K⟩, rfl⟩)
  exact ⟨F, hF, hc.symm⟩

/-- A complex of size at most `κ` has at most `κ` sections in each degree over each object. -/
lemma mk_sections_le_of_complexSectionSize_le
    {F : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ} {κ : Cardinal.{max u v r w}}
    (hF : complexSectionSize.{w} O F ≤ κ) (i : ℤ) (U : C) :
    Cardinal.mk ((F.X i).obj (op U)) ≤ κ :=
  le_trans (Cardinal.mk_le_of_injective
    (f := fun x : (F.X i).obj (op U) ↦ (⟨i, U, x⟩ :
      Σ i : ℤ, Σ U : C, (F.X i).obj (op U)))
    (by intro x y h; simpa using h)) hF

/-- For every cardinal `κ` there is a small family of objects of `D(O)` of size at most `κ` that
contains every such object up to isomorphism. -/
theorem exists_small_family_of_derivedObjectSize_le (κ : Cardinal.{max u v r w}) :
    ∃ (ι : Type (max u v r w)) (E : ι → DMod.{w} O),
      (∀ i, derivedObjectSize.{w} O (E i) ≤ κ) ∧
        ∀ K : DMod.{w} O, derivedObjectSize.{w} O K ≤ κ → ∃ i, Nonempty (E i ≅ K) := by
  classical
  have hsmall := small_boundedComplexIndex.{w} (sectionBoundObject.{w} O κ.out)
  let Fam : Shrink.{max u v r w} (BoundedComplexIndex.{w} (sectionBoundObject.{w} O κ.out)) →
      DMod.{w} O := fun t ↦
    DerivedCategory.Q.obj (boundedComplexOfIndex.{w} ((equivShrink _).symm t))
  refine ⟨{t // derivedObjectSize.{w} O (Fam t) ≤ κ}, fun t ↦ Fam t.1,
    fun t ↦ t.2, ?_⟩
  intro K hK
  obtain ⟨F, hFK, hFsize⟩ := exists_representative_of_derivedObjectSize.{w} O K
  have hbound : ∀ (i : ℤ) (U : C), Nonempty ((F.X i).obj (op U) ↪ κ.out) := by
    intro i U
    refine (Cardinal.le_def _ _).1 ?_
    rw [Cardinal.mk_out]
    exact mk_sections_le_of_complexSectionSize_le.{w} O (hFsize.trans_le hK) i U
  obtain ⟨D, hD⟩ := exists_boundedComplexIndex_iso.{w} κ.out F hbound
  have hFamD : Fam (equivShrink _ D) = DerivedCategory.Q.obj (boundedComplexOfIndex.{w} D) := by
    simp only [Fam, Equiv.symm_apply_apply]
  have hiso : Fam (equivShrink _ D) ≅ K :=
    (eqToIso hFamD).trans ((DerivedCategory.Q.mapIso hD.some).trans hFK.some)
  exact ⟨⟨equivShrink _ D, by rw [derivedObjectSize_of_iso.{w} O hiso]; exact hK⟩, ⟨hiso⟩⟩

end DCAG.ModulesOnACategory.QuasiCoherentEquivalence

end
