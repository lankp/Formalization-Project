/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/AcyclicObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
import Preliminaries.Categories.Localization.RightResolutions
import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
import Preliminaries.MoreOnAlgebra.CyclesShortComplex
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Acyclic objects for an additive functor

Let `F : C ⥤ D` be an additive functor of abelian categories.

## Main definitions

* `CategoryTheory.Functor.rightAcyclic`: an object `A` computes `RF`, as a complex in degree `0`.
* `CategoryTheory.Functor.RightAcyclicCriterion.termwise`: the bounded below complexes with terms in
  a class of objects.

## Main results

* `CategoryTheory.Functor.le_rightAcyclic`: the objects of a class `I` are right acyclic if every
  object embeds into an object of `I` and, for every short exact sequence `0 → X₁ → X₂ → X₃ → 0`
  with `X₁`, `X₂` in `I`, `X₃` is in `I` and `F` preserves its exactness.
* `CategoryTheory.Functor.hasPointwiseRightDerivedFunctor_and_le_rightAcyclic`: `RF` then exists on
  `D⁺(C)`.

## References

* [Stacks Project, Tag 0157](https://stacks.math.columbia.edu/tag/0157)
* [Stacks Project, Tag 05T8](https://stacks.math.columbia.edu/tag/05T8)
-/

@[expose] public section

universe w w' v v' u u'

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D]

section RightAcyclic

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

/-- An object `A` of an abelian category `C` is **right acyclic** for an additive functor
`F : C ⥤ D` to an abelian category, or **acyclic for `RF`**, if the complex `A[0]` with `A` in
degree zero computes the right derived functor `RF` of `F : K⁺(C) ⥤ D⁺(D)`, that is, if the
canonical map `α_{A[0]} : F(A[0]) ⟶ RF(Qh(A[0]))`, the unit of `RF` at `A[0]`, is an
isomorphism. -/
@[stacks 0157 "(3), with `RF` Mathlib's `Functor.totalRightDerived` on `K⁺(C)`; the source's
  formulation, for a partially defined `RF`, is `Functor.IsRightAcyclic`", sga "4 XVII 1.2.3"
  "(ii)", sga "4 V 0.4"]
def rightAcyclic (F : C ⥤ D) [F.Additive]
    [(F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso C)] : ObjectProperty C := fun A ↦
  IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
    DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app
    ((HomotopyCategory.Plus.singleFunctor C 0).obj A))

/-- An object isomorphic to a right acyclic object is right acyclic. -/
instance rightAcyclic_isClosedUnderIsomorphisms (F : C ⥤ D) [F.Additive]
    [(F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso C)] :
    (F.rightAcyclic).IsClosedUnderIsomorphisms where
  of_iso e hA :=
    (NatTrans.isIso_app_iff_of_iso _ ((HomotopyCategory.Plus.singleFunctor C 0).mapIso e)).1 hA

end RightAcyclic

open HomologicalComplex LeftDerivedByResolutions ZeroObject

namespace RightAcyclicCriterion

/-- Call a class `I` of objects *adapted to `F`* if every object embeds into one of `I`, and if for
a short exact sequence with first and second term in `I` the third is in `I` and `F` preserves the
exactness ([Stacks, Tag 05T8]). An adapted class contains the zero objects. -/
lemma zero_mem (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact) {Z : C} (hZ : IsZero Z) : I Z := by
  obtain ⟨Y, hY, i, hi⟩ := hI₁ Z
  exact (hI₂ (ShortComplex.mk (𝟙 Y) (0 : Y ⟶ Z) (by simp))
    { exact := (ShortComplex.exact_iff_epi _ rfl).2 inferInstance
      epi_g := hZ.epi _ } hY hY).1

/-- The cycles of a bounded below acyclic complex with terms in `I` lie in `I`. -/
private lemma prop_cycles (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₀ : ∀ {Z : C}, IsZero Z → I Z)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact)
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsStrictlyGE a]
    (hK : K.Acyclic) (hIK : ∀ n, I (K.X n)) (n : ℤ) : I (K.cycles n) := by
  obtain hn | hn := lt_or_ge n a
  · exact hI₀ ((K.isZero_of_isStrictlyGE a n hn).of_mono (K.iCycles n))
  · have := HomologicalComplex.epi_toCycles_of_exactAt K (c := .up ℤ) (sub_add_cancel a 1) (hK a)
    exact Int.leInduction
      (hI₀ ((K.isZero_of_isStrictlyGE a (a - 1) (by lia)).of_epi (K.toCycles (a - 1) a)))
      (fun n _ ih ↦ (hI₂ _ (K.cyclesShortComplex_shortExact (c := .up ℤ) rfl (hK (n + 1)))
        ih (hIK n)).1) n hn

/-- An additive functor `F` maps a bounded below acyclic complex with terms in `I` to an acyclic
complex. -/
private lemma map_acyclic (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₀ : ∀ {Z : C}, IsZero Z → I Z)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact)
    (K : CochainComplex C ℤ) (a : ℤ) [K.IsStrictlyGE a]
    (hK : K.Acyclic) (hIK : ∀ n, I (K.X n)) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic :=
  CochainComplex.acyclic_mapHomologicalComplex_of_cyclesShortExact F K fun i j hij ↦
    (hI₂ _ (K.cyclesShortComplex_shortExact hij (hK j)) (prop_cycles F I hI₀ hI₂ K a hK hIK i)
      (hIK i)).2

/-- An additive functor `F` maps a monomorphic quasi-isomorphism between bounded below complexes
with terms in `I` to a quasi-isomorphism. -/
private lemma map_mono_quasiIso (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₀ : ∀ {Z : C}, IsZero Z → I Z)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact)
    {K L : CochainComplex C ℤ} (f : K ⟶ L) [Mono f] [QuasiIso f]
    (hL : CochainComplex.plus C L) (hIK : ∀ n, I (K.X n)) (hIL : ∀ n, I (L.X n)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  have he (n : ℤ) := hS.map_of_exact (eval C (ComplexShape.up ℤ) n)
  have hp (n : ℤ) := hI₂ _ (he n) (hIK n) (hIL n)
  have hmap : (S.map (F.mapHomologicalComplex (ComplexShape.up ℤ))).ShortExact :=
    shortExact_of_degreewise_shortExact _ fun n ↦ (hp n).2
  obtain ⟨a, ha⟩ := hL
  have hc : (cokernel f).IsStrictlyGE a := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    exact IsZero.of_epi ((cokernel.π f).f n) (L.isZero_of_isStrictlyGE a n hn)
  have hac := map_acyclic F I hI₀ hI₂ (cokernel f) a (hS.acyclic_X₃ inferInstance)
    (fun n ↦ (hp n).1)
  refine ⟨fun n ↦ ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n) :=
    (hmap.homology_exact₁ (n - 1) n (by simp)).mono_g
      ((hac (n - 1)).isZero_homology.eq_of_src _ _)
  have : Epi (homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n) :=
    (hmap.homology_exact₂ n).epi_f ((hac n).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- The direct sum of a complex with the mapping cone of an identity is homotopy equivalent to the
complex. -/
private noncomputable def coneBiprodHomotopyEquiv (K L : CochainComplex C ℤ) :
    HomotopyEquiv (CochainComplex.mappingCone (𝟙 K) ⊞ L) L where
  hom := biprod.snd
  inv := biprod.inr
  homotopyHomInvId := by
    let h₀ := CochainComplex.mappingCone.homotopyToZeroOfId K
    let h₁ := (h₀.compRight
      (biprod.inl : _ ⟶ CochainComplex.mappingCone (𝟙 K) ⊞ L)).compLeft
        (biprod.fst : CochainComplex.mappingCone (𝟙 K) ⊞ L ⟶ _)
    let h₂ := h₁.add (Homotopy.refl (biprod.snd ≫ biprod.inr))
    exact (Homotopy.ofEq (by simp)).trans (h₂.symm.trans (Homotopy.ofEq (by simp)))
  homotopyInvHomId := Homotopy.ofEq (by simp)

/-- A morphism `f : K ⟶ L` of bounded below complexes is a monomorphism `K ⟶ M` followed by a
homotopy equivalence `M ⟶ L`, where `M` is bounded below and the inverse equivalence is a
monomorphism. -/
private lemma exists_mono_comp_homotopyEquiv {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hK : CochainComplex.plus C K) (hL : CochainComplex.plus C L) :
    ∃ (M : CochainComplex C ℤ) (i : K ⟶ M) (e : HomotopyEquiv M L),
      CochainComplex.plus C M ∧ Mono i ∧ Mono e.inv ∧ i ≫ e.hom = f := by
  have (n : ℤ) : Mono ((CochainComplex.mappingCone.inr (𝟙 K)).f n) :=
    mono_of_mono_fac (CochainComplex.mappingCone.inr_f_snd_v (𝟙 K) n)
  have := HomologicalComplex.mono_of_mono_f (CochainComplex.mappingCone.inr (𝟙 K)) this
  have hfac : biprod.lift (CochainComplex.mappingCone.inr (𝟙 K)) f ≫ biprod.fst =
    CochainComplex.mappingCone.inr (𝟙 K) := biprod.lift_fst _ _
  refine ⟨CochainComplex.mappingCone (𝟙 K) ⊞ L,
    biprod.lift (CochainComplex.mappingCone.inr (𝟙 K)) f, coneBiprodHomotopyEquiv K L, ?_,
    mono_of_mono_fac hfac, inferInstanceAs (Mono (biprod.inr : L ⟶ _)), biprod.lift_snd _ _⟩
  obtain ⟨a, ha⟩ := hK
  obtain ⟨b, hb⟩ := hL
  have hc := CochainComplex.isStrictlyGE_mappingCone (𝟙 K) a a (min (a - 1) b) (by lia) (by lia)
  have hl := L.isStrictlyGE_of_ge (min (a - 1) b) b (by lia)
  refine ⟨min (a - 1) b, (CochainComplex.isStrictlyGE_iff _ _).2 fun n hn ↦ ?_⟩
  exact ((biprod_isZero_iff _ _).2
    ⟨(CochainComplex.mappingCone (𝟙 K)).isZero_of_isStrictlyGE _ n hn,
      L.isZero_of_isStrictlyGE _ n hn⟩).of_iso ((eval C (ComplexShape.up ℤ) n).mapBiprod _ _)

/-- Let `F` be an additive functor between abelian categories and `I` a class of objects adapted to
`F`, as in `zero_mem`.  Then `F` maps a quasi-isomorphism between bounded below complexes with terms
in `I` to a quasi-isomorphism ([Stacks, Tag 05T8]). -/
lemma map_quasiIso (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact)
    {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f]
    (hK : CochainComplex.plus C K) (hL : CochainComplex.plus C L)
    (hIK : ∀ n, I (K.X n)) (hIL : ∀ n, I (L.X n)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  have hI₀ : ∀ {Z : C}, IsZero Z → I Z := zero_mem F I hI₁ hI₂
  have : I.ContainsZero := ⟨0, isZero_zero C, hI₀ (isZero_zero C)⟩
  obtain ⟨M, i, e, ⟨a, ha⟩, _, _, rfl⟩ := exists_mono_comp_homotopyEquiv f hK hL
  have : QuasiIso i := quasiIso_of_comp_right i e.hom
  obtain ⟨N, r, hr, hIN, hmr, hn⟩ := CochainComplex.exists_quasiIso_prop_isStrictlyGE I hI₁ a M
  have : Mono r := HomologicalComplex.mono_of_mono_f r (hmr ha)
  let G := F.mapHomologicalComplex (ComplexShape.up ℤ)
  have hir : QuasiIso (G.map i ≫ G.map r) := G.map_comp i r ▸
    map_mono_quasiIso F I hI₀ hI₂ (i ≫ r) ⟨a, hn⟩ hIK hIN
  have hjr : QuasiIso (G.map e.inv ≫ G.map r) := G.map_comp e.inv r ▸
    map_mono_quasiIso F I hI₀ hI₂ (e.inv ≫ r) ⟨a, hn⟩ hIL hIN
  have : QuasiIso (G.map e.inv) := (F.mapHomotopyEquiv e).quasiIso_inv
  have : QuasiIso (G.map e.hom) := (F.mapHomotopyEquiv e).quasiIso_hom
  have : QuasiIso (G.map r) := quasiIso_of_comp_left (G.map e.inv) (G.map r)
  have : QuasiIso (G.map i) := quasiIso_of_comp_right (G.map i) (G.map r)
  exact G.map_comp i e.hom ▸ quasiIso_comp (G.map i) (G.map e.hom)

/-- The bounded below complexes all of whose terms satisfy `I`, as objects of `K⁺(C)`. -/
abbrev termwise (I : ObjectProperty C) : ObjectProperty (HomotopyCategory.Plus C) :=
  fun X ↦ ∀ n, I (X.obj.as.X n)

/-- An additive functor `F` maps a quasi-isomorphism of `K⁺(C)` between complexes with terms in `I`
to a quasi-isomorphism. -/
private lemma mapHomotopyCategoryPlus_map_mem_quasiIso (F : C ⥤ D) [F.Additive]
    (I : ObjectProperty C) (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact)
    {X Y : HomotopyCategory.Plus C} (hX : termwise I X) (hY : termwise I Y) (f : X ⟶ Y)
    (hf : HomotopyCategory.Plus.quasiIso C f) :
    HomotopyCategory.Plus.quasiIso D (F.mapHomotopyCategoryPlus.map f) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective X
  obtain ⟨L, rfl⟩ := HomotopyCategory.Plus.quotient_obj_surjective Y
  obtain ⟨g, rfl⟩ := (HomotopyCategory.Plus.quotient C).map_surjective f
  rw [HomotopyCategory.Plus.quasiIso_iff, HomotopyCategory.Plus.quotient_map_hom] at hf
  have hg : QuasiIso g.hom := (HomotopyCategory.quotient_map_mem_quasiIso_iff g.hom).1 hf
  rw [HomotopyCategory.Plus.quasiIso_iff]
  dsimp only [Functor.mapHomotopyCategoryPlus, ObjectProperty.lift_map, ObjectProperty.homMk_hom,
    Functor.comp_map, ObjectProperty.ι_map, HomotopyCategory.Plus.quotient_map_hom]
  exact (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
    (map_quasiIso F I hI₁ hI₂ g.hom K.property L.property hX hY)

/-- If `I` contains `A` and the zero objects, then the terms of `A[0]` lie in `I`. -/
private lemma termwise_singleFunctor (I : ObjectProperty C) (hI₀ : ∀ {Z : C}, IsZero Z → I Z)
    {A : C} (hA : I A) : termwise I ((HomotopyCategory.Plus.singleFunctor C 0).obj A) := by
  have e : ((HomotopyCategory.Plus.singleFunctor C 0).obj A).obj.as =
      (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj A := rfl
  intro n
  rw [e]
  by_cases hn : n = 0
  · subst n
    rwa [HomologicalComplex.single_obj_X_self]
  · exact hI₀ (HomologicalComplex.isZero_single_obj_X _ _ A n hn)

end RightAcyclicCriterion

open RightAcyclicCriterion

variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

omit [HasDerivedCategory C] in
/-- Let `I` be a class of objects adapted to `F`, as in `zero_mem`.  The bounded below complexes
with terms in `I` form a right derivability structure, and this structure derives the functor
`K⁺(C) ⥤ D⁺(D)` induced by `F`. -/
lemma isRightDerivabilityStructure_and_derives_of_adapted
    (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact) :
    (LeftDerivedByResolutions.inclusionLocalizerMorphism (HomotopyCategory.Plus.quasiIso C)
        (termwise I)).IsRightDerivabilityStructure ∧
      (LeftDerivedByResolutions.inclusionLocalizerMorphism (HomotopyCategory.Plus.quasiIso C)
        (termwise I)).Derives
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) := by
  have hI₀ : ∀ {Z : C}, IsZero Z → I Z := zero_mem F I hI₁ hI₂
  have : I.ContainsZero := ⟨0, isZero_zero C, hI₀ (isZero_zero C)⟩
  have : (HomotopyCategory.Plus.quasiIso C).HasLeftCalculusOfFractions := by
    rw [HomotopyCategory.Plus.quasiIso_eq_subcategoryAcyclic_trW]
    infer_instance
  refine ⟨LocalizerMorphism.isRightDerivabilityStructure_of_resolutions _ _ fun X ↦ ?_,
    fun X Y f hf ↦ ?_⟩
  · obtain ⟨a, ha⟩ := (HomotopyCategory.plus_quotient_obj_iff X.obj.as).1 X.property
    obtain ⟨N, r, hr, hIN, _, hn⟩ :=
      CochainComplex.exists_quasiIso_prop_isStrictlyGE I hI₁ a X.obj.as
    refine ⟨⟨(HomotopyCategory.quotient C _).obj N,
      (HomotopyCategory.plus_quotient_obj_iff N).2 ⟨a, hn⟩⟩, hIN,
      ObjectProperty.homMk ((HomotopyCategory.quotient C _).map r), ?_⟩
    rw [HomotopyCategory.Plus.quasiIso_iff]
    exact (HomotopyCategory.quotient_map_mem_quasiIso_iff r).2 hr
  · rw [Functor.comp_map, Functor.comp_map, ObjectProperty.ι_map]
    exact Localization.inverts _ (HomotopyCategory.Plus.quasiIso D) _
      (mapHomotopyCategoryPlus_map_mem_quasiIso F I hI₁ hI₂ X.property Y.property f.hom hf)

/-- Let `F : C ⥤ D` be an additive functor between abelian categories and `I` a class of objects of
`C`.  Suppose that every object of `C` embeds into an object of `I`, and that for every short exact
sequence `0 ⟶ P ⟶ Q ⟶ R ⟶ 0` with `P` and `Q` in `I` also `R` lies in `I` and
`0 ⟶ F P ⟶ F Q ⟶ F R ⟶ 0` is exact.  Then the pointwise right derived functor of `F` exists on
`K⁺(C)`, and the objects of `I` are acyclic for it. -/
@[stacks 05T8 "The right derived functor `RF` is defined everywhere on `K⁺(C)`, and every
  object of `I` is acyclic for it."]
theorem hasPointwiseRightDerivedFunctor_and_le_rightAcyclic
    (F : C ⥤ D) [F.Additive] (I : ObjectProperty C)
    (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact) :
    ∃ h : (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasPointwiseRightDerivedFunctor
        (HomotopyCategory.Plus.quasiIso C),
      letI := h
      I ≤ F.rightAcyclic := by
  obtain ⟨hΦ, hderive⟩ := isRightDerivabilityStructure_and_derives_of_adapted F I hI₁ hI₂
  have h := hderive.hasPointwiseRightDerivedFunctor
  refine ⟨h, fun A hA ↦ ?_⟩
  exact hderive.isIso_of_isRightDerivedFunctor _
    ⟨_, termwise_singleFunctor I (zero_mem F I hI₁ hI₂) hA⟩

/-- Let `F : C ⥤ D` be an additive functor between abelian categories with a right derived functor
`RF : D⁺(C) ⥤ D⁺(D)`, and let `I` be a class of objects of `C` as in
`hasPointwiseRightDerivedFunctor_and_le_rightAcyclic`.  Then the objects of `I` are acyclic for
`RF`. -/
@[stacks 05T8, sga "4½ Etat_0 4.2.3.2" "σ right f-acyclic"]
theorem le_rightAcyclic (F : C ⥤ D) [F.Additive]
    [(F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso C)] (I : ObjectProperty C)
    (hI₁ : ∀ X : C, ∃ (Y : C) (_ : I Y) (i : X ⟶ Y), Mono i)
    (hI₂ : ∀ S : ShortComplex C, S.ShortExact → I S.X₁ → I S.X₂ →
      I S.X₃ ∧ (S.map F).ShortExact) :
    I ≤ F.rightAcyclic := by
  obtain ⟨hΦ, hderive⟩ := isRightDerivabilityStructure_and_derives_of_adapted F I hI₁ hI₂
  exact fun A hA ↦ hderive.isIso_of_isRightDerivedFunctor _
    ⟨_, termwise_singleFunctor I (zero_mem F I hI₁ hI₂) hA⟩

end CategoryTheory.Functor

end
