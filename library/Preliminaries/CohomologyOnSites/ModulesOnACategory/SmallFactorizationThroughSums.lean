/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/SmallFactorizationThroughSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.ModulesOnACategory.SmallNonzeroMaps
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.SmallRepresentatives
public import Preliminaries.ModulesOnSites.DerivedCountableCoproducts
import Preliminaries.Tags.StacksAttribute

/-!
# Morphisms from a small object to a countable direct sum

Let `C` be a category with the chaotic topology and `O` a presheaf of rings on `C`. Every section of
a direct sum of complexes is a finite sum of sections of the summands. A morphism of `D(O)` from a
small object to a countable direct sum therefore factors through a direct sum of small objects.

## Main results

* `DCAG.ModulesOnACategory.QuasiCoherentEquivalence.exists_small_model_of_hom`: a morphism from a
  small object to a complex is given by a morphism from a small complex.
* `QuasiCoherentEquivalence.exists_factorization_of_sum_of_derivedObjectSize_le`:
  the factorization.

## References

* [Stacks Project, Tag 0GYZ](https://stacks.math.columbia.edu/tag/0GYZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.ModulesOnACategory.QuasiCoherentEquivalence

universe w u v r

variable {C : Type u} [Category.{v} C] (O : Cᵒᵖ ⥤ RingCat.{r})

variable {J : Type} [DecidableEq J]
  (M : J → CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) [HasCoproduct M]

/-- The projection of a coproduct onto one of its summands. -/
def sigmaProj (n : J) : (∐ M) ⟶ M n := Limits.Sigma.desc (Pi.single n (𝟙 (M n)))

/-- The projection onto a summand is a retraction of that summand's inclusion. -/
@[reassoc (attr := simp)]
lemma sigma_ι_sigmaProj_self (n : J) :
    Limits.Sigma.ι M n ≫ sigmaProj.{w} O M n = 𝟙 (M n) := by
  rw [sigmaProj, Limits.Sigma.ι_comp_desc, Pi.single_eq_same]

/-- The projection onto a summand kills the inclusion of a different summand. -/
@[reassoc]
lemma sigma_ι_sigmaProj_of_ne {m n : J} (h : m ≠ n) :
    Limits.Sigma.ι M m ≫ sigmaProj.{w} O M n = 0 := by
  rw [sigmaProj, Limits.Sigma.ι_comp_desc, Pi.single_eq_of_ne h]

omit [DecidableEq J] in
/-- A subcomplex of a coproduct that contains the images of the summands is the coproduct. -/
theorem mem_of_sigma_ι_mem (N : ComplexSubmodule.{w} (∐ M))
    (hN : ∀ (n : J) (i : ℤ) (X : Cᵒᵖ) (y : ((M n).X i).obj X),
      ((Limits.Sigma.ι M n).f i).app X y ∈ (N.obj i).obj X)
    (i : ℤ) (X : Cᵒᵖ) (x : ((∐ M).X i).obj X) : x ∈ (N.obj i).obj X := by
  have hfac : ∀ n : J, ∃ t : M n ⟶ N.toComplex, t ≫ N.ι = Limits.Sigma.ι M n := fun n ↦
    exists_hom_of_sectionwise_mem_range.{w} (Limits.Sigma.ι M n) N.ι
      (fun i X y ↦ ⟨⟨_, hN n i X y⟩, rfl⟩)
  choose t ht using hfac
  have hid : Limits.Sigma.desc t ≫ N.ι = 𝟙 (∐ M) :=
    Limits.Sigma.hom_ext _ _ (fun n ↦ by
      rw [← Category.assoc, Limits.Sigma.ι_comp_desc, ht n, Category.comp_id])
  have h2 : ((Limits.Sigma.desc t ≫ N.ι).f i).app X x = x :=
    congrArg (fun φ : (∐ M) ⟶ (∐ M) ↦ ((φ.f i).app X) x) hid
  rw [← h2]
  exact (((Limits.Sigma.desc t).f i).app X x).property

/-! ### Decomposing a section of a coproduct into its components -/

/-- A section of a summand is the component of its image in the coproduct. -/
lemma sigmaProj_sigma_ι_self (n : J) (i : ℤ) (X : Cᵒᵖ) (y : ((M n).X i).obj X) :
    ((sigmaProj.{w} O M n).f i).app X (((Limits.Sigma.ι M n).f i).app X y) = y := by
  exact congrArg (fun φ : M n ⟶ M n ↦ ((φ.f i).app X) y) (sigma_ι_sigmaProj_self.{w} O M n)

/-- The other components of the image are zero. -/
lemma sigmaProj_sigma_ι_of_ne {m n : J} (h : n ≠ m) (i : ℤ) (X : Cᵒᵖ)
    (y : ((M n).X i).obj X) :
    ((sigmaProj.{w} O M m).f i).app X (((Limits.Sigma.ι M n).f i).app X y) = 0 := by
  exact congrArg (fun φ : M n ⟶ M m ↦ ((φ.f i).app X) y) (sigma_ι_sigmaProj_of_ne.{w} O M h)

/-- If a section is the sum of its components with index in `s`, then its other components are
zero. -/
lemma sigmaProj_eq_zero_of_notMem {s : Finset J} {i : ℤ} {X : Cᵒᵖ}
    {x : ((∐ M).X i).obj X}
    (hx : x = ∑ n ∈ s, ((Limits.Sigma.ι M n).f i).app X
      (((sigmaProj.{w} O M n).f i).app X x))
    {m : J} (hm : m ∉ s) : ((sigmaProj.{w} O M m).f i).app X x = 0 := by
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_eq_zero (fun n hn ↦ ?_)
  exact sigmaProj_sigma_ι_of_ne.{w} O M (fun hnm ↦ hm (by subst hnm; exact hn)) i X _

/-- If a section is the sum of its components with index in `s`, then also of those in any larger
set. -/
lemma sigma_sum_eq_of_subset {s t : Finset J} (hst : s ⊆ t) {i : ℤ} {X : Cᵒᵖ}
    {x : ((∐ M).X i).obj X}
    (hx : x = ∑ n ∈ s, ((Limits.Sigma.ι M n).f i).app X
      (((sigmaProj.{w} O M n).f i).app X x)) :
    x = ∑ n ∈ t, ((Limits.Sigma.ι M n).f i).app X
      (((sigmaProj.{w} O M n).f i).app X x) := by
  refine hx.trans (Finset.sum_subset hst (fun n _ hn ↦ ?_))
  rw [sigmaProj_eq_zero_of_notMem.{w} O M hx hn, map_zero]

omit [DecidableEq J] in
/-- The inclusion of a summand commutes with the differentials. -/
lemma sigma_ι_d_apply (n : J) (i j : ℤ) (X : Cᵒᵖ) (z : ((M n).X i).obj X) :
    (((∐ M).d i j).app X) ((((Limits.Sigma.ι M n).f i).app X) z) =
      (((Limits.Sigma.ι M n).f j).app X) ((((M n).d i j).app X) z) := by
  exact congrArg (fun φ : (M n).X i ⟶ (∐ M).X j ↦ (φ.app X) z)
    ((Limits.Sigma.ι M n).comm i j)

/-- The projection to a summand commutes with the differentials. -/
lemma sigmaProj_d_apply (n : J) (i j : ℤ) (X : Cᵒᵖ) (x : ((∐ M).X i).obj X) :
    (((M n).d i j).app X) ((((sigmaProj.{w} O M n).f i).app X) x) =
      (((sigmaProj.{w} O M n).f j).app X) ((((∐ M).d i j).app X) x) := by
  exact congrArg (fun φ : (∐ M).X i ⟶ (M n).X j ↦ (φ.app X) x)
    ((sigmaProj.{w} O M n).comm i j)

/-- The sections of `∐ M` in degree `i` that are finite sums of their components. -/
def decompPresheafSubmodule (i : ℤ) : ((∐ M).X i).Submodule where
  obj X :=
    { carrier := {x | ∃ s : Finset J, x = ∑ n ∈ s,
        ((Limits.Sigma.ι M n).f i).app X (((sigmaProj.{w} O M n).f i).app X x)}
      zero_mem' := ⟨∅, by simp⟩
      add_mem' := by
        rintro x y ⟨s, hs⟩ ⟨t, ht⟩
        have hs' := sigma_sum_eq_of_subset.{w} O M (Finset.subset_union_left (s₂ := t)) hs
        have ht' := sigma_sum_eq_of_subset.{w} O M (Finset.subset_union_right (s₁ := s)) ht
        exact ⟨s ∪ t, (congrArg₂ (· + ·) hs' ht').trans (by simp [Finset.sum_add_distrib])⟩
      smul_mem' := by
        rintro c x ⟨s, hs⟩
        exact ⟨s, (congrArg (c • ·) hs).trans (by simp [Finset.smul_sum])⟩ }
  map := by
    rintro X Y f x ⟨s, hs⟩
    refine ⟨s, ?_⟩
    simp only [PresheafOfModules.restrictₛₗ_apply]
    have h := congrArg (fun z ↦ ((∐ M).X i).map f z) hs
    simp only [map_sum] at h
    refine h.trans (Finset.sum_congr rfl (fun n _ ↦ ?_))
    rw [PresheafOfModules.naturality_apply, PresheafOfModules.naturality_apply]

/-- A section is in this submodule if and only if it is a finite sum of its components. -/
lemma mem_decompPresheafSubmodule (i : ℤ) (X : Cᵒᵖ) (x : ((∐ M).X i).obj X) :
    x ∈ (decompPresheafSubmodule.{w} O M i).obj X ↔
      ∃ s : Finset J, x = ∑ n ∈ s, ((Limits.Sigma.ι M n).f i).app X
        (((sigmaProj.{w} O M n).f i).app X x) := Iff.rfl

/-- The subcomplex of `∐ M` of the sections that are finite sums of their components. -/
def decompSubmodule : ComplexSubmodule.{w} (∐ M) where
  obj i := decompPresheafSubmodule.{w} O M i
  d_mem i j X x hx := by
    rw [mem_decompPresheafSubmodule] at hx
    rw [mem_decompPresheafSubmodule]
    obtain ⟨s, hs⟩ := hx
    refine ⟨s, ?_⟩
    have h := congrArg (fun z ↦ (((∐ M).d i j).app X) z) hs
    simp only [map_sum] at h
    refine h.trans (Finset.sum_congr rfl (fun n _ ↦ ?_))
    rw [sigma_ι_d_apply.{w} O M, sigmaProj_d_apply.{w} O M]

/-- Every section of a coproduct of complexes is a finite sum of its components. -/
theorem exists_finset_sum_sigma_components (i : ℤ) (X : Cᵒᵖ) (x : ((∐ M).X i).obj X) :
    ∃ s : Finset J, x = ∑ n ∈ s, ((Limits.Sigma.ι M n).f i).app X
      (((sigmaProj.{w} O M n).f i).app X x) := by
  rw [← mem_decompPresheafSubmodule]
  refine mem_of_sigma_ι_mem.{w} O M (decompSubmodule.{w} O M) (fun n i X y ↦ ?_) i X x
  rw [show (decompSubmodule.{w} O M).obj i = decompPresheafSubmodule.{w} O M i from rfl,
    mem_decompPresheafSubmodule]
  exact ⟨{n}, by rw [Finset.sum_singleton, sigmaProj_sigma_ι_self.{w} O M]⟩

/-! ### Coproducts of monomorphisms -/

section MonoSigmaMap

variable {A B : J → CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}
  [HasCoproduct A] [HasCoproduct B]

/-- The projections commute with a coproduct of morphisms. -/
lemma sigmaMap_comp_sigmaProj (φ : ∀ n, A n ⟶ B n) (m : J) :
    Limits.Sigma.map φ ≫ sigmaProj.{w} O B m = sigmaProj.{w} O A m ≫ φ m := by
  refine Limits.Sigma.hom_ext _ _ (fun n ↦ ?_)
  rw [← Category.assoc, Limits.Sigma.ι_map, Category.assoc]
  by_cases h : n = m
  · subst h
    rw [sigma_ι_sigmaProj_self.{w} O B, sigma_ι_sigmaProj_self_assoc.{w} O A, Category.comp_id]
  · rw [sigma_ι_sigmaProj_of_ne.{w} O B h, sigma_ι_sigmaProj_of_ne_assoc.{w} O A h,
      comp_zero, zero_comp]

omit [DecidableEq J] in
/-- The inclusion of a summand followed by a coproduct of maps. -/
@[reassoc]
lemma sigma_ι_comp_sigmaMap (φ : ∀ n, A n ⟶ B n) (n : J) :
    Limits.Sigma.ι A n ≫ Limits.Sigma.map φ = φ n ≫ Limits.Sigma.ι B n := by
  simp

omit [DecidableEq J] in
/-- A coproduct of degreewise monomorphisms of complexes is a monomorphism. -/
lemma mono_sigmaMap (φ : ∀ n, A n ⟶ B n) (hφ : ∀ (n : J) (i : ℤ), Mono ((φ n).f i)) :
    Mono (Limits.Sigma.map φ) := by
  classical
  refine HomologicalComplex.mono_of_mono_f _ (fun i ↦ ?_)
  refine PresheafOfModules.mono_of_injective (fun X ↦ ?_)
  rw [injective_iff_map_eq_zero]
  intro y hy
  have hcomp : ∀ m : J, ((φ m).f i).app X (((sigmaProj.{w} O A m).f i).app X y) = 0 := by
    intro m
    have h := congrArg (fun ψ : (∐ A) ⟶ B m ↦ ((ψ.f i).app X) y)
      (sigmaMap_comp_sigmaProj.{w} O φ m)
    exact h.symm.trans (by
      change ((sigmaProj.{w} O B m).f i).app X (((Limits.Sigma.map φ).f i).app X y) = 0
      rw [hy, map_zero])
  have hzero : ∀ m : J, ((sigmaProj.{w} O A m).f i).app X y = 0 := by
    intro m
    have := hφ m i
    exact (injective_iff_map_eq_zero _).1
      (PresheafOfModules.injective_of_mono ((φ m).f i) X) _ (hcomp m)
  obtain ⟨s, hs⟩ := exists_finset_sum_sigma_components.{w} O A i X y
  rw [hs]
  exact Finset.sum_eq_zero (fun n _ ↦ by rw [hzero n, map_zero])

end MonoSigmaMap

/-! ### Factorization through the images of the components -/

section Factorization

variable {K : J → CochainComplex (PresheafOfModules.{max u v r w} O) ℤ} [HasCoproduct K]
  {S : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}

/-- The image of a component of a morphism to a coproduct of complexes. -/
def componentImage (c : S ⟶ ∐ K) (n : J) : ComplexSubmodule.{w} (K n) :=
  imageComplexSubmodule.{w} (c ≫ sigmaProj.{w} O K n)

/-- A morphism to a coproduct of complexes factors through the coproduct of the images of its
components. -/
theorem exists_factorization_componentImage (c : S ⟶ ∐ K) :
    ∃ β : S ⟶ ∐ (fun n ↦ (componentImage.{w} O c n).toComplex),
      β ≫ Limits.Sigma.map (fun n ↦ (componentImage.{w} O c n).ι) = c := by
  have hmono : Mono (Limits.Sigma.map (fun n ↦ (componentImage.{w} O c n).ι)) :=
    mono_sigmaMap.{w} O _ (fun n i ↦ by
      rw [ComplexSubmodule.ι_f]
      exact PresheafOfModules.mono_of_injective (fun X ↦ Subtype.val_injective))
  refine exists_hom_of_sectionwise_mem_range.{w} c _ (fun i X x ↦ ?_)
  have hmem : ∀ n : J, (((sigmaProj.{w} O K n).f i).app X) (((c.f i).app X) x) ∈
      ((componentImage.{w} O c n).obj i).obj X := fun n ↦ ⟨x, rfl⟩
  obtain ⟨s, hs⟩ := exists_finset_sum_sigma_components.{w} O K i X (((c.f i).app X) x)
  refine ⟨∑ n ∈ s,
    ((Limits.Sigma.ι (fun m ↦ (componentImage.{w} O c m).toComplex) n).f i).app X
      ⟨_, hmem n⟩, ?_⟩
  rw [map_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun n _ ↦ ?_)) hs.symm
  exact congrArg
    (fun ψ : (componentImage.{w} O c n).toComplex ⟶ (∐ K) ↦
      ((ψ.f i).app X) (⟨_, hmem n⟩ : ((componentImage.{w} O c n).toComplex.X i).obj X))
    (sigma_ι_comp_sigmaMap.{w} O (fun m ↦ (componentImage.{w} O c m).ι) n)

end Factorization

/-! ### Coproducts in the derived category -/

section Derived

/-- The functor to `D(O)` maps a countable coproduct of complexes to a coproduct. -/
def isColimitCofanQSigma (M : ℕ → CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) :
    IsColimit (Cofan.mk (DerivedCategory.Q.obj (∐ M))
      (fun n ↦ DerivedCategory.Q.map (Limits.Sigma.ι M n))) := by
  haveI := DCAG.SheafOfModules.derivedCategoryQ_preservesCountableCoproducts O ℕ
  exact (isColimitMapCoconeCofanMkEquiv DerivedCategory.Q M (Limits.Sigma.ι M))
    (isColimitOfPreserves DerivedCategory.Q (coproductIsCoproduct M))

/-- The image in `D(O)` of a countable coproduct of complexes is the coproduct of the images. -/
def sigmaQIso (M : ℕ → CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) :
    DerivedCategory.Q.obj (∐ M) ≅ ∐ (fun n ↦ DerivedCategory.Q.obj (M n)) :=
  (isColimitCofanQSigma.{w} O M).coconePointUniqueUpToIso
    (coproductIsCoproduct (fun n ↦ DerivedCategory.Q.obj (M n)))

/-- The isomorphism `sigmaQIso` commutes with the inclusions of the summands. -/
@[reassoc]
lemma Q_sigma_ι_comp_sigmaQIso_hom
    (M : ℕ → CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) (n : ℕ) :
    DerivedCategory.Q.map (Limits.Sigma.ι M n) ≫ (sigmaQIso.{w} O M).hom =
      Limits.Sigma.ι (fun m ↦ DerivedCategory.Q.obj (M m)) n := by
  have h := (isColimitCofanQSigma.{w} O M).comp_coconePointUniqueUpToIso_hom
    (coproductIsCoproduct (fun m ↦ DerivedCategory.Q.obj (M m))) ⟨n⟩
  simpa only [Cofan.mk_ι_app, coproductIsCoproduct, Cofan.mk_pt, sigmaQIso] using h

end Derived

/-! ### Morphisms from a small object -/

/-- There is a cardinal `κ`, depending on `C` and `O` only, with the following property. Let `F` be
a complex and `φ : A ⟶ Q(F)` a morphism of `D(O)`. Then `A` is represented by a complex with at most
`max κ |A|` sections on which `φ` is given by a morphism of complexes. -/
theorem exists_small_model_of_hom :
    ∃ κ₀ : Cardinal.{max u v r w}, ∀ (A B : DMod.{w} O) (φ : A ⟶ B)
      (F : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) (e : DerivedCategory.Q.obj F ≅ B),
      ∃ (S : CochainComplex (PresheafOfModules.{max u v r w} O) ℤ) (g : S ⟶ F)
        (θ : DerivedCategory.Q.obj S ≅ A),
        complexSectionSize.{w} O S ≤ max κ₀ (derivedObjectSize.{w} O A) ∧
          θ.hom ≫ φ = DerivedCategory.Q.map g ≫ e.hom := by
  obtain ⟨κ, hκ⟩ := exists_small_quasiIso_subcomplex.{w} O
  refine ⟨κ, fun A B φ F e ↦ ?_⟩
  obtain ⟨A₀, ⟨eA⟩, -⟩ := exists_representative_of_derivedObjectSize.{w} O A
  obtain ⟨E, s, hs, g, hg⟩ := DerivedCategory.right_fac (eA.hom ≫ φ ≫ e.inv)
  obtain ⟨S, j, _, hj, hS⟩ := hκ E A ⟨asIso (DerivedCategory.Q.map s) ≪≫ eA⟩
  have : IsIso (DerivedCategory.Q.map j) := by
    rwa [DerivedCategory.isIso_Q_map_iff_quasiIso]
  refine ⟨S, j ≫ g, asIso (DerivedCategory.Q.map j) ≪≫ asIso (DerivedCategory.Q.map s) ≪≫ eA,
    hS, ?_⟩
  have h : eA.hom ≫ φ = inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map g ≫ e.hom := by
    rw [← Category.assoc, ← hg]
    simp
  simp [h]

/-! ### Morphisms to a countable coproduct -/

variable {O} in
/-- Let `eₙ : Q(Fₙ) ≅ Kₙ`. The isomorphism of `Q(⨁ Fₙ)` with `⨁ Kₙ`. -/
private def sigmaIsoOfModels {K : ℕ → DMod.{w} O}
    {F : ℕ → CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}
    (e : ∀ n, DerivedCategory.Q.obj (F n) ≅ K n) : DerivedCategory.Q.obj (∐ F) ≅ ∐ K :=
  sigmaQIso.{w} O F ≪≫ Limits.Sigma.mapIso e

variable {O} in
/-- The isomorphism `sigmaIsoOfModels` is natural in the complexes. -/
private lemma sigmaQIso_hom_comp_sigmaMap {K : ℕ → DMod.{w} O}
    {F G : ℕ → CochainComplex (PresheafOfModules.{max u v r w} O) ℤ}
    (e : ∀ n, DerivedCategory.Q.obj (F n) ≅ K n) (j : ∀ n, G n ⟶ F n) :
    (sigmaQIso.{w} O G).hom ≫
        Limits.Sigma.map (fun n ↦ DerivedCategory.Q.map (j n) ≫ (e n).hom) =
      DerivedCategory.Q.map (Limits.Sigma.map j) ≫ (sigmaIsoOfModels.{w} e).hom := by
  refine Cofan.IsColimit.hom_ext (isColimitCofanQSigma.{w} O G) _ _ fun n ↦ ?_
  simp only [Cofan.inj, Cofan.mk_ι_app, sigmaIsoOfModels, Iso.trans_hom]
  rw [Q_sigma_ι_comp_sigmaQIso_hom_assoc, Limits.Sigma.ι_map, ← Category.assoc,
    ← DerivedCategory.Q.map_comp, sigma_ι_comp_sigmaMap.{w} O j n, DerivedCategory.Q.map_comp,
    Category.assoc, Category.assoc, Q_sigma_ι_comp_sigmaQIso_hom_assoc, Limits.Sigma.ι_mapIso_hom]

/-- There is a cardinal `κ₀`, depending on `C` and `O` only, such that for every `κ ≥ κ₀` every
morphism from an object of `D(O)` of size at most `κ` to a countable direct sum `⨁ Kₙ` factors
through a direct sum of morphisms `Eₙ ⟶ Kₙ` from objects of size at most `κ`. -/
@[stacks 0GYZ "part (2) for D(O) in place of QC(O)"]
theorem exists_factorization_of_sum_of_derivedObjectSize_le :
    ∃ κ₀ : Cardinal.{max u v r w}, ∀ κ : Cardinal.{max u v r w}, κ₀ ≤ κ →
      ∀ (E : DMod.{w} O) (K : ℕ → DMod.{w} O) (α : E ⟶ ∐ K),
        derivedObjectSize.{w} O E ≤ κ →
        ∃ (E' : ℕ → DMod.{w} O) (f : ∀ n, E' n ⟶ K n) (β : E ⟶ ∐ E'),
          (∀ n, derivedObjectSize.{w} O (E' n) ≤ κ) ∧ α = β ≫ Limits.Sigma.map f := by
  obtain ⟨κ₀, hκ₀⟩ := exists_small_model_of_hom.{w} O
  refine ⟨κ₀, fun κ hκ E K α hE ↦ ?_⟩
  choose F hF _ using fun n : ℕ ↦ exists_representative_of_derivedObjectSize.{w} O (K n)
  let e (n : ℕ) : DerivedCategory.Q.obj (F n) ≅ K n := (hF n).some
  obtain ⟨S, g, θ, hS, hg⟩ := hκ₀ E _ α (∐ F) (sigmaIsoOfModels.{w} e)
  obtain ⟨b, hb⟩ := exists_factorization_componentImage.{w} O g
  refine ⟨fun n ↦ DerivedCategory.Q.obj (componentImage.{w} O g n).toComplex,
    fun n ↦ DerivedCategory.Q.map (componentImage.{w} O g n).ι ≫ (e n).hom,
    θ.inv ≫ DerivedCategory.Q.map b ≫ (sigmaQIso.{w} O _).hom, fun n ↦ ?_, ?_⟩
  · exact (derivedObjectSize_le_complexSectionSize.{w} O _).trans
      ((complexSectionSize_imageComplexSubmodule_le.{w} _).trans (hS.trans (max_le hκ hE)))
  · rw [Category.assoc, Category.assoc, sigmaQIso_hom_comp_sigmaMap.{w} e, Iso.eq_inv_comp, hg,
      ← Category.assoc, ← DerivedCategory.Q.map_comp, hb]

end DCAG.ModulesOnACategory.QuasiCoherentEquivalence

end
