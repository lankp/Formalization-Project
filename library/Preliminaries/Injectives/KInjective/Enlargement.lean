/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/KInjective/Enlargement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Preliminaries.Injectives.Preadditive.Injective.GrothendieckFunctorial

/-!
# Functorial injective enlargement of complexes

## Main definitions

* `DCAG.Injectives.FunctorialInjectiveResolution`: a functorial monomorphism of complexes that is a
  quasi-isomorphism and factors through an injective object in every degree.

## Main results

* `DCAG.Injectives.exists_functorialInjectiveResolution`: it exists in a Grothendieck abelian
  category.
* `DCAG.Injectives.quasiIso_of_shortExact_of_acyclic_X₃`: the first morphism of a short exact
  sequence of complexes is a quasi-isomorphism if the third term is acyclic.
* `DCAG.Injectives.acyclic_of_homotopy_id_zero`: a contractible complex is acyclic.

## References

* [Stacks Project, Tag 079N](https://stacks.math.columbia.edu/tag/079N)
-/

@[expose] public noncomputable section

open CategoryTheory Limits CochainComplex HomComplex

universe w v u

namespace DCAG.Injectives

section General

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- If the third term of a short exact sequence of cochain complexes is acyclic, then the first
morphism is a quasi-isomorphism. -/
lemma quasiIso_of_shortExact_of_acyclic_X₃ {S : ShortComplex (CochainComplex A ℤ)}
    (hS : S.ShortExact) (hX₃ : S.X₃.Acyclic) : QuasiIso S.f := by
  refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ _).2 ?_⟩
  have := (hS.homology_exact₁ (n - 1) n (by simp)).mono_g ((hX₃ _).isZero_homology.eq_of_src _ _)
  have := (hS.homology_exact₂ n).epi_f ((hX₃ n).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

private lemma acyclic_of_isZero_quotient_obj {K : CochainComplex A ℤ}
    (hK : IsZero ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K)) : K.Acyclic :=
  (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic K).1
    (ObjectProperty.prop_of_isZero _ hK)

/-- A complex whose identity is null-homotopic is acyclic. -/
theorem acyclic_of_homotopy_id_zero (K : CochainComplex A ℤ) (h : Homotopy (𝟙 K) 0) : K.Acyclic :=
  acyclic_of_isZero_quotient_obj ((HomotopyCategory.isZero_quotient_obj_iff K).2 ⟨h⟩)

/-- The mapping cocone of an identity is acyclic. -/
private lemma acyclic_mappingCocone_id (Q : CochainComplex A ℤ) : (mappingCocone (𝟙 Q)).Acyclic :=
  acyclic_of_isZero_quotient_obj <| ((CategoryTheory.shiftFunctor _ (-1 : ℤ)).map_isZero <|
    (HomotopyCategory.isZero_quotient_obj_iff _).2 ⟨mappingCone.homotopyToZeroOfId Q⟩).of_iso
      (((HomotopyCategory.quotient A _).commShiftIso (-1 : ℤ)).app _)

/-! ### Mapping cocones -/

variable {K L K₁ L₁ K₂ L₂ : CochainComplex A ℤ} (φ : K ⟶ L) (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)

private lemma mappingCocone_X_hom_ext {T : A} {n : ℤ} {a b : T ⟶ (mappingCocone φ).X n}
    (hfst : a ≫ (mappingCocone.fst φ).f n = b ≫ (mappingCocone.fst φ).f n)
    (hsnd : a ≫ (mappingCocone.snd φ).v n (n - 1) (by lia) =
      b ≫ (mappingCocone.snd φ).v n (n - 1) (by lia)) : a = b := by
  rw [← Category.comp_id a, ← Category.comp_id b, ← mappingCocone.id_X φ n (n - 1) (by lia)]
  simp only [Preadditive.comp_add, reassoc_of% hfst, reassoc_of% hsnd]

private lemma mappingCocone_X_hom_ext' {T : A} {n : ℤ} {a b : (mappingCocone φ).X n ⟶ T}
    (hinl : (mappingCocone.inl φ).v n n (add_zero n) ≫ a =
      (mappingCocone.inl φ).v n n (add_zero n) ≫ b)
    (hinr : (mappingCocone.inr φ).1.v (n - 1) n (by lia) ≫ a =
      (mappingCocone.inr φ).1.v (n - 1) n (by lia) ≫ b) : a = b := by
  rw [← Category.id_comp a, ← Category.id_comp b, ← mappingCocone.id_X φ n (n - 1) (by lia)]
  simp only [Preadditive.add_comp, Category.assoc, hinl, hinr]

private lemma δ_mappingCocone_snd :
    δ (-1) 0 (mappingCocone.snd φ) = -Cochain.ofHom (mappingCocone.fst φ ≫ φ) := by
  have h : mappingCocone.snd φ =
      mappingCocone.descCochain φ (0 : Cochain K L (-1)) (Cochain.ofHom (𝟙 L)) (by lia) := by
    ext p q hpq
    obtain rfl : q = p - 1 := by lia
    exact mappingCocone_X_hom_ext' φ (by simp) (by simp)
  conv_lhs => rw [h]
  rw [mappingCocone.δ_descCochain _ _ _ _ 1 (by lia)]
  simp [Cochain.ofHom_comp]

variable {φ₁ φ₂} (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)

private lemma mappingConeMap_f_fst (comm : φ₁ ≫ b = a ≫ φ₂) (n : ℤ) :
    (mappingCone.map φ₁ φ₂ a b comm).f n ≫ (mappingCone.fst φ₂).1.v n (n + 1) rfl =
      (mappingCone.fst φ₁).1.v n (n + 1) rfl ≫ a.f (n + 1) := by
  simp [mappingCone.map, mappingCone.desc_f]

private lemma mappingConeMap_f_snd (comm : φ₁ ≫ b = a ≫ φ₂) (n : ℤ) :
    (mappingCone.map φ₁ φ₂ a b comm).f n ≫ (mappingCone.snd φ₂).v n n (add_zero n) =
      (mappingCone.snd φ₁).v n n (add_zero n) ≫ b.f n := by
  simp [mappingCone.map, mappingCone.desc_f]

/-- The morphism of mapping cocones given by a commutative square. -/
private def mappingCoconeMap (comm : φ₁ ≫ b = a ≫ φ₂) : mappingCocone φ₁ ⟶ mappingCocone φ₂ :=
  mappingCocone.lift φ₂ (mappingCocone.fst φ₁ ≫ a)
    ((mappingCocone.snd φ₁).comp (Cochain.ofHom b) (add_zero _)) (by
      rw [δ_comp_ofHom, δ_mappingCocone_snd, Cochain.neg_comp, ← Cochain.ofHom_comp,
        Category.assoc, Category.assoc, comm, neg_add_cancel])

@[reassoc]
private lemma mappingCoconeMap_f_fst (comm : φ₁ ≫ b = a ≫ φ₂) (n : ℤ) :
    (mappingCoconeMap a b comm).f n ≫ (mappingCocone.fst φ₂).f n =
      (mappingCocone.fst φ₁).f n ≫ a.f n := by
  simp [mappingCoconeMap]

@[reassoc]
private lemma mappingCoconeMap_f_snd (comm : φ₁ ≫ b = a ≫ φ₂) (n : ℤ) :
    (mappingCoconeMap a b comm).f n ≫ (mappingCocone.snd φ₂).v n (n - 1) (by lia) =
      (mappingCocone.snd φ₁).v n (n - 1) (by lia) ≫ b.f (n - 1) := by
  simp [mappingCoconeMap]

end General

section Construction

variable (C : Type u) [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

open FunctorialEmbedding

/-! ### The complex `J(M)` of injective objects -/

/-- The functor to the complex of the injective objects `I(Mⁿ)` with zero differential. -/
private def embeddingComplex : CochainComplex C ℤ ⥤ CochainComplex C ℤ where
  obj M := { X n := (embedding C).obj (M.X n), d _ _ := 0 }
  map f := { f n := (embedding C).map (f.f n) }

/-- The complex `J(M)`: the cone of the identity of `I(M)`, with terms `I(Mⁿ⁺¹) ⊞ I(Mⁿ)`. -/
private abbrev injectiveCone (M : CochainComplex C ℤ) : CochainComplex C ℤ :=
  mappingCone (𝟙 ((embeddingComplex C).obj M))

/-- The functoriality of `J(M)`. -/
private abbrev injectiveConeMap {M N : CochainComplex C ℤ} (f : M ⟶ N) :
    injectiveCone C M ⟶ injectiveCone C N :=
  mappingCone.map _ _ ((embeddingComplex C).map f) ((embeddingComplex C).map f) (by simp)

private lemma injectiveConeMap_id (M : CochainComplex C ℤ) : injectiveConeMap C (𝟙 M) = 𝟙 _ := by
  simp [injectiveConeMap, mappingCone.map_id]

private lemma injectiveConeMap_comp {M N P : CochainComplex C ℤ} (f : M ⟶ N) (g : N ⟶ P) :
    injectiveConeMap C (f ≫ g) = injectiveConeMap C f ≫ injectiveConeMap C g := by
  simp [injectiveConeMap, ← mappingCone.map_comp]

/-- The morphisms `Mⁿ ⟶ I(Mⁿ)`. -/
private def embeddingCochain (M : CochainComplex C ℤ) :
    Cochain M ((embeddingComplex C).obj M) 0 :=
  Cochain.ofHoms fun n ↦ (unit C).app (M.X n)

private lemma embeddingCochain_v (M : CochainComplex C ℤ) (n : ℤ) :
    (embeddingCochain C M).v n n (add_zero n) = (unit C).app (M.X n) :=
  Cochain.ofHoms_v (G := (embeddingComplex C).obj M) (fun n ↦ (unit C).app (M.X n)) n

private lemma embeddingCochain_v_comp {M N : CochainComplex C ℤ} (f : M ⟶ N) (n : ℤ) :
    (embeddingCochain C M).v n n (add_zero n) ≫ ((embeddingComplex C).map f).f n =
      f.f n ≫ (embeddingCochain C N).v n n (add_zero n) :=
  (congrArg (· ≫ _) (embeddingCochain_v C M n)).trans
    (((unit C).naturality (f.f n)).symm.trans (congrArg _ (embeddingCochain_v C N n).symm))

/-- The morphism `u : M ⟶ J(M)`. -/
private def injectiveConeι (M : CochainComplex C ℤ) : M ⟶ injectiveCone C M :=
  mappingCone.lift _ (Cocycle.mk (-δ 0 1 (embeddingCochain C M)) 2 rfl (by simp [δ_δ]))
    (embeddingCochain C M) (by simp)

private lemma injectiveConeι_f_fst (M : CochainComplex C ℤ) (n : ℤ) :
    (injectiveConeι C M).f n ≫ (mappingCone.fst (𝟙 _)).1.v n (n + 1) rfl =
      M.d n (n + 1) ≫ (embeddingCochain C M).v (n + 1) (n + 1) (add_zero _) := by
  have h : ((embeddingComplex C).obj M).d n (n + 1) = 0 := rfl
  rw [injectiveConeι, mappingCone.lift_f_fst_v, Cocycle.mk_coe, Cochain.neg_v,
    δ_v 0 1 rfl _ n (n + 1) rfl n (n + 1) (by lia) rfl, h]
  simp

private lemma injectiveConeι_f_snd (M : CochainComplex C ℤ) (n : ℤ) :
    (injectiveConeι C M).f n ≫ (mappingCone.snd (𝟙 _)).v n n (add_zero n) =
      (embeddingCochain C M).v n n (add_zero n) :=
  mappingCone.lift_f_snd_v _ _ _ _ n n _

private lemma injectiveConeι_naturality {M N : CochainComplex C ℤ} (f : M ⟶ N) :
    injectiveConeι C M ≫ injectiveConeMap C f = f ≫ injectiveConeι C N := by
  ext n
  refine mappingCone.ext_to _ n (n + 1) rfl ?_ ?_
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      injectiveConeι_f_fst, mappingConeMap_f_fst, ← Category.assoc, injectiveConeι_f_fst,
      f.comm_assoc, Category.assoc, embeddingCochain_v_comp]
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      injectiveConeι_f_snd, mappingConeMap_f_snd, ← Category.assoc, injectiveConeι_f_snd,
      embeddingCochain_v_comp]

private instance (M : CochainComplex C ℤ) (n : ℤ) : Injective ((injectiveCone C M).X n) := by
  have (X : C) : Injective ((embedding.{w} C).obj X) := injective_embedding_obj C X
  exact Injective.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod
      (𝟙 ((embeddingComplex C).obj M)) n (n + 1) rfl).symm
    (inferInstanceAs (Injective ((embedding C).obj (M.X (n + 1)) ⊞ (embedding C).obj (M.X n))))

private instance (M : CochainComplex C ℤ) : Mono (injectiveConeι C M) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    have h : Mono ((injectiveConeι C M).f n ≫ (mappingCone.snd (𝟙 _)).v n n (add_zero n)) := by
      rw [injectiveConeι_f_snd, embeddingCochain_v]
      exact mono_unit_app C (M.X n)
    mono_of_mono _ ((mappingCone.snd (𝟙 _)).v n n (add_zero n))

/-! ### The enlargement `N(M)` -/

/-- The complex `N(M)`: the mapping cocone of `J(M) ⟶ J(M) / M`. -/
private abbrev enlargement (M : CochainComplex C ℤ) : CochainComplex C ℤ :=
  mappingCocone (cokernel.π (injectiveConeι C M))

/-- The functoriality of `N(M)`. -/
private def enlargementMap {M N : CochainComplex C ℤ} (f : M ⟶ N) :
    enlargement C M ⟶ enlargement C N :=
  mappingCoconeMap (injectiveConeMap C f)
    (cokernel.map _ _ f _ (injectiveConeι_naturality C f)) (by simp)

private lemma enlargementMap_id (M : CochainComplex C ℤ) : enlargementMap C (𝟙 M) = 𝟙 _ := by
  ext n
  refine mappingCocone_X_hom_ext _ ?_ ?_
  · simp [enlargementMap, mappingCoconeMap_f_fst, injectiveConeMap_id]
  · simp [enlargementMap, mappingCoconeMap_f_snd, injectiveConeMap_id]

private lemma enlargementMap_comp {M N P : CochainComplex C ℤ} (f : M ⟶ N) (g : N ⟶ P) :
    enlargementMap C (f ≫ g) = enlargementMap C f ≫ enlargementMap C g := by
  ext n
  refine mappingCocone_X_hom_ext _ ?_ ?_
  · simp [enlargementMap, mappingCoconeMap_f_fst, mappingCoconeMap_f_fst_assoc,
      injectiveConeMap_comp]
  · rw [HomologicalComplex.comp_f, Category.assoc, enlargementMap, enlargementMap, enlargementMap,
      mappingCoconeMap_f_snd, mappingCoconeMap_f_snd, mappingCoconeMap_f_snd_assoc,
      ← HomologicalComplex.comp_f]
    refine congrArg (fun q ↦ _ ≫ HomologicalComplex.Hom.f q (n - 1)) ?_
    rw [← cancel_epi (cokernel.π _)]
    simp [injectiveConeMap_comp]

/-- The morphism `j : M ⟶ N(M)`. -/
private def enlargementι (M : CochainComplex C ℤ) : M ⟶ enlargement C M :=
  mappingCocone.lift _ (injectiveConeι C M) 0 (by simp)

private lemma enlargementι_f_fst (M : CochainComplex C ℤ) (n : ℤ) :
    (enlargementι C M).f n ≫ (mappingCocone.fst _).f n = (injectiveConeι C M).f n :=
  mappingCocone.lift_f_fst_f _ _ _ _ n

private lemma enlargementι_f_snd (M : CochainComplex C ℤ) (n : ℤ) :
    (enlargementι C M).f n ≫ (mappingCocone.snd _).v n (n - 1) (by lia) = 0 :=
  (mappingCocone.lift_f_snd_v _ _ _ _ n (n - 1) (by lia)).trans (Cochain.zero_v ..)

private lemma enlargementι_naturality {M N : CochainComplex C ℤ} (f : M ⟶ N) :
    f ≫ enlargementι C N = enlargementι C M ≫ enlargementMap C f := by
  ext n
  refine mappingCocone_X_hom_ext _ ?_ ?_
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      enlargementι_f_fst, enlargementMap, mappingCoconeMap_f_fst, ← Category.assoc,
      enlargementι_f_fst, ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
      injectiveConeι_naturality]
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      enlargementι_f_snd, enlargementMap, mappingCoconeMap_f_snd, ← Category.assoc,
      enlargementι_f_snd, comp_zero, zero_comp]

private lemma injectiveConeι_f_inl (M : CochainComplex C ℤ) (n : ℤ) :
    (injectiveConeι C M).f n ≫ (mappingCocone.inl _).v n n (add_zero n) =
      (enlargementι C M).f n :=
  mappingCocone_X_hom_ext _ (by simp [enlargementι_f_fst]) (by simp [enlargementι_f_snd])

private instance (M : CochainComplex C ℤ) (n : ℤ) : Mono ((enlargementι C M).f n) :=
  have : Mono ((injectiveConeι C M).f n) :=
    (HomologicalComplex.eval C (ComplexShape.up ℤ) n).map_mono (injectiveConeι C M)
  mono_of_mono_fac (enlargementι_f_fst C M n)

end Construction

section Exactness

variable {A : Type u} [Category.{v} A] [Abelian A] {S : ShortComplex (CochainComplex A ℤ)}

/-- For a short exact sequence `0 ⟶ M ⟶ J ⟶ Q ⟶ 0`, the sequence from `M` to the mapping cocone of
`J ⟶ Q` and to the mapping cocone of the identity of `Q` is short exact in every degree. -/
private lemma shortExact_mappingCocone (hS : S.ShortExact) (n : ℤ)
    {ι : S.X₁.X n ⟶ (mappingCocone S.g).X n}
    {π : (mappingCocone S.g).X n ⟶ (mappingCocone (𝟙 S.X₃)).X n} (w : ι ≫ π = 0)
    (hι₁ : ι ≫ (mappingCocone.fst S.g).f n = S.f.f n)
    (hι₂ : ι ≫ (mappingCocone.snd S.g).v n (n - 1) (by lia) = 0)
    (hπ₁ : π ≫ (mappingCocone.fst _).f n = (mappingCocone.fst S.g).f n ≫ S.g.f n)
    (hπ₂ : π ≫ (mappingCocone.snd _).v n (n - 1) (by lia) =
      (mappingCocone.snd S.g).v n (n - 1) (by lia)) : (ShortComplex.mk ι π w).ShortExact := by
  have hSn := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS n
  have := hSn.mono_f
  have : Mono (S.f.f n) := hSn.mono_f
  have : Epi (S.g.f n) := hSn.epi_g
  have : Mono ι := mono_of_mono_fac hι₁
  have : Epi π := by
    refine ⟨fun s t h ↦ mappingCocone_X_hom_ext' _ ?_ ?_⟩
    · have : (mappingCocone.inl S.g).v n n (add_zero n) ≫ π =
          S.g.f n ≫ (mappingCocone.inl (𝟙 S.X₃)).v n n (add_zero n) :=
        mappingCocone_X_hom_ext _ (by simp [hπ₁]) (by simp [hπ₂])
      rw [← cancel_epi (S.g.f n), ← reassoc_of% this, h, reassoc_of% this]
    · have : (mappingCocone.inr S.g).1.v (n - 1) n (by lia) ≫ π =
          (mappingCocone.inr (𝟙 S.X₃)).1.v (n - 1) n (by lia) :=
        mappingCocone_X_hom_ext _ (by simp [hπ₁]) (by simp [hπ₂])
      rw [← this, Category.assoc, h, Category.assoc]
  refine .mk' (ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun k hk ↦ ?_))
    ‹_› ‹_›
  have h₁ : (k ≫ (mappingCocone.fst S.g).f n) ≫ S.g.f n = 0 := by
    rw [Category.assoc, ← hπ₁, reassoc_of% hk, zero_comp]
  have h₂ : k ≫ (mappingCocone.snd S.g).v n (n - 1) (by lia) = 0 := by
    rw [← hπ₂, reassoc_of% hk, zero_comp]
  exact ⟨hSn.exact.lift _ h₁, mappingCocone_X_hom_ext _
    (by rw [Category.assoc, hι₁]; exact hSn.exact.lift_f _ h₁)
    (by rw [Category.assoc, hι₂, comp_zero, h₂])⟩

/-- For a short exact sequence `0 ⟶ M ⟶ J ⟶ Q ⟶ 0`, the morphism from `M` to the mapping cocone of
`J ⟶ Q` is a quasi-isomorphism. -/
private lemma quasiIso_mappingCocone_lift (hS : S.ShortExact) :
    QuasiIso (mappingCocone.lift S.g S.f 0 (by simp)) := by
  let ι := mappingCocone.lift S.g S.f 0 (by simp)
  let π : mappingCocone S.g ⟶ mappingCocone (𝟙 S.X₃) := mappingCoconeMap S.g (𝟙 _) rfl
  have hπ₁ (n : ℤ) : π.f n ≫ (mappingCocone.fst _).f n = (mappingCocone.fst S.g).f n ≫ S.g.f n :=
    mappingCoconeMap_f_fst _ _ _ n
  have hπ₂ (n : ℤ) : π.f n ≫ (mappingCocone.snd _).v n (n - 1) (by lia) =
      (mappingCocone.snd S.g).v n (n - 1) (by lia) :=
    (mappingCoconeMap_f_snd _ _ _ n).trans (Category.comp_id _)
  have hι₁ (n : ℤ) : ι.f n ≫ (mappingCocone.fst S.g).f n = S.f.f n := by simp [ι]
  have hι₂ (n : ℤ) : ι.f n ≫ (mappingCocone.snd S.g).v n (n - 1) (by lia) = 0 := by simp [ι]
  have w : ι ≫ π = 0 := by
    ext n
    refine mappingCocone_X_hom_ext _ ?_ ?_
    · rw [HomologicalComplex.comp_f, Category.assoc, hπ₁, reassoc_of% hι₁,
        ← HomologicalComplex.comp_f, S.zero, HomologicalComplex.zero_f, HomologicalComplex.zero_f,
        zero_comp]
    · simp [hπ₂, hι₂]
  exact quasiIso_of_shortExact_of_acyclic_X₃ (S := ShortComplex.mk ι π w)
    (HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ shortExact_mappingCocone hS n
      (congrArg (HomologicalComplex.Hom.f · n) w) (hι₁ n) (hι₂ n) (hπ₁ n) (hπ₂ n))
    (acyclic_mappingCocone_id _)

end Exactness

/-- A functorial injective enlargement of cochain complexes: an endofunctor `N` and a natural
morphism `j : M ⟶ N(M)` that is a monomorphism in every degree and a quasi-isomorphism, such that
`Mⁿ ⟶ N(M)ⁿ` factors through an injective subobject of `N(M)ⁿ` for every `n`. -/
structure FunctorialInjectiveResolution (C : Type u) [Category.{v} C] [Abelian C] where
  /-- The functor `N`. -/
  functor : CochainComplex C ℤ ⥤ CochainComplex C ℤ
  /-- The natural morphism `j`. -/
  inclusion : Functor.id (CochainComplex C ℤ) ⟶ functor
  /-- It is a monomorphism in every degree. -/
  mono_f : ∀ (M : CochainComplex C ℤ) (n : ℤ), Mono ((inclusion.app M).f n)
  /-- It is a quasi-isomorphism. -/
  quasiIso : ∀ M : CochainComplex C ℤ, QuasiIso (inclusion.app M)
  /-- It factors through an injective subobject in every degree. -/
  factors_through_injective_subobject :
    ∀ (M : CochainComplex C ℤ) (n : ℤ),
      ∃ (I : C), Injective I ∧
        ∃ (toI : M.X n ⟶ I) (into : I ⟶ (functor.obj M).X n),
          Mono into ∧ toI ≫ into = (inclusion.app M).f n

/-- A Grothendieck abelian category has a functorial injective enlargement of cochain complexes. -/
@[stacks 079N]
theorem exists_functorialInjectiveResolution (C : Type u) [Category.{v} C] [Abelian C]
    [IsGrothendieckAbelian.{w} C] : Nonempty (FunctorialInjectiveResolution C) :=
  ⟨{ functor := {
        obj := enlargement C
        map := enlargementMap C
        map_id := enlargementMap_id C
        map_comp := enlargementMap_comp C }
     inclusion := {
        app := enlargementι C
        naturality _ _ := enlargementι_naturality C }
     mono_f _ _ := inferInstanceAs (Mono ((enlargementι C _).f _))
     quasiIso M := quasiIso_mappingCocone_lift
       (S := .mk _ _ (cokernel.condition (injectiveConeι C M)))
       (.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance)
     factors_through_injective_subobject M n := ⟨(injectiveCone C M).X n, inferInstance, _, _,
       mono_of_mono_fac (mappingCocone.inl_v_fst_f _ n), injectiveConeι_f_inl C M n⟩ }⟩

end DCAG.Injectives
