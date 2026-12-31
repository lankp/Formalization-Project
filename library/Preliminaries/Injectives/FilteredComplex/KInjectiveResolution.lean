/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/FilteredComplex/KInjectiveResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Factorizations.CM5b
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.Injectives.KInjective.FunctorialResolution

/-!
# K-injective resolutions of filtered complexes

A filtered complex is a filtered object of the category of complexes, indexed by `ℤᵒᵖ`.

## Main definitions

* `DCAG.Injectives.filtrationQuotientMap`: the morphism `K/FᵖK ⟶ J/FᵖJ` of a morphism of filtered
  complexes.
* `DCAG.Injectives.filtrationSubquotientMap`: the morphism `FᵖK/Fᵖ'K ⟶ FᵖJ/Fᵖ'J` of a morphism of
  filtered complexes.

## Main results

* `DCAG.Injectives.exists_filtered_quasiIso_isKInjective`: a filtered complex in a Grothendieck
  abelian category has a filtered quasi-isomorphism to a filtered complex such that the complex, its
  filtration steps and their quotients are K-injective with injective terms.

## References

* [Stacks Project, Tag 0BKI](https://stacks.math.columbia.edu/tag/0BKI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

universe w' v u

namespace DCAG.Injectives

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The morphism `K/FᵖK ⟶ J/FᵖJ` of a morphism `K ⟶ J` of filtered complexes. -/
noncomputable def filtrationQuotientMap
    {K J : CochainComplex.Filtered A} (f : K ⟶ J) (p : ℤ) :
    cokernel (K.filtration.ι.app (op p)) ⟶
      cokernel (J.filtration.ι.app (op p)) :=
  cokernel.map _ _ (f.natTrans.app (op p)) f.hom (f.comm (op p)).symm

/-- The morphism `FᵖK/Fᵖ'K ⟶ FᵖJ/Fᵖ'J`, for `p ≤ p'`, of a morphism `K ⟶ J` of filtered complexes.
-/
noncomputable def filtrationSubquotientMap
    {K J : CochainComplex.Filtered A} (f : K ⟶ J) {p p' : ℤ} (h : p ≤ p') :
    cokernel (K.filtration.diagram.map (opHomOfLE h)) ⟶
      cokernel (J.filtration.diagram.map (opHomOfLE h)) :=
  cokernel.map _ _ (f.natTrans.app (op p')) (f.natTrans.app (op p))
    (f.natTrans.naturality (opHomOfLE h))

/-! ### Contractible complexes -/

/-- Let `α : K ⟶ L` be a monomorphism in every degree and `I` a complex of injective objects. If
`γ : K ⟶ I` is homotopic to `α ≫ β₀`, then `γ = α ≫ β` for some `β`. -/
private lemma exists_comp_eq_of_homotopy {K L I : CochainComplex A ℤ} [∀ n, Injective (I.X n)]
    {α : K ⟶ L} [∀ n, Mono (α.f n)] {β₀ : L ⟶ I} {γ : K ⟶ I} (h : Homotopy (α ≫ β₀) γ) :
    ∃ β : L ⟶ I, α ≫ β = γ := by
  refine ⟨β₀ - Homotopy.nullHomotopicMap (fun i j ↦
    Injective.factorThru (h.hom i j) (α.f i)), ?_⟩
  rw [Preadditive.comp_sub, Homotopy.comp_nullHomotopicMap,
    funext₂ fun i j ↦ Injective.comp_factorThru (h.hom i j) (α.f i),
    ← h.sub_eq_nullHomotopicMap, sub_sub_cancel]

private lemma nonempty_homotopy_pi {T : Type} (E : T → CochainComplex A ℤ)
    [∀ n : ℤ, HasProduct fun t ↦ (E t).X n] [HasProduct E]
    (hE : ∀ t, Nonempty (Homotopy (𝟙 (E t)) 0)) :
    Nonempty (Homotopy (𝟙 (∏ᶜ E : CochainComplex A ℤ)) 0) :=
  KInjectiveProduct.product_homotopyZero_of_componentwise E (𝟙 _) fun t ↦
    (Homotopy.ofEq (by simp)).trans (((hE t).some.compLeft (Pi.π E t)).trans (.ofEq comp_zero))

private lemma injective_pi_X {T : Type} (E : T → CochainComplex A ℤ)
    [∀ n : ℤ, HasProduct fun t ↦ (E t).X n] [HasProduct E]
    (hE : ∀ t n, Injective ((E t).X n)) (n : ℤ) :
    Injective ((∏ᶜ E : CochainComplex A ℤ).X n) :=
  have (t : T) := hE t n
  .of_iso (KInjectiveProduct.productComplex_degreewise E n).some.symm inferInstance

private lemma injective_biprod_X {I E : CochainComplex A ℤ}
    (hI : ∀ n, Injective (I.X n)) (hE : ∀ n, Injective (E.X n)) (n : ℤ) :
    Injective ((I ⊞ E).X n) :=
  have := hI n
  have := hE n
  .of_iso (HomologicalComplex.biprodXIso I E n).symm inferInstance

/-- The projection `I ⊞ E ⟶ I` is a homotopy equivalence if `E` is contractible. -/
private noncomputable def biprodHomotopyEquiv (I : CochainComplex A ℤ) {E : CochainComplex A ℤ}
    (hE : Homotopy (𝟙 E) 0) : HomotopyEquiv (I ⊞ E) I where
  hom := biprod.fst
  inv := biprod.inl
  homotopyHomInvId := by
    have h : Homotopy ((biprod.snd : I ⊞ E ⟶ E) ≫ (biprod.inr : E ⟶ I ⊞ E)) 0 := by
      simpa using (hE.compLeft (biprod.snd : I ⊞ E ⟶ E)).compRight (biprod.inr : E ⟶ I ⊞ E)
    have h' := (Homotopy.refl ((biprod.fst : I ⊞ E ⟶ I) ≫ (biprod.inl : I ⟶ I ⊞ E))).add h
    rw [add_zero, biprod.total] at h'
    exact h'.symm
  homotopyInvHomId := Homotopy.ofEq (by simp)

private lemma quasiIso_biprod_lift {K I E : CochainComplex A ℤ} (i : K ⟶ I) (s : K ⟶ E)
    (hi : QuasiIso i) (hE : Nonempty (Homotopy (𝟙 E) 0)) : QuasiIso (biprod.lift i s) := by
  have : QuasiIso (biprod.fst : I ⊞ E ⟶ I) := (biprodHomotopyEquiv I hE.some).quasiIso_hom
  have : QuasiIso (biprod.lift i s ≫ (biprod.fst : I ⊞ E ⟶ I)) := by rwa [biprod.lift_fst]
  exact quasiIso_of_comp_right (biprod.lift i s) (biprod.fst : I ⊞ E ⟶ I)

/-! ### The resolution -/

section Resolution

variable [IsGrothendieckAbelian.{w'} A] (K : CochainComplex.Filtered A)
  (R : FunctorialKInjectiveResolution A)

/-- The complex `R(FᵖK)`. -/
private abbrev step (p : ℤ) : CochainComplex A ℤ := R.functor.obj (K.filtration.obj (op p))

/-- A contractible complex `E` of injective objects, a monomorphism `t : R(FᵖK) ⟶ E` and a morphism
`s : R(K) ⟶ E` that agree on `FᵖK`. -/
private structure Envelope (p : ℤ) where
  /-- The contractible complex. -/
  E : CochainComplex A ℤ
  /-- The monomorphism `R(FᵖK) ⟶ E`. -/
  t : step K R p ⟶ E
  /-- The morphism `R(K) ⟶ E`. -/
  s : R.functor.obj K.X ⟶ E
  mono_t : Mono t
  injective_X : ∀ n, Injective (E.X n)
  contractible : Nonempty (Homotopy (𝟙 E) 0)
  comm : K.filtration.ι.app (op p) ≫ R.inclusion.app K.X ≫ s =
    R.inclusion.app (K.filtration.obj (op p)) ≫ t

private lemma nonempty_envelope (p : ℤ) : Nonempty (Envelope K R p) := by
  let E := CochainComplex.mappingCone (𝟙 (CochainComplex.cm5b.I (step K R p)))
  let t : step K R p ⟶ E :=
    CochainComplex.cm5b.i (0 : step K R p ⟶ (0 : CochainComplex A ℤ)) ≫ biprod.fst
  have ht (n : ℤ) : Mono (t.f n) := by
    let π := (CochainComplex.mappingCone.snd
      (𝟙 (CochainComplex.cm5b.I (step K R p)))).v n n (add_zero n)
    have : Mono (t.f n ≫ π) := by
      rw [HomologicalComplex.comp_f, Category.assoc, CochainComplex.cm5b.i_f_comp]
      exact Injective.ι_mono _
    exact mono_of_mono _ π
  let h : Homotopy (𝟙 E) 0 := CochainComplex.mappingCone.homotopyToZeroOfId _
  let α := K.filtration.ι.app (op p) ≫ R.inclusion.app K.X
  have (n : ℤ) : Mono (α.f n) :=
    have := R.mono_f K.X n
    mono_comp ((K.filtration.ι.app (op p)).f n) _
  obtain ⟨s, hs⟩ := exists_comp_eq_of_homotopy (α := α) (β₀ := (0 : _ ⟶ E))
    (γ := R.inclusion.app (K.filtration.obj (op p)) ≫ t)
    ((Homotopy.ofEq (by simp)).trans ((h.compLeft _).symm.trans (.ofEq (Category.comp_id _))))
  exact ⟨⟨E, t, s, HomologicalComplex.mono_of_mono_f _ ht, fun _ ↦ inferInstance, ⟨h⟩,
    (Category.assoc _ _ _).symm.trans hs⟩⟩

/-- The complex `Eₚ` with its morphisms, for every `p`. -/
private noncomputable def envelope (p : ℤ) : Envelope K R p := (nonempty_envelope K R p).some

/-- The product of the complexes `E_q` for `q > p`. -/
private noncomputable abbrev tail (p : ℤ) : CochainComplex A ℤ :=
  ∏ᶜ fun q : {q : ℤ // p < q} ↦ (envelope K R q.1).E

/-- The complex `R(K) ⊞ ∏ E_q` that underlies the resolution. -/
private noncomputable abbrev total : CochainComplex A ℤ :=
  R.functor.obj K.X ⊞ ∏ᶜ fun q : ℤ ↦ (envelope K R q).E

/-- The projection of `R(K) ⊞ ∏ E_q` to `E_q`. -/
private noncomputable abbrev totalπ (q : ℤ) : total K R ⟶ (envelope K R q).E :=
  biprod.snd ≫ Pi.π (fun q : ℤ ↦ (envelope K R q).E) q

/-- The projection of `R(FᵖK) ⊞ ∏ E_q` to `E_q` for `q > p`. -/
private noncomputable abbrev tailπ {p q : ℤ} (h : p < q) :
    step K R p ⊞ tail K R p ⟶ (envelope K R q).E :=
  biprod.snd ≫ Pi.π (fun q : {q : ℤ // p < q} ↦ (envelope K R q.1).E) ⟨q, h⟩

variable {K R} in
private lemma total_hom_ext {T : CochainComplex A ℤ} {a b : T ⟶ total K R}
    (h₁ : a ≫ biprod.fst = b ≫ biprod.fst) (h₂ : ∀ q, a ≫ totalπ K R q = b ≫ totalπ K R q) :
    a = b :=
  biprod.hom_ext _ _ h₁ (Pi.hom_ext _ _ fun q ↦ by simpa only [Category.assoc] using h₂ q)

variable {K R} in
private lemma tail_hom_ext {T : CochainComplex A ℤ} {p : ℤ} {a b : T ⟶ step K R p ⊞ tail K R p}
    (h₁ : a ≫ biprod.fst = b ≫ biprod.fst)
    (h₂ : ∀ q (h : p < q), a ≫ tailπ K R h = b ≫ tailπ K R h) : a = b :=
  biprod.hom_ext _ _ h₁
    (Pi.hom_ext _ _ fun q ↦ by simpa only [Category.assoc] using h₂ q.1 q.2)

/-- The inclusion of the `p`-th filtration step `R(FᵖK) ⊞ ∏ E_q`, with product over `q > p`. Its
coordinate in `E_q` for `q ≤ p` is `R(FᵖK) ⟶ R(F^q K) ⟶ E_q`. -/
private noncomputable def stepι (p : ℤ) : step K R p ⊞ tail K R p ⟶ total K R :=
  biprod.lift (biprod.fst ≫ R.functor.map (K.filtration.ι.app (op p)))
    (Pi.lift fun q ↦ if h : q ≤ p then
      biprod.fst ≫ R.functor.map (K.filtration.diagram.map (opHomOfLE h)) ≫ (envelope K R q).t
    else tailπ K R (lt_of_not_ge h))

@[reassoc]
private lemma stepι_fst (p : ℤ) : stepι K R p ≫ biprod.fst =
    biprod.fst ≫ R.functor.map (K.filtration.ι.app (op p)) :=
  biprod.lift_fst _ _

@[reassoc]
private lemma stepι_π_of_le {p q : ℤ} (h : q ≤ p) : stepι K R p ≫ totalπ K R q =
    biprod.fst ≫ R.functor.map (K.filtration.diagram.map (opHomOfLE h)) ≫ (envelope K R q).t := by
  rw [stepι, biprod.lift_snd_assoc, Pi.lift_comp_π, dite_eq_left h]

@[reassoc]
private lemma stepι_π_of_lt {p q : ℤ} (h : p < q) :
    stepι K R p ≫ totalπ K R q = tailπ K R h := by
  rw [stepι, biprod.lift_snd_assoc, Pi.lift_comp_π, dite_eq_right (not_le.2 h)]

private instance (p : ℤ) : Mono (stepι K R p) where
  right_cancellation a b hab := by
    have := (envelope K R p).mono_t
    have hp := stepι_π_of_le K R (le_refl p)
    rw [show opHomOfLE (le_refl p) = 𝟙 (op p) from Subsingleton.elim _ _,
      K.filtration.diagram.map_id, R.functor.map_id, Category.id_comp] at hp
    refine tail_hom_ext ?_ fun q h ↦ ?_
    · rw [← cancel_mono (envelope K R p).t, Category.assoc, Category.assoc, ← hp,
        reassoc_of% hab]
    · rw [← stepι_π_of_lt, reassoc_of% hab]

/-- The inclusion of the filtration step of index `p'` in that of index `p ≤ p'`. -/
private noncomputable def stepMap {p p' : ℤ} (h : p ≤ p') :
    step K R p' ⊞ tail K R p' ⟶ step K R p ⊞ tail K R p :=
  biprod.lift (biprod.fst ≫ R.functor.map (K.filtration.diagram.map (opHomOfLE h)))
    (Pi.lift fun q ↦ stepι K R p' ≫ totalπ K R q.1)

private lemma stepMap_comp_stepι {p p' : ℤ} (h : p ≤ p') :
    stepMap K R h ≫ stepι K R p = stepι K R p' := by
  refine total_hom_ext ?_ fun q ↦ ?_
  · rw [Category.assoc, stepι_fst, stepι_fst, stepMap, biprod.lift_fst_assoc, Category.assoc,
      ← R.functor.map_comp, K.filtration.diagram_map_comp_ι_app]
  · rcases le_or_gt q p with hq | hq
    · rw [Category.assoc, stepι_π_of_le K R hq, stepι_π_of_le K R (hq.trans h), stepMap,
        biprod.lift_fst_assoc, Category.assoc, ← R.functor.map_comp_assoc,
        ← K.filtration.diagram.map_comp]
      rfl
    · rw [Category.assoc, stepι_π_of_lt K R hq, stepMap, biprod.lift_snd_assoc, Pi.lift_comp_π]

/-- The filtered complex `R(K) ⊞ ∏ E_q`. -/
private noncomputable def resolution : CochainComplex.Filtered A where
  X := total K R
  filtration.toMonoOver :=
    { obj i := ⟨Over.mk (stepι K R i.unop), inferInstanceAs (Mono (stepι K R i.unop))⟩
      map f := MonoOver.homMk (stepMap K R (leOfHom f.unop))
        (stepMap_comp_stepι K R (leOfHom f.unop))
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }

/-- The morphism from `K` to `R(K) ⊞ ∏ E_q`. -/
private noncomputable def totalMap : K.X ⟶ total K R :=
  biprod.lift (R.inclusion.app K.X) (R.inclusion.app K.X ≫ Pi.lift fun p ↦ (envelope K R p).s)

@[reassoc]
private lemma totalMap_π (q : ℤ) :
    totalMap K R ≫ totalπ K R q = R.inclusion.app K.X ≫ (envelope K R q).s := by
  rw [totalMap, biprod.lift_snd_assoc, Category.assoc, Pi.lift_comp_π]

/-- The morphism from `FᵖK` to the `p`-th filtration step of the resolution. -/
private noncomputable def stepTotalMap (p : ℤ) :
    K.filtration.obj (op p) ⟶ step K R p ⊞ tail K R p :=
  biprod.lift (R.inclusion.app (K.filtration.obj (op p)))
    (Pi.lift fun q ↦ K.filtration.ι.app (op p) ≫ totalMap K R ≫ totalπ K R q.1)

private lemma stepTotalMap_comp_stepι (p : ℤ) :
    stepTotalMap K R p ≫ stepι K R p = K.filtration.ι.app (op p) ≫ totalMap K R := by
  refine total_hom_ext ?_ fun q ↦ ?_
  · rw [Category.assoc, Category.assoc, stepι_fst, stepTotalMap, biprod.lift_fst_assoc, totalMap,
      biprod.lift_fst]
    exact (R.inclusion.naturality _).symm
  · rw [Category.assoc, Category.assoc]
    rcases le_or_gt q p with hq | hq
    · rw [stepι_π_of_le K R hq, stepTotalMap, biprod.lift_fst_assoc, totalMap_π,
        ← K.filtration.diagram_map_comp_ι_app (opHomOfLE hq), Category.assoc, (envelope K R q).comm]
      exact (R.inclusion.naturality_assoc _ _).symm
    · rw [stepι_π_of_lt K R hq, stepTotalMap, biprod.lift_snd_assoc, Pi.lift_comp_π]

/-- The morphism of filtered complexes from `K` to its resolution. -/
private noncomputable def resolutionι : K ⟶ resolution K R :=
  FilteredObject.homMk (totalMap K R) (fun i ↦ stepTotalMap K R i.unop)
    (fun i ↦ stepTotalMap_comp_stepι K R i.unop)

end Resolution

/-! ### Cokernels -/

/-- The short complex `X ⟶ Y ⟶ cokernel f`. -/
private noncomputable abbrev cokernelShortComplex
    {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
    ShortComplex (CochainComplex A ℤ) :=
  ShortComplex.mk f (cokernel.π f) (cokernel.condition f)

private lemma cokernelShortComplex_shortExact
    {X Y : CochainComplex A ℤ} (f : X ⟶ Y) [Mono f] :
    (cokernelShortComplex f).ShortExact where
  exact := ShortComplex.exact_cokernel f
  mono_f := inferInstance
  epi_g := inferInstance

/-- The short exact sequence `0 ⟶ X ⟶ Y ⟶ cokernel f ⟶ 0` splits in every degree if the terms of `X`
are injective. -/
private noncomputable def cokernelDegreewiseSplitting
    {X Y : CochainComplex A ℤ} (f : X ⟶ Y) [Mono f]
    (hX : ∀ n, Injective (X.X n)) :
    ∀ n, ((cokernelShortComplex f).map
      (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).Splitting := by
  intro n
  letI : Injective
      (((cokernelShortComplex f).map
        (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).X₁) := hX n
  exact ((cokernelShortComplex_shortExact f).map_of_exact
    (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).splittingOfInjective

private lemma injective_cokernel_of_degreewise_mono
    {X Y : CochainComplex A ℤ} (f : X ⟶ Y) [Mono f]
    (hX : ∀ n, Injective (X.X n)) (hY : ∀ n, Injective (Y.X n)) :
    ∀ n, Injective ((cokernel f).X n) := by
  intro n
  let : Injective
      (((cokernelShortComplex f).map
        (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).X₂) := hY n
  let σ := cokernelDegreewiseSplitting f hX n
  exact Retract.injective ⟨σ.s, (cokernel.π f).f n, σ.s_g⟩

private lemma isKInjective_cokernel_of_degreewise_mono
    {X Y : CochainComplex A ℤ} (f : X ⟶ Y) [Mono f]
    (hX : ∀ n, Injective (X.X n))
    (hKX : X.IsKInjective) (hKY : Y.IsKInjective) :
    (cokernel f).IsKInjective :=
  (CochainComplex.isKInjective_two_out_of_three_of_distTriang _ _ _
    (CochainComplex.trianglehOfDegreewiseSplit_distinguished
      (cokernelShortComplex f) (cokernelDegreewiseSplitting f hX))).2.2 hKX hKY

private lemma quasiIso_cokernel_map
    {X Y X' Y' : CochainComplex A ℤ}
    (f : X ⟶ Y) (g : X' ⟶ Y') [Mono f] [Mono g]
    (a : X ⟶ X') (b : Y ⟶ Y') (w : f ≫ b = a ≫ g)
    [QuasiIso a] [QuasiIso b] :
    QuasiIso (cokernel.map f g a b w) := by
  let φ : cokernelShortComplex f ⟶ cokernelShortComplex g :=
    { τ₁ := a
      τ₂ := b
      τ₃ := cokernel.map f g a b w
      comm₁₂ := w.symm
      comm₂₃ := by simp }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    (cokernelShortComplex_shortExact f) (cokernelShortComplex_shortExact g)
    inferInstance inferInstance

/-- A filtered complex `K` in a Grothendieck abelian category has a morphism to a filtered complex
`J` such that `J`, the `FᵖJ`, the `J/FᵖJ` and the `FᵖJ/Fᵖ'J` are K-injective with injective terms
and the morphisms from the corresponding complexes of `K` are quasi-isomorphisms. -/
@[stacks 0BKI]
theorem exists_filtered_quasiIso_isKInjective [IsGrothendieckAbelian.{w'} A]
    (K : CochainComplex.Filtered A) :
    ∃ (J : CochainComplex.Filtered A) (j : K ⟶ J),
      (∀ n : ℤ, Injective (J.X.X n)) ∧
      (∀ p n : ℤ, Injective ((J.filtration.obj (op p)).X n)) ∧
      (∀ p n : ℤ, Injective ((cokernel (J.filtration.ι.app (op p))).X n)) ∧
      (∀ (p p' : ℤ) (h : p ≤ p') n,
        Injective ((cokernel (J.filtration.diagram.map (opHomOfLE h))).X n)) ∧
      J.X.IsKInjective ∧
      (∀ p : ℤ, (J.filtration.obj (op p)).IsKInjective) ∧
      (∀ p : ℤ, (cokernel (J.filtration.ι.app (op p))).IsKInjective) ∧
      (∀ (p p' : ℤ) (h : p ≤ p'),
        (cokernel (J.filtration.diagram.map (opHomOfLE h))).IsKInjective) ∧
      QuasiIso j.hom ∧
      (∀ p : ℤ, QuasiIso (j.natTrans.app (op p))) ∧
      (∀ p : ℤ, QuasiIso (filtrationQuotientMap j p)) ∧
      ∀ (p p' : ℤ) (h : p ≤ p'), QuasiIso (filtrationSubquotientMap j h) := by
  let R := functorialKInjectiveResolution A
  let E (q : ℤ) := envelope K R q
  have hJ := injective_biprod_X (R.injective K.X) (injective_pi_X _ fun q ↦ (E q).injective_X)
  have hF (p : ℤ) := injective_biprod_X (R.injective (K.filtration.obj (op p)))
    (injective_pi_X _ fun q : {q // p < q} ↦ (E q.1).injective_X)
  have hE := nonempty_homotopy_pi _ fun q ↦ (E q).contractible
  have hE' (p : ℤ) := nonempty_homotopy_pi _ fun q : {q // p < q} ↦ (E q.1).contractible
  have hKJ : (total K R).IsKInjective :=
    have := R.isKInjective K.X
    (biprodHomotopyEquiv (R.functor.obj K.X) hE.some).symm.isKInjective
  have hKF (p : ℤ) : (step K R p ⊞ tail K R p).IsKInjective :=
    have := R.isKInjective (K.filtration.obj (op p))
    (biprodHomotopyEquiv (step K R p) (hE' p).some).symm.isKInjective
  have hq : QuasiIso (resolutionι K R).hom := quasiIso_biprod_lift _ _ (R.quasiIso _) hE
  have hq' (p : ℤ) : QuasiIso ((resolutionι K R).natTrans.app (op p)) :=
    quasiIso_biprod_lift _ _ (R.quasiIso _) (hE' p)
  exact ⟨resolution K R, resolutionι K R, hJ, hF,
    fun p ↦ injective_cokernel_of_degreewise_mono _ (hF p) hJ,
    fun p p' h ↦ injective_cokernel_of_degreewise_mono _ (hF p') (hF p), hKJ, hKF,
    fun p ↦ isKInjective_cokernel_of_degreewise_mono _ (hF p) (hKF p) hKJ,
    fun p p' h ↦ isKInjective_cokernel_of_degreewise_mono _ (hF p') (hKF p') (hKF p), hq, hq',
    fun p ↦ quasiIso_cokernel_map _ _ _ _ ((resolutionι K R).comm (op p)).symm,
    fun p p' h ↦ quasiIso_cokernel_map _ _ _ _ ((resolutionι K R).natTrans.naturality _)⟩

end DCAG.Injectives
