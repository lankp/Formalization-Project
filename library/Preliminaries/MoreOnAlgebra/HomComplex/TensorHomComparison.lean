/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/TensorHom.lean
StacksFrontier/Homology/HomComplex/Composition.lean
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedBelowCase.lean
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/ProjectiveComparison.lean
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/RepresentativeDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Preliminaries.DerivedCategories.Embedding.StupidTruncHomology
public import Preliminaries.MoreOnAlgebra.Category.Monoidal.InternalHom
public import Preliminaries.MoreOnAlgebra.LeftDual
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The map `K ⊗ Hom^•(M, L) ⟶ Hom^•(M, K ⊗ L)`, and composition of Hom complexes

`R` is a commutative ring, and `K`, `L`, `M` are cochain complexes of `R`-modules.  Both maps are
transposes of evaluations.

## Main definitions

* `DCAG.HomComplex.TensorHomComparison.theta`: `x ⊗ φ ↦ (m ↦ x ⊗ φ(m))`.
* `DCAG.HomComplex.TensorHomComparison.comp`: `β ⊗ γ ↦ β ∘ γ`.

## Main results

* `DCAG.HomComplex.TensorHomComparison.isIso_theta_of_source` and `isIso_theta_of_tensor`: `theta`
  is an isomorphism if `M` or `K` is a bounded complex of finite projective modules.
* `DCAG.HomComplex.TensorHomComparison.isIso_theta_of_boundedBelow`: so it is if `M` is a bounded
  above complex of finite projective modules, and `K` and `L` are bounded below.

## References

* [Stacks: Tag 0BYM](https://stacks.math.columbia.edu/tag/0BYM)
* [Stacks: Tag 0A8I](https://stacks.math.columbia.edu/tag/0A8I)
-/

@[expose] public section

open CategoryTheory MonoidalCategory CochainComplex CochainComplex.HomComplex HomologicalComplex
  TensorProduct Limits DCAG.HomComplex.MonoidalClosed DCAG.HomComplex.TensorHomMap
  DCAG.HomComplex.Currying

universe u

namespace DCAG.HomComplex.TensorHomComparison

variable {R : Type u} [CommRing R]

/-- **Stacks 0BYM**.  The map `K ⊗ Hom^•(M, L) ⟶ Hom^•(M, K ⊗ L)`, `x ⊗ φ ↦ (m ↦ x ⊗ φ(m))`. -/
@[stacks 0BYM]
noncomputable def theta (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    K ⊗ HomComplexR R M L ⟶ HomComplexR R M (K ⊗ L) :=
  (tensorHomEquiv _ M _).symm ((α_ K _ M).hom ≫ K ◁ evaluation M L)

/-- The transpose of `theta` is the evaluation `Hom^•(M, L) ⊗ M ⟶ L`, tensored with `K`. -/
lemma tensorHomEquiv_theta (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    tensorHomEquiv _ M _ (theta K L M) = (α_ K _ M).hom ≫ K ◁ evaluation M L :=
  Equiv.apply_symm_apply _ _

/-- **Stacks 0A8I**.  The composition `Hom^•(L, M) ⊗ Hom^•(K, L) ⟶ Hom^•(K, M)`. -/
@[stacks 0A8I, sga "4 XVII 1.1.10" "(iii), special case"]
noncomputable def comp (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    HomComplexR R L M ⊗ HomComplexR R K L ⟶ HomComplexR R K M :=
  (tensorHomEquiv _ K _).symm ((α_ _ _ K).hom ≫ _ ◁ evaluation K L ≫ evaluation L M)

/-- The transpose of the composition `Hom^•(L, M) ⊗ Hom^•(K, L) ⟶ Hom^•(K, M)` is the evaluation
at `K` followed by the evaluation at `L`. -/
lemma tensorHomEquiv_comp (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    tensorHomEquiv _ K _ (comp K L M) =
      (α_ _ _ K).hom ≫ _ ◁ evaluation K L ≫ evaluation L M :=
  Equiv.apply_symm_apply _ _

/-- `x ⊗ φ` goes to the cochain `m ↦ x ⊗ φ(m)`. -/
theorem theta_apply (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (n p q : ℤ) (h : p + q = n)
    (x : K.X p) (φ : Cochain M L q) (a b : ℤ) (hab : a + n = b) (m : M.X a) :
    (((theta K L M).f n ((ιTensorObj K (HomComplexR R M L) p q n h).hom (x ⊗ₜ[R] φ)) :
      Cochain M (K ⊗ L) n).v a b hab).hom m =
      (ιTensorObj K L p (b - p) b (by lia)).hom (x ⊗ₜ[R] (φ.v a (b - p) (by lia)).hom m) := by
  rw [← tensorHomEquiv_apply (theta K L M) n a b (by lia), tensorHomEquiv_theta]
  have := congr($(LeftDual.ι_associator_hom K (HomComplexR R M L) M p q a n (b - p) b h (by lia)
    (by lia)) ((x ⊗ₜ[R] φ) ⊗ₜ[R] m))
  refine congr((K ◁ evaluation M L).f b $this).trans ?_
  refine (tensorHom_apply (𝟙 K) (evaluation M L) p (b - p) b (by lia) x
    (ιTensorObj (HomComplexR R M L) M q a (b - p) (by lia) (φ ⊗ₜ[R] m))).trans ?_
  exact congr(ιTensorObj K L p (b - p) b (by lia) (x ⊗ₜ[R] $(evaluation_apply (by lia) φ m)))

/-- **Stacks 0BYM**.  `theta` is natural in `K` and `L`. -/
@[stacks 0BYM]
theorem theta_naturality {K K' L L' : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ K')
    (g : L ⟶ L') (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    theta K L M ≫ postcomp R M _ _ (f ⊗ₘ g) = (f ⊗ₘ postcomp R M L L' g) ≫ theta K' L' M := by
  apply (tensorHomEquiv _ M _).injective
  rw [tensorHomEquiv_naturality_right, tensorHomEquiv_naturality_left, tensorHomEquiv_theta,
    tensorHomEquiv_theta, ← tensorHom_id, associator_naturality_assoc, Category.assoc,
    ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    tensorHom_id, whiskerRight_postcomp_evaluation, Category.comp_id, Category.id_comp]

/-- **Stacks 0BYM**.  `theta` is natural in `M`. -/
@[stacks 0BYM]
theorem theta_precomp (K L : CochainComplex (ModuleCat.{u} R) ℤ)
    {M M' : CochainComplex (ModuleCat.{u} R) ℤ} (h : M' ⟶ M) :
    theta K L M ≫ precomp R M' M (K ⊗ L) h = K ◁ precomp R M' M L h ≫ theta K L M' := by
  apply (tensorHomEquiv _ M' _).injective
  rw [tensorHomEquiv_naturality_middle, tensorHomEquiv_naturality_left, tensorHomEquiv_theta,
    tensorHomEquiv_theta, associator_naturality_right_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp, ← whiskerLeft_comp, whiskerRight_precomp_evaluation]

/-- Composition is natural in the target. -/
lemma comp_postcomp (K L : CochainComplex (ModuleCat.{u} R) ℤ)
    {M M' : CochainComplex (ModuleCat.{u} R) ℤ} (g : M ⟶ M') :
    postcomp R L M M' g ▷ HomComplexR R K L ≫ comp K L M' = comp K L M ≫ postcomp R K M M' g := by
  apply (tensorHomEquiv _ K _).injective
  rw [tensorHomEquiv_naturality_right, tensorHomEquiv_naturality_left, tensorHomEquiv_comp,
    tensorHomEquiv_comp, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    whiskerRight_postcomp_evaluation, Category.assoc, Category.assoc]

/-- `theta` is composition with `K ⟶ Hom^•(L, K ⊗ L)`. -/
lemma Phi_whiskerRight_comp (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    Phi R K L ▷ HomComplexR R M L ≫ comp M L (K ⊗ L) = theta K L M := by
  apply (tensorHomEquiv _ M _).injective
  rw [tensorHomEquiv_naturality_left, tensorHomEquiv_comp, tensorHomEquiv_theta,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, ← tensorHomEquiv_eq,
    tensorHomEquiv_Phi, Category.comp_id]

/-- `β ⊗ γ` goes to the composite cochain. -/
theorem comp_tmul (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (p q n : ℤ) (h : p + q = n)
    (β : Cochain L M p) (γ : Cochain K L q) :
    (comp K L M).f n ((ιTensorObj (HomComplexR R L M) (HomComplexR R K L) p q n h).hom
      (β ⊗ₜ[R] γ)) = γ.comp β (by lia) := by
  refine Cochain.ext _ _ fun a b hab ↦ ModuleCat.hom_ext <| LinearMap.ext fun m ↦ ?_
  refine (tensorHomEquiv_apply (comp K L M) n a b (by lia) _ m).symm.trans ?_
  rw [tensorHomEquiv_comp, Cochain.comp_v γ β _ a (a + q) b rfl (by lia)]
  have := congr($(LeftDual.ι_associator_hom (HomComplexR R L M) (HomComplexR R K L) K p q a n
    (a + q) b h (by lia) (by lia)) ((β ⊗ₜ[R] γ) ⊗ₜ[R] m))
  refine congr((HomComplexR R L M ◁ evaluation K L ≫ evaluation L M).f b $this).trans ?_
  refine congr((evaluation L M).f b $(tensorHom_apply (𝟙 _) (evaluation K L) p (a + q) b (by lia) β
    (ιTensorObj (HomComplexR R K L) K q a (a + q) (by lia) (γ ⊗ₜ[R] m)))).trans ?_
  refine (evaluation_apply (by lia) β _).trans ?_
  exact congr(β.v (a + q) b (by lia) $(evaluation_apply (by lia) γ m))

/-- Transposing twice is transposing the curried map. -/
lemma tensorHomEquiv_curryIso {A K L M : CochainComplex (ModuleCat.{u} R) ℤ}
    (g : A ⟶ HomComplexR R K (HomComplexR R L M)) :
    (α_ A K L).hom ≫ tensorHomEquiv A (K ⊗ L) M (g ≫ (curryIso K L M).hom) =
      tensorHomEquiv (A ⊗ K) L M (tensorHomEquiv A K _ g) := by
  apply (tensorHomEquiv _ L M).symm.injective
  rw [Equiv.symm_apply_apply]
  ext n : 1
  refine mapBifunctor.hom_ext fun p q hpq ↦ ModuleCat.hom_ext <| TensorProduct.ext' fun x y ↦ ?_
  refine Cochain.ext _ _ fun a b hab ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦ ?_
  refine (tensorHomEquiv_apply ((tensorHomEquiv _ L M).symm _) n a b (by lia)
    (ιTensorObj A K p q n hpq (x ⊗ₜ[R] y)) z).symm.trans ?_
  rw [Equiv.apply_symm_apply]
  obtain rfl : n = q + p := (show p + q = n from hpq).symm.trans (add_comm p q)
  have h₁ : p + (q + a) = b := by lia
  have h₂ : q + a + p = b := by lia
  have := congr($(LeftDual.ι_associator_hom A K L p q a (q + p) (q + a) b hpq rfl (by lia))
    ((x ⊗ₜ[R] y) ⊗ₜ[R] z))
  refine congr((tensorHomEquiv A (K ⊗ L) M (g ≫ (curryIso K L M).hom)).f b $this).trans ?_
  refine (tensorHomEquiv_apply _ p (q + a) b h₁ x _).trans ?_
  refine (curryIso_hom_apply K L M p q a (q + a) b rfl h₂ _ y z).trans ?_
  exact congr((Cochain.v (n := q + p) $((tensorHomEquiv_apply g p q (q + p) hpq x y).symm) a b
    hab).hom z)

/-- Composition with a cochain `B ⟶ Hom^•(K, L)` is, after currying, precomposition with its
transpose. -/
lemma precomp_tensorHomEquiv {A B K L M : CochainComplex (ModuleCat.{u} R) ℤ}
    (a : A ⟶ HomComplexR R L M) (b : B ⟶ HomComplexR R K L) :
    a ≫ precomp R (B ⊗ K) L M (tensorHomEquiv B K L b) =
      (tensorHomEquiv A B _).symm ((a ⊗ₘ b) ≫ comp K L M) ≫ (curryIso B K M).hom := by
  apply (tensorHomEquiv A (B ⊗ K) M).injective
  rw [← cancel_epi (α_ A B K).hom, tensorHomEquiv_curryIso, Equiv.apply_symm_apply,
    tensorHomEquiv_naturality_middle, tensorHomEquiv_naturality_left, tensorHomEquiv_comp,
    tensorHomEquiv_eq a, tensorHomEquiv_eq b, tensorHom_def', comp_whiskerRight, Category.assoc,
    associator_naturality_left_assoc, associator_naturality_middle_assoc, whiskerLeft_comp,
    Category.assoc, ← whisker_exchange_assoc]

/-! ## Isomorphisms -/

/-- The bijection of the adjunction `- ⊗ M ⊣ Hom^•(M, -)` is the inverse of `tensorHomEquiv`. -/
theorem homEquiv_tensorHomAdjunction (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (LeftDual.tensorHomAdjunction M).homEquiv K L = (tensorHomEquiv K M L).symm := by
  rw [LeftDual.tensorHomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The counit of the adjunction `- ⊗ M ⊣ Hom^•(M, -)` is the evaluation. -/
theorem tensorHomAdjunction_counit_app (L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (LeftDual.tensorHomAdjunction M).counit.app L = evaluation M L := by
  have := (LeftDual.tensorHomAdjunction M).homEquiv_counit
    (Y := L) (g := 𝟙 (HomComplexR R M L))
  rw [homEquiv_tensorHomAdjunction] at this
  refine (this.trans ?_).symm
  exact (congr($((tensorRight M).map_id _) ≫ _)).trans (Category.id_comp _)

private lemma theta_eq (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :
    theta K L M = tensorHomStrength (LeftDual.tensorHomAdjunction M) K L := by
  rw [tensorHomStrength, homEquiv_tensorHomAdjunction, tensorHomAdjunction_counit_app]
  exact (Equiv.eq_symm_apply _).2 (tensorHomEquiv_theta K L M)

/-- A bounded complex of finite projective modules has a dual. -/
theorem exists_exactPairing (K : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] [∀ i, Module.Finite R (K.X i)]
    [∀ i, Module.Projective R (K.X i)] : ∃ N, Nonempty (ExactPairing K N) := by
  obtain ⟨N, p, -⟩ := (LeftDual.exactPairing_iff_bounded_finiteProjective R).2 K
    ⟨a, b, inferInstance, inferInstance⟩ fun _ ↦ ⟨inferInstance, inferInstance⟩
  exact ⟨N, ⟨p⟩⟩

/-- `theta` is an isomorphism if `M` is a bounded complex of finite projective modules. -/
theorem isIso_theta_of_source (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [M.IsStrictlyGE a] [M.IsStrictlyLE b] [∀ i, Module.Finite R (M.X i)]
    [∀ i, Module.Projective R (M.X i)] : IsIso (theta K L M) := by
  obtain ⟨N, ⟨p⟩⟩ := exists_exactPairing M a b
  rw [theta_eq]
  exact isIso_tensorHomStrength_of_source (M := M) (N := N) _ K L

/-- `theta` is an isomorphism if `K` is a bounded complex of finite projective modules. -/
theorem isIso_theta_of_tensor (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] [∀ i, Module.Finite R (K.X i)]
    [∀ i, Module.Projective R (K.X i)] : IsIso (theta K L M) := by
  obtain ⟨N, ⟨p⟩⟩ := exists_exactPairing K a b
  rw [theta_eq]
  exact isIso_tensorHomStrength_of_tensor (K := K) (N := N) _ L

/-- `f ⊗ g` is an isomorphism in degree `n` if all its summands there are. -/
theorem isIso_tensorHom_f {K K' L L' : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ K')
    (g : L ⟶ L') (n : ℤ) (h : ∀ p q, p + q = n → IsIso (f.f p ⊗ₘ g.f q)) :
    IsIso ((f ⊗ₘ g).f n) := by
  refine ⟨mapBifunctorDesc fun p q hpq ↦ have := h p q hpq
    inv (f.f p ⊗ₘ g.f q) ≫ ιTensorObj K L p q n hpq, ?_, ?_⟩ <;>
  refine mapBifunctor.hom_ext fun p q hpq ↦ ?_ <;>
  have := h p q hpq
  · refine ((reassoc_of% (ιTensorObj_tensorHom R f g p q n hpq)) _).trans ?_
    refine (whisker_eq _ (ι_mapBifunctorDesc (K₁ := K') (K₂ := L')
      (F := curriedTensor (ModuleCat R)) _ p q hpq)).trans ?_
    rw [IsIso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  · rw [ι_mapBifunctorDesc_assoc, Category.assoc]
    refine congr(inv (f.f p ⊗ₘ g.f q) ≫ $(ιTensorObj_tensorHom R f g p q n hpq)).trans ?_
    rw [IsIso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm

/-- Precomposition with `h : M' ⟶ M` is an isomorphism in degree `n` if for `p + n = q` either `h`
is one in degree `p`, or the target vanishes in degree `q`. -/
theorem isIso_precomp_f {M M' L : CochainComplex (ModuleCat.{u} R) ℤ} (h : M' ⟶ M) (n : ℤ)
    (hM : ∀ p q, p + n = q → IsIso (h.f p) ∨ IsZero (L.X q)) :
    IsIso ((precomp R M' M L h).f n) := by
  classical
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun z z' hz ↦ ?_, fun z ↦ ?_⟩
  · refine Cochain.ext _ _ fun p q hpq ↦ ?_
    obtain _ | h0 := hM p q hpq
    · have := congr(Cochain.v (n := n) $hz p q hpq)
      rw [← cancel_epi (h.f p)]
      exact ((precomp_v h n z p q hpq).symm.trans this).trans (precomp_v h n z' p q hpq)
    · exact h0.eq_of_tgt _ _
  · refine ⟨Cochain.mk fun p q hpq ↦ if hp : IsIso (h.f p) then inv (h.f p) ≫
      Cochain.v (n := n) z p q hpq else 0, Cochain.ext _ _ fun p q hpq ↦ ?_⟩
    refine (precomp_v h n _ p q hpq).trans ?_
    obtain hp | h0 := hM p q hpq
    · simp [hp]
    · exact h0.eq_of_tgt _ _

/-- The brutal truncation of a bounded above complex of finite projective modules. -/
theorem exists_boundedBelow_truncation (M : CochainComplex (ModuleCat.{u} R) ℤ) (c d : ℤ)
    [∀ i, Module.Finite R (M.X i)] [∀ i, Module.Projective R (M.X i)] [M.IsStrictlyLE d] :
    ∃ (M' : CochainComplex (ModuleCat.{u} R) ℤ) (i : M' ⟶ M), M'.IsStrictlyGE c ∧
      M'.IsStrictlyLE d ∧ (∀ i, Module.Finite R (M'.X i)) ∧ (∀ i, Module.Projective R (M'.X i)) ∧
        ∀ n, c ≤ n → IsIso (i.f n) := by
  have hc := isIso_ιStupidTrunc_embeddingUpIntGE_f M c
  have h0 := isZero_X_stupidTrunc_embeddingUpIntGE M c
  have H (n : ℤ) : Module.Finite R ((M.stupidTrunc (ComplexShape.embeddingUpIntGE c)).X n) ∧
      Module.Projective R ((M.stupidTrunc (ComplexShape.embeddingUpIntGE c)).X n) := by
    obtain h | h := lt_or_ge n c
    · have := ModuleCat.isZero_iff_subsingleton.1 (h0 n h)
      exact ⟨inferInstance, inferInstance⟩
    · have := hc n h
      let e := (asIso ((M.ιStupidTrunc (ComplexShape.embeddingUpIntGE c)).f n)).toLinearEquiv
      exact ⟨.equiv e.symm, .of_equiv e.symm⟩
  refine ⟨M.stupidTrunc (ComplexShape.embeddingUpIntGE c), M.ιStupidTrunc _,
    (isStrictlyGE_iff _ _).2 h0, (isStrictlyLE_iff _ _).2 fun n hn ↦ ?_, fun n ↦ (H n).1,
    fun n ↦ (H n).2, hc⟩
  obtain h | h := lt_or_ge n c
  · exact h0 n h
  · have := hc n h
    exact (M.isZero_of_isStrictlyLE d n hn).of_iso (asIso ((M.ιStupidTrunc _).f n))

/-- If `K` is zero in degrees below `a` and `L` in degrees below `b`, then `K ⊗ L` is zero in
degrees below `a + b`. -/
theorem tensorObj_isStrictlyGE (K L : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [L.IsStrictlyGE b] : (K ⊗ L).IsStrictlyGE (a + b) := by
  refine (isStrictlyGE_iff _ _).2 fun n hn ↦ (IsZero.iff_id_eq_zero _).2 <|
    mapBifunctor.hom_ext fun p q hpq ↦ IsZero.eq_of_src ?_ _ _
  replace hpq : p + q = n := hpq
  by_cases hp : p < a
  · exact (tensorRight (L.X q)).map_isZero (K.isZero_of_isStrictlyGE a p hp)
  · exact (tensorLeft (K.X p)).map_isZero (L.isZero_of_isStrictlyGE b q (by lia))

/-- `theta` is an isomorphism if `M` is a bounded above complex of finite projective modules, and
`K` and `L` are bounded below. -/
theorem isIso_theta_of_boundedBelow (K L M : CochainComplex (ModuleCat.{u} R) ℤ) (a b d : ℤ)
    [K.IsStrictlyGE a] [L.IsStrictlyGE b] [M.IsStrictlyLE d] [∀ i, Module.Finite R (M.X i)]
    [∀ i, Module.Projective R (M.X i)] : IsIso (theta K L M) := by
  -- in degree `n` only the degrees of `M` from `a + b - n` on count
  have (n : ℤ) : IsIso ((theta K L M).f n) := by
    obtain ⟨M', i, _, _, _, _, hi⟩ := exists_boundedBelow_truncation M (a + b - n) d
    have := isIso_theta_of_source K L M' (a + b - n) d
    have := tensorObj_isStrictlyGE K L a b
    have h₁ : IsIso ((precomp R M' M (K ⊗ L) i).f n) := isIso_precomp_f i n fun p q hpq ↦ by
      by_cases hq : q < a + b
      · exact .inr ((K ⊗ L).isZero_of_isStrictlyGE (a + b) q hq)
      · exact .inl (hi p (by lia))
    have h₂ : IsIso ((K ◁ precomp R M' M L i).f n) := by
      rw [← id_tensorHom]
      refine isIso_tensorHom_f _ _ n fun p q hpq ↦ ?_
      by_cases hp : p < a
      · have h0 := K.isZero_of_isStrictlyGE a p hp
        exact ⟨0, ((tensorRight _).map_isZero h0).eq_of_src _ _,
          ((tensorRight _).map_isZero h0).eq_of_src _ _⟩
      · have : IsIso ((precomp R M' M L i).f q) := isIso_precomp_f i q fun r s hrs ↦ by
          by_cases hs : s < b
          · exact .inr (L.isZero_of_isStrictlyGE b s hs)
          · exact .inl (hi r (by lia))
        rw [HomologicalComplex.id_f]
        infer_instance
    have h := congr(($(theta_precomp K L i)).f n)
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
    exact IsIso.of_isIso_fac_right h
  exact HomologicalComplex.Hom.isIso_of_components _

end DCAG.HomComplex.TensorHomComparison
