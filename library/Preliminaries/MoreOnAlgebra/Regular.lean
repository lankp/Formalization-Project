/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/Regular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Regular.RegularSequence
public import Preliminaries.MoreOnAlgebra.HomotopyCofiber

/-!
# Regular, Koszul-regular and `H_1`-regular sequences

Let `f` be a finite sequence in a commutative ring `A` and `M` an `A`-module.  If `f` is `M`-regular
it is `M`-Koszul-regular, and if it is `M`-Koszul-regular it is `M`-`H_1`-regular.

## Main results

* `Koszul.IsKoszulRegularOn.isH1RegularOn`: an `M`-Koszul-regular sequence is
  `M`-`H_1`-regular.
* `Koszul.IsKoszulRegular.isH1Regular`: a Koszul-regular sequence is `H_1`-regular.
* `Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular`: a sequence each of whose terms acts
  injectively on the quotient of `M` by its predecessors is `M`-Koszul-regular; in particular an
  `M`-regular sequence is `M`-Koszul-regular and a regular sequence is Koszul-regular.
* `Koszul.isH1RegularOn_and_isKoszulRegularOn_snoc_mul`: if adjoining `f` and adjoining `g` to a
  finite sequence both give `M`-`H_1`-regular sequences, then so does adjoining `f * g`; the same
  holds for `M`-Koszul-regularity.

## References

* [Stacks Project, Tags 0668, 0CEM, 0665, 068L](https://stacks.math.columbia.edu)
* [Stacks Project, Tag 0666](https://stacks.math.columbia.edu/tag/0666)
* [Stacks Project, Tag 062F](https://stacks.math.columbia.edu/tag/062F)
* [Stacks Project, Tag 062G](https://stacks.math.columbia.edu/tag/062G)
-/

@[expose] public section

namespace Koszul

variable {A : Type*} [CommRing A] {n m : ℕ}

section KoszulRegular

universe v

variable {R : Type*} [CommRing R] {r : ℕ}

/-- If the sequence `f_1, ..., f_r` is `M`-Koszul-regular, then it is `M`-H_1-regular. -/
@[stacks 0CEM "(1)"]
theorem IsKoszulRegularOn.isH1RegularOn {f : Fin r → R} {M : Type v} [AddCommGroup M]
    [Module R M] (h : IsKoszulRegularOn f M) : IsH1RegularOn f M :=
  h 1 one_ne_zero

/-- If the sequence `f_1, ..., f_r` is Koszul-regular, then it is H_1-regular. -/
@[stacks 0CEM "(2)"]
theorem IsKoszulRegular.isH1Regular {f : Fin r → R} (h : IsKoszulRegular f) : IsH1Regular f :=
  h 1 one_ne_zero

end KoszulRegular

/-! ## Regular sequences are Koszul-regular -/

section KoszulRegularOfRegular

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct ExteriorAlgebra

universe u v w

/-- Tensoring with a fixed coefficient module `M`, as a functor on `R`-modules. -/
private noncomputable def coefficientTensorFunctor
    {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] :
    ModuleCat.{u} R ⥤ ModuleCat.{max u v} R where
  obj X := ModuleCat.of R (X ⊗[R] M)
  map g := ModuleCat.ofHom (g.hom.rTensor M)
  map_id X := by ext; simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.rTensor_comp M g.hom f.hom

/-- Tensoring with `M` preserves zero morphisms, so it acts on chain complexes. -/
private instance coefficientTensorFunctor_preservesZeroMorphisms
    {R : Type u} [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] :
    (coefficientTensorFunctor (R := R) M).PreservesZeroMorphisms where
  map_zero X Y := by apply ModuleCat.hom_ext; exact LinearMap.rTensor_zero M

/-- The complex obtained from `C` by tensoring every term with `M`. -/
private noncomputable abbrev tensorComplex {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (M : Type v)
    [AddCommGroup M] [Module R M] :=
  ((coefficientTensorFunctor (R := R) M).mapHomologicalComplex (ComplexShape.down ℕ)).obj C

private lemma tensorComplex_seq {R : Type u} [CommRing R] {r : ℕ}
    (f : Fin r → R) (M : Type v) [AddCommGroup M] [Module R M] :
    tensorComplex (Koszul.seqComplex f) M = Koszul.seqComplexTensor f M := by
  unfold tensorComplex Koszul.seqComplex Koszul.complex
  exact ChainComplex.map_chain_complex_of ..

/-- Terms of the cone of multiplication by `a` on `C`. -/
private noncomputable def coneX {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{w} R) ℕ) : ℕ → ModuleCat.{w} R
  | 0 => C.X 0
  | n + 1 => ModuleCat.of R (C.X (n + 1) × C.X n)

/-- The differential of the cone of multiplication by `a` on `C`. -/
private noncomputable def coneD {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{w} R) ℕ) (a : R) :
    (n : ℕ) → coneX C (n + 1) ⟶ coneX C n
  | 0 => ModuleCat.ofHom
      ((C.d 1 0).hom.comp (LinearMap.fst R _ _) + a • LinearMap.snd R _ _)
  | n + 1 => ModuleCat.ofHom (LinearMap.prod
      ((C.d (n + 2) (n + 1)).hom.comp (LinearMap.fst R _ _) +
        a • LinearMap.snd R _ _)
      (-((C.d (n + 1) n).hom.comp (LinearMap.snd R _ _))))

private lemma d_d {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{w} R) ℕ) (i j k : ℕ) (x : C.X i) :
    C.d j k (C.d i j x) = 0 := by
  rw [← ModuleCat.comp_apply, C.d_comp_d]; rfl

private lemma coneD_comp {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{w} R) ℕ) (a : R) (n : ℕ) :
    coneD C a (n + 1) ≫ coneD C a n = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change coneD C a n (coneD C a (n + 1) x) = 0
  cases n with
  | zero =>
    change C.d 1 0 (C.d 2 1 x.1 + a • x.2) + a • (-(C.d 1 0 x.2)) = 0
    simp [d_d]
  | succ n =>
    change (C.d (n + 2) (n + 1) (C.d (n + 3) (n + 2) x.1 + a • x.2) +
      a • (-(C.d (n + 2) (n + 1) x.2)), -(C.d (n + 1) n (-(C.d (n + 2) (n + 1) x.2)))) = 0
    simp [d_d]

/-- The cone of multiplication by `a` on `C`, as a chain complex. -/
private noncomputable def coefficientCone {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{w} R) ℕ) (a : R) :
    ChainComplex (ModuleCat.{w} R) ℕ :=
  ChainComplex.of (coneX C) (coneD C a) (coneD_comp C a)

private lemma coefficientCone_d {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{w} R) ℕ) (a : R) (n : ℕ) :
    (coefficientCone C a).d (n + 1) n = coneD C a n :=
  ChainComplex.of_d _ _ n

private lemma coneComplex_mulByF_d {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{w} R) ℕ) (a : R) (n : ℕ) :
    (DCAG.MappingCone.NatIndexed.coneComplex C C (DCAG.MappingCone.NatIndexed.mulByF C a)).d (n + 1)
      n =
      DCAG.MappingCone.NatIndexed.coneD C C (DCAG.MappingCone.NatIndexed.mulByF C a) n :=
  ChainComplex.of_d _ _ n

/-- The terms of the tensored cone of multiplication by `a` are those of the cone of multiplication
by `a` on the tensored complex. -/
private noncomputable def coneTensorXIso {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (a : R) (M : Type v) [AddCommGroup M] [Module R M] :
    (n : ℕ) → (tensorComplex (DCAG.MappingCone.NatIndexed.coneComplex C C
      (DCAG.MappingCone.NatIndexed.mulByF C a)) M).X n ≅ coneX (tensorComplex C M) n
  | 0 => Iso.refl _
  | n + 1 => (TensorProduct.prodLeft R R (C.X (n + 1)) (C.X n) M).toModuleIso

private lemma coneTensorXIso_comm {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (a : R) (M : Type v) [AddCommGroup M] [Module R M]
    (n : ℕ) : (coneTensorXIso C a M (n + 1)).hom ≫ coneD (tensorComplex C M) a n =
      (tensorComplex (DCAG.MappingCone.NatIndexed.coneComplex C C
        (DCAG.MappingCone.NatIndexed.mulByF C a)) M).d (n + 1) n ≫
          (coneTensorXIso C a M n).hom := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun ⟨b, c⟩ m ↦ ?_)
  cases n with
  | zero =>
    change C.d 1 0 b ⊗ₜ[R] m + a • (c ⊗ₜ[R] m) =
      ((DCAG.MappingCone.NatIndexed.coneComplex C C (DCAG.MappingCone.NatIndexed.mulByF C a)).d 1
        0).hom (b, c) ⊗ₜ[R] m
    rw [coneComplex_mulByF_d C a 0]
    change _ = (C.d 1 0 b + a • c) ⊗ₜ[R] m
    simp [TensorProduct.add_tmul, TensorProduct.smul_tmul']
  | succ n =>
    change (C.d (n + 2) (n + 1) b ⊗ₜ[R] m + a • (c ⊗ₜ[R] m), -(C.d (n + 1) n c ⊗ₜ[R] m)) =
      TensorProduct.prodLeft R R (C.X (n + 1)) (C.X n) M
        (((DCAG.MappingCone.NatIndexed.coneComplex C C (DCAG.MappingCone.NatIndexed.mulByF C a)).d
          (n + 2) (n + 1)).hom (b, c) ⊗ₜ[R] m)
    rw [coneComplex_mulByF_d C a (n + 1)]
    change _ = TensorProduct.prodLeft R R (C.X (n + 1)) (C.X n) M
      ((C.d (n + 2) (n + 1) b + a • c, -(C.d (n + 1) n c)) ⊗ₜ[R] m)
    simp [TensorProduct.add_tmul, TensorProduct.smul_tmul', TensorProduct.neg_tmul]

/-- Tensoring the cone of multiplication by `a` with `M` gives the cone of multiplication by `a`
on the tensored complex. -/
private noncomputable def coneTensorIso {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (a : R)
    (M : Type v) [AddCommGroup M] [Module R M] :
    tensorComplex (DCAG.MappingCone.NatIndexed.coneComplex C C
      (DCAG.MappingCone.NatIndexed.mulByF C a)) M ≅
      coefficientCone (tensorComplex C M) a :=
  HomologicalComplex.Hom.isoOfComponents (coneTensorXIso C a M) (by
    rintro _ n rfl
    rw [coefficientCone_d]
    exact coneTensorXIso_comm C a M n)

/-- The Koszul complex of `Fin.snoc f a` tensored with `M` is the cone of multiplication by `a`
on the Koszul complex of `f` tensored with `M`. -/
private noncomputable def coefficientSnocIso {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] {r : ℕ} (f : Fin r → R) (a : R) :
    Koszul.seqComplexTensor (Fin.snoc f a) M ≅
      coefficientCone (Koszul.seqComplexTensor f M) a := by
  let e := (Koszul.seqComplex_snoc_iso_cone f a).some
  have e' := ((coefficientTensorFunctor M).mapHomologicalComplex
    (ComplexShape.down ℕ)).mapIso e ≪≫ coneTensorIso (Koszul.seqComplex f) a M
  simpa only [tensorComplex_seq] using e'

/-- The Koszul differential `⋀¹ E → ⋀⁰ E` attached to `φ : Module.Dual R E` is `φ`, under the
identifications `⋀¹ E ≃ E` and `⋀⁰ E ≃ R`. -/
lemma koszul_d_one {R : Type u} [CommRing R]
    {E : Type w} [AddCommGroup E] [Module R E] (φ : Module.Dual R E) (x : E) :
    Koszul.d φ 0 ((exteriorPower.oneEquiv R E).symm x) =
      (exteriorPower.zeroEquiv R E).symm (φ x) := by
  apply Subtype.ext
  simp [Koszul.d_apply_coe, exteriorPower.oneEquiv_symm_apply,
    exteriorPower.zeroEquiv_symm_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.ιMulti, Koszul.contraction, CliffordAlgebra.contractLeft_ι,
    Algebra.algebraMap_eq_smul_one]

/-- Degree zero of the tensored Koszul complex is `M`. -/
private noncomputable def degreeZeroEquiv {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] (r : ℕ) :
    ((⋀[R]^0 (Fin r → R)) ⊗[R] M) ≃ₗ[R] M :=
  (LinearEquiv.rTensor M (exteriorPower.zeroEquiv R (Fin r → R))).trans
    (TensorProduct.lid R M)

private lemma degreeZeroEquiv_d_tmul {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] {r : ℕ} (f : Fin r → R)
    (x : Fin r → R) (m : M) :
    degreeZeroEquiv M r ((Koszul.d (Koszul.seqDual f) 0).rTensor M
      ((exteriorPower.oneEquiv R (Fin r → R)).symm x ⊗ₜ[R] m)) =
      Koszul.seqDual f x • m := by
  change (TensorProduct.lid R M)
    (LinearEquiv.rTensor M (exteriorPower.zeroEquiv R (Fin r → R))
      ((Koszul.d (Koszul.seqDual f) 0 ((exteriorPower.oneEquiv R (Fin r → R)).symm x)) ⊗ₜ[R] m)) = _
  rw [koszul_d_one]
  simp

private lemma degreeZeroEquiv_range {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] {r : ℕ} (f : Fin r → R) :
    LinearMap.range ((degreeZeroEquiv M r).toLinearMap.comp
      ((Koszul.seqComplexTensor f M).d 1 0).hom) =
      Ideal.ofList (List.ofFn f) • (⊤ : Submodule R M) := by
  classical
  change LinearMap.range ((degreeZeroEquiv M r).toLinearMap.comp
    ((Koszul.d (Koszul.seqDual f) 0).rTensor M)) = _
  have hI : Ideal.ofList (List.ofFn f) = Ideal.span (Set.range f) := by
    change Ideal.span {x | x ∈ List.ofFn f} = Ideal.span (Set.range f)
    congr 1
    ext x
    exact List.mem_ofFn
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change degreeZeroEquiv M r ((Koszul.d (Koszul.seqDual f) 0).rTensor M x) ∈ _
    induction x using TensorProduct.inductionOn with
    | tmul x m =>
      obtain ⟨v, rfl⟩ := (exteriorPower.oneEquiv R (Fin r → R)).symm.surjective x
      rw [degreeZeroEquiv_d_tmul]
      apply Submodule.smul_mem_smul _ (Submodule.mem_top)
      rw [hI, Koszul.seqDual_apply]
      apply Submodule.sum_mem
      intro i _
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  · rw [hI, ← Submodule.span_univ (R := R) (M := M), Submodule.span_smul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨c, ⟨i, rfl⟩, m, _, rfl⟩
    refine ⟨(exteriorPower.oneEquiv R (Fin r → R)).symm (Pi.single i 1) ⊗ₜ[R] m, ?_⟩
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [degreeZeroEquiv_d_tmul, Koszul.seqDual_single]

private lemma mem_range_d_one_iff {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] {r : ℕ} (f : Fin r → R)
    (x : (Koszul.seqComplexTensor f M).X 0) :
    x ∈ LinearMap.range ((Koszul.seqComplexTensor f M).d 1 0).hom ↔
      degreeZeroEquiv M r x ∈ Ideal.ofList (List.ofFn f) • (⊤ : Submodule R M) := by
  rw [← degreeZeroEquiv_range M f]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (degreeZeroEquiv M r).injective hy⟩

private lemma exactAt_succ_iff {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{w} R) ℕ) (n : ℕ) :
    C.ExactAt (n + 1) ↔ ∀ x : C.X (n + 1), C.d (n + 1) n x = 0 →
      ∃ y : C.X (n + 2), C.d (n + 2) (n + 1) y = x := by
  simp [C.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp), ShortComplex.moduleCat_exact_iff]

private lemma coefficientCone_exactAt_succ {R : Type u} [CommRing R]
    (C : ChainComplex (ModuleCat.{w} R) ℕ) (a : R)
    (hC : ∀ n, C.ExactAt (n + 1))
    (ha : ∀ x : C.X 0, a • x ∈ LinearMap.range (C.d 1 0).hom →
      x ∈ LinearMap.range (C.d 1 0).hom) (n : ℕ) :
    (coefficientCone C a).ExactAt (n + 1) := by
  rw [exactAt_succ_iff]
  rintro ⟨b, c⟩ hbc
  have hfst : C.d (n + 1) n b + a • c = 0 := by
    cases n with
    | zero =>
      rw [coefficientCone_d] at hbc
      exact hbc
    | succ n =>
      rw [coefficientCone_d] at hbc
      exact congrArg Prod.fst hbc
  obtain ⟨t, ht⟩ : ∃ t : C.X (n + 1), C.d (n + 1) n t = c := by
    cases n with
    | zero =>
      apply ha c
      refine ⟨-b, ?_⟩
      simpa using (neg_eq_of_add_eq_zero_right hfst)
    | succ n =>
      apply (exactAt_succ_iff C n).mp (hC n) c
      rw [coefficientCone_d] at hbc
      have h := congrArg Prod.snd hbc
      change -(C.d (n + 1) n c) = 0 at h
      exact neg_eq_zero.mp h
  have hbt : C.d (n + 1) n (b + a • t) = 0 := by
    simpa only [map_add, map_smul, ht] using hfst
  obtain ⟨s, hs⟩ := (exactAt_succ_iff C n).mp (hC n) (b + a • t) hbt
  refine ⟨(s, -t), ?_⟩
  rw [coefficientCone_d]
  change (C.d (n + 2) (n + 1) s + a • (-t), -(C.d (n + 1) n (-t))) = (b, c)
  simp [hs, ht]

/-- Appending an element acting injectively on the quotient preserves Koszul regularity. -/
private lemma regular_snoc {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] {r : ℕ} (f : Fin r → R) (a : R)
    (hf : Koszul.IsKoszulRegularOn f M)
    (ha : IsSMulRegular (M ⧸ (Ideal.ofList (List.ofFn f) • (⊤ : Submodule R M))) a) :
    Koszul.IsKoszulRegularOn (Fin.snoc f a) M := by
  intro i hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  apply HomologicalComplex.ExactAt.isZero_homology
  apply HomologicalComplex.ExactAt.of_iso _ (coefficientSnocIso M f a).symm
  apply coefficientCone_exactAt_succ
  · intro n
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (hf _ (Nat.succ_ne_zero n))
  · intro x hx
    apply (mem_range_d_one_iff M f x).mpr
    have hx' := (congrArg (· ∈ _) (map_smul (degreeZeroEquiv M r) a x)).mp
      ((mem_range_d_one_iff M f (a • x)).mp hx)
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply ha.right_eq_zero_of_smul
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx'

/-- A weakly `M`-regular sequence is `M`-Koszul-regular. -/
private lemma weaklyRegular_implies_koszul {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] {r : ℕ} (f : Fin r → R)
    (hf : RingTheory.Sequence.IsWeaklyRegular M (List.ofFn f)) :
    Koszul.IsKoszulRegularOn f M := by
  induction r with
  | zero =>
    intro i hi
    have : Subsingleton (⋀[R]^i (Fin 0 → R)) :=
      exteriorPower.subsingleton_of_span_eq_top_of_card_lt
        (Pi.basisFun R (Fin 0)) (Pi.basisFun R (Fin 0)).span_eq i
        (by simpa using Nat.pos_of_ne_zero hi)
    apply HomologicalComplex.ExactAt.isZero_homology
    apply HomologicalComplex.ExactAt.of_isZero
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of R ((⋀[R]^i (Fin 0 → R)) ⊗[R] M))
  | succ r ih =>
    have hlist : List.ofFn f = List.ofFn (fun i : Fin r ↦ f i.castSucc) ++ [f (Fin.last r)] := by
      simpa only [List.concat_eq_append] using List.ofFn_succ' f
    rw [hlist, RingTheory.Sequence.isWeaklyRegular_append_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hf
    have h := regular_snoc M (fun i : Fin r ↦ f i.castSucc) (f (Fin.last r)) (ih _ hf.1) hf.2
    have hs : Fin.snoc (fun i : Fin r ↦ f i.castSucc) (f (Fin.last r)) = f := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    simpa only [hs] using h

/-- If every term of a finite sequence acts injectively on the quotient of `M` by its predecessors,
then the sequence is `M`-Koszul-regular. In particular, an `M`-regular sequence is
`M`-Koszul-regular, and a regular sequence in `R` is Koszul-regular. -/
@[stacks 062F]
theorem isKoszulRegularOn_and_isKoszulRegular_of_regular
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    {r : ℕ} {f : Fin r → R} :
    (RingTheory.Sequence.IsWeaklyRegular M (List.ofFn f) →
        Koszul.IsKoszulRegularOn f M) ∧
      (RingTheory.Sequence.IsRegular M (List.ofFn f) →
        Koszul.IsKoszulRegularOn f M) ∧
      (RingTheory.Sequence.IsRegular R (List.ofFn f) →
        Koszul.IsKoszulRegular f) :=
  ⟨weaklyRegular_implies_koszul M f,
    fun h ↦ weaklyRegular_implies_koszul M f h.toIsWeaklyRegular,
    fun h ↦ (Koszul.isKoszulRegularOn_self_iff f).mp
      (weaklyRegular_implies_koszul R f h.toIsWeaklyRegular)⟩

end KoszulRegularOfRegular

/-! ## Multiplying the last term of a sequence -/

section SnocMul

open CategoryTheory

universe u v

attribute [local instance] HasDerivedCategory.standard

/-- Tensoring with the coefficient module is additive. -/
private instance coefficientTensorFunctor_additive {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] :
    (coefficientTensorFunctor (R := R) M).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    exact LinearMap.rTensor_add M f.hom g.hom

/-- Tensoring the Koszul complex of a sequence with `M` gives the tensored Koszul complex. -/
private noncomputable def tensorSeqIso {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] {n : ℕ} (s : Fin n → R) :
    ((coefficientTensorFunctor (R := R) M).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (Koszul.seqComplex s) ≅ Koszul.seqComplexTensor s M :=
  eqToIso (tensorComplex_seq s M)

private lemma isZero_mappingCone_homology {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (i : ℤ)
    (hY : Limits.IsZero (Y.homology i))
    (hX : Limits.IsZero (X.homology (i + 1))) :
    Limits.IsZero ((CochainComplex.mappingCone f).homology i) := by
  have h := CochainComplex.homologyMap_exact₃_of_distTriang
    (CochainComplex.mappingCone.triangle f)
    (DerivedCategory.mappingCone_triangle_distinguished f) i (i + 1) (by lia)
  exact h.isZero_X₂ (hY.eq_of_src _ _) (hX.eq_of_tgt _ _)

section Extend

variable {ι ι' C D : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} [Category* C] [Category* D]
  [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] [Limits.HasZeroObject C]
  [Limits.HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : HomologicalComplex C c)
  (e : c.Embedding c')

open Classical in
/-- The terms of the image under `F` of the extension by zero of `K`. -/
private noncomputable def mapExtendXIso (i' : ι') :
    F.obj ((K.extend e).X i') ≅ (((F.mapHomologicalComplex c).obj K).extend e).X i' :=
  if h : ∃ i, e.f i = i' then
    F.mapIso (K.extendXIso e h.choose_spec) ≪≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e h.choose_spec).symm
  else
    (F.map_isZero (K.isZero_extend_X e i' (not_exists.1 h))).iso
      (((F.mapHomologicalComplex c).obj K).isZero_extend_X e i' (not_exists.1 h))

private lemma mapExtendXIso_hom {i : ι} {i' : ι'} (hi : e.f i = i') :
    (mapExtendXIso F K e i').hom = F.map (K.extendXIso e hi).hom ≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e hi).inv := by
  have h : ∃ i, e.f i = i' := ⟨i, hi⟩
  obtain rfl : h.choose = i := e.injective_f (h.choose_spec.trans hi.symm)
  simp [mapExtendXIso, h]

/-- A functor that preserves zero morphisms commutes with extension by zero. -/
private noncomputable def mapExtendIso :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e :=
  HomologicalComplex.Hom.isoOfComponents (mapExtendXIso F K e) (by
    intro i' j' _
    by_cases hi : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi
      by_cases hj : ∃ j, e.f j = j'
      · obtain ⟨j, hj⟩ := hj
        rw [mapExtendXIso_hom F K e hi, mapExtendXIso_hom F K e hj,
          HomologicalComplex.extend_d_eq _ _ hi hj]
        change _ = F.map ((K.extend e).d i' j') ≫ _
        rw [HomologicalComplex.extend_d_eq _ _ hi hj]
        rw [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp_assoc, Category.assoc,
          Category.assoc, Iso.inv_hom_id, Category.comp_id, F.map_comp, Category.assoc]
        simp
      · exact (HomologicalComplex.isZero_extend_X _ e j' (not_exists.1 hj)).eq_of_tgt _ _
    · exact (F.map_isZero (K.isZero_extend_X e i' (not_exists.1 hi))).eq_of_src _ _)

end Extend

/-- Tensoring the extended Koszul cochain complex of a sequence with `M` gives the extension of
the tensored Koszul complex. -/
private noncomputable def tensorKoszulCochainIso {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] {n : ℕ} (s : Fin n → R) :
    ((coefficientTensorFunctor (R := R) M).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R)).obj
          (Koszul.seqComplex s)) ≅
      (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{max u v} R)).obj
        (Koszul.seqComplexTensor s M) :=
  mapExtendIso (coefficientTensorFunctor M) (Koszul.seqComplex s)
      ComplexShape.embeddingDownNat ≪≫
    (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{max u v} R)).mapIso
      (tensorSeqIso M s)

private lemma isZero_extended {R : Type u} [CommRing R]
    (K : ChainComplex (ModuleCat.{v} R) ℕ) (i : ℕ)
    (h : Limits.IsZero (K.homology i)) :
    Limits.IsZero ((K.extend ComplexShape.embeddingDownNat).homology (-(i : ℤ))) := by
  exact h.of_iso (K.extendHomologyIso ComplexShape.embeddingDownNat (by simp))

private lemma isZero_mapped_koszul {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] {n : ℕ} (s : Fin n → R) (i : ℕ)
    (h : Limits.IsZero ((Koszul.seqComplexTensor s M).homology i)) :
    Limits.IsZero
      (((((coefficientTensorFunctor (R := R) M).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((Koszul.seqComplex s).extend ComplexShape.embeddingDownNat))).homology (-(i : ℤ))) := by
  have hz := isZero_extended (Koszul.seqComplexTensor s M) i h
  exact hz.of_iso ((HomologicalComplex.homologyFunctor _ _ (-(i : ℤ))).mapIso
    (tensorKoszulCochainIso M s))

private lemma isZero_mapped_shifted_koszul {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] {n : ℕ} (s : Fin n → R) (i : ℕ)
    (h : Limits.IsZero ((Koszul.seqComplexTensor s M).homology i)) :
    Limits.IsZero
      (((((coefficientTensorFunctor (R := R) M).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((Koszul.seqComplex s).extend ComplexShape.embeddingDownNat)⟦(-1 : ℤ)⟧))).homology
          (-(i : ℤ) + 1)) := by
  let F := coefficientTensorFunctor (R := R) M
  let K := (Koszul.seqComplex s).extend ComplexShape.embeddingDownNat
  have hz := isZero_mapped_koszul M s i h
  let e₁ : ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K⟦(-1 : ℤ)⟧)).homology
        (-(i : ℤ) + 1) ≅
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)⟦(-1 : ℤ)⟧).homology
        (-(i : ℤ) + 1) :=
    (HomologicalComplex.homologyFunctor _ _ (-(i : ℤ) + 1)).mapIso
      ((F.mapCochainComplexShiftIso (-1)).app K)
  let e₂ : (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)⟦(-1 : ℤ)⟧).homology
        (-(i : ℤ) + 1) ≅
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology (-(i : ℤ)) := by
      let e := ((HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R)
          (ComplexShape.up ℤ) (0 : ℤ)).shiftIso
            (-1) (-(i : ℤ) + 1) (-(i : ℤ)) (by lia)).app
              ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
      change (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)⟦(-1 : ℤ)⟧).homology
          (-(i : ℤ) + 1) ≅
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology (-(i : ℤ)) at e
      exact e
  exact hz.of_iso (e₁ ≪≫ e₂)

/-- If the tensored Koszul complexes of `Fin.snoc s f` and of `Fin.snoc s g` have vanishing
homology in degree `i`, then so does that of `Fin.snoc s (f * g)`. -/
private lemma product_homology_isZero {R : Type u} [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] {n : ℕ} (s : Fin n → R)
    (f g : R) (i : ℕ)
    (hf : Limits.IsZero ((Koszul.seqComplexTensor (Fin.snoc s f) M).homology i))
    (hg : Limits.IsZero ((Koszul.seqComplexTensor (Fin.snoc s g) M).homology i)) :
    Limits.IsZero ((Koszul.seqComplexTensor (Fin.snoc s (f * g)) M).homology i) := by
  let K (a : R) : CochainComplex (ModuleCat.{u} R) ℤ :=
    (Koszul.seqComplex (Fin.snoc s a)).extend ComplexShape.embeddingDownNat
  obtain ⟨ψ, ⟨e⟩⟩ :=
    Koszul.exists_homotopyEquiv_koszulComplex_snoc_mul_mappingCone s f g
  let F := coefficientTensorFunctor (R := R) M
  let FC := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let e' : HomotopyEquiv
      ((Koszul.seqComplexTensor (Fin.snoc s (f * g)) M).extend
        ComplexShape.embeddingDownNat)
      (CochainComplex.mappingCone (FC.map ψ)) :=
    (HomotopyEquiv.ofIso (tensorKoszulCochainIso M (Fin.snoc s (f * g))).symm).trans
      ((F.mapHomotopyEquiv e).trans
        (HomotopyEquiv.ofIso (CochainComplex.mappingCone.mapHomologicalComplexIso ψ F)))
  have hY : Limits.IsZero ((FC.obj (K g)).homology (-(i : ℤ))) :=
    isZero_mapped_koszul M (Fin.snoc s g) i hg
  have hX : Limits.IsZero ((FC.obj ((K f)⟦(-1 : ℤ)⟧)).homology (-(i : ℤ) + 1)) :=
    isZero_mapped_shifted_koszul M (Fin.snoc s f) i hf
  have hc : Limits.IsZero
      ((CochainComplex.mappingCone (FC.map ψ)).homology (-(i : ℤ))) :=
    isZero_mappingCone_homology (FC.map ψ) (-(i : ℤ)) hY hX
  have hext : Limits.IsZero
      (((Koszul.seqComplexTensor (Fin.snoc s (f * g)) M).extend
        ComplexShape.embeddingDownNat).homology (-(i : ℤ))) :=
    hc.of_iso (e'.toHomologyIso (-(i : ℤ)))
  exact hext.of_iso
    ((Koszul.seqComplexTensor (Fin.snoc s (f * g)) M).extendHomologyIso
      ComplexShape.embeddingDownNat (by simp)).symm

/-- Adjoining a product to a finite sequence preserves both `M`-`H₁`-regularity and
`M`-Koszul-regularity when adjoining each factor separately has the corresponding property. -/
@[stacks 062G]
theorem isH1RegularOn_and_isKoszulRegularOn_snoc_mul
    {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]
    {n : ℕ} (s : Fin n → R) (f g : R) :
    ((Koszul.IsH1RegularOn (Fin.snoc s f) M ∧
        Koszul.IsH1RegularOn (Fin.snoc s g) M) →
      Koszul.IsH1RegularOn (Fin.snoc s (f * g)) M) ∧
    ((Koszul.IsKoszulRegularOn (Fin.snoc s f) M ∧
        Koszul.IsKoszulRegularOn (Fin.snoc s g) M) →
      Koszul.IsKoszulRegularOn (Fin.snoc s (f * g)) M) := by
  constructor
  · rintro ⟨hf, hg⟩
    exact product_homology_isZero M s f g 1 hf hg
  · rintro ⟨hf, hg⟩ i hi
    exact product_homology_isZero M s f g i (hf i hi) (hg i hi)

end SnocMul

end Koszul
