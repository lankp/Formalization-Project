/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/SpreadingOut/Flat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

public import Preliminaries.CommutativeAlgebra.Flat.ColimitTrivialRelation
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.TorVanishing
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.Criterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriterionVariant.BaseChangeSquare

/-!
# Flatness at a finite stage

Let `(A_λ → B_λ, N_λ)` be a directed system of local homomorphisms of Noetherian local rings and
finite `B_λ`-modules, with colimit `(R → S, M)`, such that `B_μ` is a localization of
`B_λ ⊗_{A_λ} A_μ` at a prime and `N_μ = N_λ ⊗_{B_λ} B_μ` for `λ ≤ μ`. This is an *approximating
system* in the docstrings below;
`RingHom.EssentiallyOfFinitePresentation.exists_isColimit_essFiniteType_module` constructs one.

## Main results

* `Module.Flat.exists_ge_flat_of_isColimit_of_rTensor_subtype_injective`: the local criterion of
  flatness for an ideal of `R` passes to a finite stage.
* `Module.Flat.exists_ge_flat_of_isColimit`: if `M` is flat over `R`, then for every `λ` there is
  `μ ≥ λ` such that `N_μ` is flat over `A_μ`.
* `CommRingCat.exists_isLocalization_tensorProduct_of_pushout`: a localization of the pushout in
  `CommRingCat` at a prime is one of the tensor product.

## References

* [Stacks Project, Tag 00R6](https://stacks.math.columbia.edu/tag/00R6)
-/

@[expose] public section

universe u

open CategoryTheory Limits
open scoped TensorProduct

private theorem CommRingCat.exists_isLocalization_tensorProduct_of_pushout_aux
    {Ri Si Rj Sj : Type u} [CommRing Ri] [CommRing Si] [CommRing Rj] [CommRing Sj] [Algebra Ri Si]
    [Algebra Ri Rj] [Algebra Si Sj] [Algebra Rj Sj] [Algebra Ri Sj] [IsScalarTower Ri Si Sj]
    [IsScalarTower Ri Rj Sj] [Algebra (Si ⊗[Ri] Rj) Sj]
    (sq : CommRingCat.ofHom (algebraMap Ri Si) ≫ CommRingCat.ofHom (algebraMap Si Sj)
      = CommRingCat.ofHom (algebraMap Ri Rj) ≫ CommRingCat.ofHom (algebraMap Rj Sj))
    (hpo : IsPushout (ofHom (algebraMap Ri Si)) (ofHom (algebraMap Ri Rj))
      (ofHom Algebra.TensorProduct.includeLeftRingHom)
      (ofHom Algebra.TensorProduct.includeRight.toRingHom)) :
    let _instP : Algebra ↑(pushout (CommRingCat.ofHom (algebraMap Ri Si))
        (CommRingCat.ofHom (algebraMap Ri Rj))) Sj :=
      (pushout.desc (CommRingCat.ofHom (algebraMap Si Sj))
        (CommRingCat.ofHom (algebraMap Rj Sj)) sq).hom.toAlgebra
    let can : (Si ⊗[Ri] Rj) →ₐ[Ri] Sj := Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom Ri Si Sj) (IsScalarTower.toAlgHom Ri Rj Sj)
    (∀ x, algebraMap (Si ⊗[Ri] Rj) Sj x
      = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom Ri Si Sj)
      (IsScalarTower.toAlgHom Ri Rj Sj) x) →
    hpo.isoPushout.inv ≫ CommRingCat.ofHom can.toRingHom
      = pushout.desc (CommRingCat.ofHom (algebraMap Si Sj))
      (CommRingCat.ofHom (algebraMap Rj Sj)) sq →
    let e : Si ⊗[Ri] Rj ≃+* ↑(pushout (ofHom (algebraMap Ri Si)) (ofHom (algebraMap Ri Rj))) :=
      hpo.isoPushout.commRingCatIsoToRingEquiv
    ∀ (x : Si ⊗[Ri] Rj),
      (algebraMap (Si ⊗[Ri] Rj) Sj) x =
        (algebraMap (↑(pushout (ofHom (algebraMap Ri Si)) (ofHom (algebraMap Ri Rj)))) Sj)
          (e x) := by
  intro instP can hmap key e x
  rw [hmap x]
  have : (pushout.desc (CommRingCat.ofHom (algebraMap Si Sj))
      (CommRingCat.ofHom (algebraMap Rj Sj)) sq).hom (e x) = can x := by
    rw [← key]
    change (CommRingCat.ofHom can.toRingHom).hom (hpo.isoPushout.inv.hom (e x)) = can x
    have : hpo.isoPushout.inv.hom (e x) = x := e.symm_apply_apply x
    rw [this]; rfl
  exact this.symm

/-- If `Sj` is a localization at a prime of the pushout of `Ri → Si` and `Ri → Rj` in
`CommRingCat`, for the algebra structure given by `pushout.desc`, then `Sj` is a localization of
`Si ⊗[Ri] Rj` at some submonoid, for the algebra structure given by
`Algebra.TensorProduct.productMap`. -/
theorem CommRingCat.exists_isLocalization_tensorProduct_of_pushout
    {Ri Si Rj Sj : Type u} [CommRing Ri] [CommRing Si] [CommRing Rj] [CommRing Sj]
    [Algebra Ri Si] [Algebra Ri Rj] [Algebra Si Sj] [Algebra Rj Sj] [Algebra Ri Sj]
    [IsScalarTower Ri Si Sj] [IsScalarTower Ri Rj Sj] [Algebra (Si ⊗[Ri] Rj) Sj]
    (hmap : ∀ x, algebraMap (Si ⊗[Ri] Rj) Sj x
      = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom Ri Si Sj)
          (IsScalarTower.toAlgHom Ri Rj Sj) x)
    (sq : CommRingCat.ofHom (algebraMap Ri Si) ≫ CommRingCat.ofHom (algebraMap Si Sj)
      = CommRingCat.ofHom (algebraMap Ri Rj) ≫ CommRingCat.ofHom (algebraMap Rj Sj))
    (H : letI := (pushout.desc (CommRingCat.ofHom (algebraMap Si Sj))
          (CommRingCat.ofHom (algebraMap Rj Sj)) sq).hom.toAlgebra
      ∃ (q : Ideal ↑(pushout (CommRingCat.ofHom (algebraMap Ri Si))
          (CommRingCat.ofHom (algebraMap Ri Rj)))) (_ : q.IsPrime),
        IsLocalization q.primeCompl Sj) :
    ∃ T : Submonoid (Si ⊗[Ri] Rj), IsLocalization T Sj := by
  let instP : Algebra ↑(pushout (CommRingCat.ofHom (algebraMap Ri Si))
      (CommRingCat.ofHom (algebraMap Ri Rj))) Sj :=
    (pushout.desc (CommRingCat.ofHom (algebraMap Si Sj))
      (CommRingCat.ofHom (algebraMap Rj Sj)) sq).hom.toAlgebra
  obtain ⟨q, _, hloc⟩ := H
  have := hloc
  have hpo := CommRingCat.isPushout_tensorProduct Ri Si Rj
  set can : (Si ⊗[Ri] Rj) →ₐ[Ri] Sj := Algebra.TensorProduct.productMap
    (IsScalarTower.toAlgHom Ri Si Sj) (IsScalarTower.toAlgHom Ri Rj Sj) with hcan
  have key : hpo.isoPushout.inv ≫ CommRingCat.ofHom can.toRingHom
      = pushout.desc (CommRingCat.ofHom (algebraMap Si Sj))
          (CommRingCat.ofHom (algebraMap Rj Sj)) sq := by
    apply pushout.hom_ext
    · rw [← Category.assoc, hpo.inl_isoPushout_inv, pushout.inl_desc]
      ext x; simp [hcan]
    · rw [← Category.assoc, hpo.inr_isoPushout_inv, pushout.inr_desc]
      ext x; simp [hcan]
  set e : (Si ⊗[Ri] Rj) ≃+* ↑(pushout (CommRingCat.ofHom (algebraMap Ri Si))
      (CommRingCat.ofHom (algebraMap Ri Rj))) :=
    hpo.isoPushout.commRingCatIsoToRingEquiv with he
  refine ⟨Submonoid.comap (e : (Si ⊗[Ri] Rj) →+* _) q.primeCompl, ?_⟩
  refine IsLocalization.of_ringEquiv_left (M₁ := q.primeCompl) e ?_ ?_
  · exact Submonoid.map_comap_eq_of_surjective e.surjective _
  · exact CommRingCat.exists_isLocalization_tensorProduct_of_pushout_aux sq hpo hmap key

namespace Module.Flat

/-- Let `M` be a finite module over a noetherian `R`-algebra `S` and `a : Fin n → R`. The families
`v` with `∑ aₖ vₖ = 0` are generated over `S` by finitely many. -/
private theorem exists_generating_relations {R M : Type*} (S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing S] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Module.Finite S M] {n : ℕ} (a : Fin n → R) :
    ∃ (p : ℕ) (w : Fin p → Fin n → M), (∀ q, ∑ k, a k • w q k = 0) ∧
      ∀ v : Fin n → M, ∑ k, a k • v k = 0 → ∃ b : Fin p → S, ∀ k, v k = ∑ q, b q • w q k := by
  let Ψ : (Fin n → M) →ₗ[S] M := ∑ k, algebraMap R S (a k) • LinearMap.proj k
  have hΨ (v : Fin n → M) : Ψ v = ∑ k, a k • v k := by simp [Ψ]
  obtain ⟨p, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (LinearMap.ker Ψ))
  refine ⟨p, w, fun q ↦ (hΨ _).symm.trans
    (hw ▸ Submodule.subset_span ⟨q, rfl⟩ : w q ∈ LinearMap.ker Ψ), fun v hv ↦ ?_⟩
  have hv : v ∈ Submodule.span S (Set.range w) := hw ▸ (hΨ v).trans hv
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hv
  exact ⟨b, fun k ↦ by simp [← hb]⟩

section System

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  {Λ : Type u} [Preorder Λ] {A : Λ ⥤ CommRingCat.{u}} {N : Λ ⥤ AddCommGrpCat.{u}}
  {ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)} (I : Ideal R)

private theorem map_mem_comap {i j : Λ} (h : i ⟶ j) {x : A.obj i}
    (hx : x ∈ I.comap (ρ.app i).hom) : A.map h x ∈ I.comap (ρ.app j).hom := by
  have : (ρ.app j (A.map h x) : R) = ρ.app i x := by simp
  exact Ideal.mem_comap.2 ((congrArg (· ∈ I) this).mpr hx)

/-- Suppose that a relation `∑ₖ pₖ xₖ = 0` with `pₖ ∈ I` and `xₖ ∈ M` implies `∑ₖ pₖ ⊗ xₖ = 0`.
Then finitely many relations at a stage `i` satisfy this at every stage from some `j ≥ i` on. -/
private theorem exists_ge_forall_sum_tmul_eq_zero [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    (mod : ∀ i, Module (A.obj i) (N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (b : A.obj i) (m : N.obj i),
      N.map h (b • m) = A.map h b • N.map h m)
    {ν : N ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M)}
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (hM : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν))
    (hν : ∀ (i : Λ) (b : A.obj i) (m : N.obj i),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := R) (β := M) (ρ.app i b) (ν.app i m))
    (hTor : ∀ {n : ℕ} (p : Fin n → ↥I) (u : Fin n → M),
      (∑ k, HSMul.hSMul (α := R) (β := M) (p k : R) (u k) = 0) →
      ∑ k, (p k) ⊗ₜ[R] (u k) = (0 : ↥I ⊗[R] M))
    {i : Λ} {n p : ℕ} (a : Fin n → ↥(I.comap (ρ.app i).hom)) (w : Fin p → Fin n → N.obj i)
    (hw : ∀ q, ∑ k, HSMul.hSMul (α := ↑(A.obj i)) (β := ↑(N.obj i)) (a k : A.obj i) (w q k) = 0) :
    ∃ j₀, i ≤ j₀ ∧ ∀ (j : Λ) (_ : j₀ ≤ j) (h : i ⟶ j) (q : Fin p),
      ∑ k, (⟨A.map h (a k), map_mem_comap I h (a k).2⟩ : ↥(I.comap (ρ.app j).hom))
        ⊗ₜ[↑(A.obj j)] (N.map h (w q k)) = 0 := by
  have hcore (q : Fin p) := Ideal.exists_hom_tmul_eq_zero_of_isColimit mod hsmul hR hM hν I
    (fun k ↦ (a k : A.obj i)) (w q) (fun k ↦ ⟨(ρ.app i (a k : A.obj i) : R), (a k).2⟩)
    (fun _ ↦ rfl) (fun k ↦ ν.app i (w q k)) (fun _ ↦ rfl) <| hTor _ _ <| by
      have h0 : ∑ k, (ν.app i ((a k : A.obj i) • w q k) : M) = 0 := by
        rw [← map_sum (ν.app i).hom, hw q]
        exact map_zero (ν.app i).hom
      simpa only [hν] using h0
  choose j hj hmem hz using hcore
  obtain ⟨j₀, hj₀⟩ := Finite.exists_le
    (fun s : Option (Fin p) ↦ s.elim i j)
  exact ⟨j₀, hj₀ none, fun l hl h q ↦ Ideal.tmul_eq_zero_of_mapOfSystem mod hsmul I (hj q)
    (homOfLE ((hj₀ (some q)).trans hl)) h (fun k ↦ (a k : A.obj i)) (w q) (hmem q) _ (hz q)⟩

/-- Let `N i` be a finite module over a noetherian `A i`-algebra `S`, with `A i` noetherian. There
are generators `a` of the ideal `I_i` and finitely many generators over `S` of the relations
`∑ₖ aₖ vₖ = 0` that become zero in `I_j ⊗ N j` at every stage `j` from some `j₀ ≥ i` on. -/
private theorem exists_generating_relations_ge [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    (mod : ∀ i, Module (A.obj i) (N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (b : A.obj i) (m : N.obj i),
      N.map h (b • m) = A.map h b • N.map h m)
    {ν : N ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M)}
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (hM : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν))
    (hν : ∀ (i : Λ) (b : A.obj i) (m : N.obj i),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := R) (β := M) (ρ.app i b) (ν.app i m))
    (hTor : ∀ {n : ℕ} (p : Fin n → ↥I) (u : Fin n → M),
      (∑ k, HSMul.hSMul (α := R) (β := M) (p k : R) (u k) = 0) →
      ∑ k, (p k) ⊗ₜ[R] (u k) = (0 : ↥I ⊗[R] M))
    (i : Λ) [IsNoetherianRing (A.obj i)] (S : Type*) [CommRing S] [Algebra (A.obj i) S]
    [IsNoetherianRing S] [Module S (N.obj i)] [IsScalarTower (A.obj i) S (N.obj i)]
    [Module.Finite S (N.obj i)] :
    ∃ (n p : ℕ) (a : Fin n → ↥(I.comap (ρ.app i).hom)) (w : Fin p → Fin n → N.obj i) (j₀ : Λ),
      i ≤ j₀ ∧ Ideal.span (Set.range fun k ↦ (a k : A.obj i)) = I.comap (ρ.app i).hom ∧
      (∀ v : Fin n → N.obj i, ∑ k, (a k : A.obj i) • v k = 0 →
        ∃ b : Fin p → S, ∀ k, v k = ∑ q, b q • w q k) ∧
      ∀ (j : Λ) (_ : j₀ ≤ j) (h : i ⟶ j) (q : Fin p),
        ∑ k, (⟨A.map h (a k), map_mem_comap I h (a k).2⟩ : ↥(I.comap (ρ.app j).hom))
          ⊗ₜ[↑(A.obj j)] (N.map h (w q k)) = 0 := by
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (Ideal.fg_of_isNoetherianRing (I.comap (ρ.app i).hom))
  let a (k : Fin n) : ↥(I.comap (ρ.app i).hom) := ⟨g k, hg ▸ Submodule.subset_span ⟨k, rfl⟩⟩
  obtain ⟨p, w, hw, hwspan⟩ := exists_generating_relations (M := N.obj i) S g
  obtain ⟨j₀, hij₀, hz⟩ := exists_ge_forall_sum_tmul_eq_zero I mod hsmul hR hM hν hTor a w hw
  exact ⟨n, p, a, w, j₀, hij₀, hg, hwspan, hz⟩

end System

/-- Let `S'` be a localization of `S ⊗_R R'` and `M'` the base change of `M` to `S'`, let `I` and
`J ⊇ I R'` be ideals of `R` and `R'` with `M/IM` and `M'/JM'` flat over `R/I` and `R'/J`. Suppose
that `I` is generated by `a₁, …, aₙ` and that generators `w` of the relations `∑ aₖ vₖ = 0` in `M`
satisfy `∑ aₖ ⊗ wₖ = 0` in `J ⊗ M'`. Then `M'` is flat over `R'`. -/
private theorem of_sum_tmul_eq_zero {R R' S S' M M' : Type*} [CommRing R] [CommRing R']
    [CommRing S] [CommRing S'] [IsLocalRing R'] [IsNoetherianRing R'] [IsLocalRing S']
    [IsNoetherianRing S'] [Algebra R S] [Algebra R R'] [Algebra S S'] [Algebra R' S']
    [Algebra R S'] [IsScalarTower R S S'] [IsScalarTower R R' S'] [IsLocalHom (algebraMap R' S')]
    [Algebra (S ⊗[R] R') S']
    (hmap : ∀ x, algebraMap (S ⊗[R] R') S' x = Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom R S S') (IsScalarTower.toAlgHom R R' S') x)
    (T : Submonoid (S ⊗[R] R')) [IsLocalization T S'] [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [Module.Finite S M] [AddCommGroup M'] [Module R M'] [Module S M']
    [Module R' M'] [Module S' M'] [IsScalarTower R S M'] [IsScalarTower R R' M']
    [IsScalarTower S S' M'] [IsScalarTower R' S' M'] {I : Ideal R} {J : Ideal R'}
    (hJ : ∀ a ∈ I, algebraMap R R' a ∈ J) (hJtop : J ≠ ⊤) (f : M →ₗ[S] M') (hf : IsBaseChange S' f)
    (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (hflatJ : Module.Flat (R' ⧸ J) (M' ⧸ (J • (⊤ : Submodule R' M')))) {n p : ℕ} (a : Fin n → I)
    (ha : Ideal.span (Set.range fun k ↦ (a k : R)) = I) (w : Fin p → Fin n → M)
    (hw : ∀ v : Fin n → M, ∑ k, (a k : R) • v k = 0 →
      ∃ b : Fin p → S, ∀ k, v k = ∑ q, b q • w q k)
    (hz : ∀ q, ∑ k, (⟨algebraMap R R' (a k), hJ _ (a k).2⟩ : J) ⊗ₜ[R'] f (w q k) = 0) :
    Module.Flat R' M' := by
  have : IsScalarTower S (S ⊗[R] R') S' := .of_algebraMap_eq fun b ↦ by simp [hmap]
  have key (L : I ⊗[R] M →ₗ[R] J ⊗[R'] M')
      (hL : ∀ k m, L (a k ⊗ₜ m) = (⟨algebraMap R R' (a k), hJ _ (a k).2⟩ : J) ⊗ₜ f m) :
      LinearMap.ker (I.subtype.rTensor M) ≤ LinearMap.ker L :=
    Module.sum_tmul_eq_zero_of_mem_ker_rTensor' (S' := S') a ha f _ L.toAddMonoidHom hL w hw hz
  exact of_flat_quotient_of_tor_one_map_eq_zero_of_mem (RingHom.ext fun x ↦ by simp [hmap]) T I J hJ
    hJtop f hf hflat hflatJ (key _ fun _ _ ↦ rfl)

/-- The case of `Module.Flat.of_sum_tmul_eq_zero` for a map `h : i ⟶ j` of an approximating system
`(A i → B i, N i)` and the ideals `I_i` and `I_j`. -/
private theorem of_sum_tmul_eq_zero_of_hom {R : Type u} [CommRing R] {Λ : Type u} [Preorder Λ]
    {A B : Λ ⥤ CommRingCat.{u}} {φ : A ⟶ B} {N : Λ ⥤ AddCommGrpCat.{u}}
    {ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)} (mod : ∀ i, Module (B.obj i) (N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (b : B.obj i) (m : N.obj i),
      N.map h (b • m) = B.map h b • N.map h m)
    (modA : ∀ i, Module (A.obj i) (N.obj i))
    (hmodA : ∀ (i : Λ) (x : A.obj i) (m : N.obj i), x • m = (φ.app i x : B.obj i) • m)
    {i j : Λ} (h : i ⟶ j) [IsLocalRing (A.obj j)] [IsLocalRing (B.obj j)]
    [IsLocalHom (φ.app j).hom] [IsNoetherianRing (A.obj j)] [IsNoetherianRing (B.obj j)]
    [Module.Finite (B.obj i) (N.obj i)]
    (hBloc : letI := (pushout.desc (B.map h) (φ.app j) (φ.naturality h).symm).hom.toAlgebra
      ∃ (q : Ideal ↑(pushout (φ.app i) (A.map h))) (_ : q.IsPrime),
        IsLocalization q.primeCompl ↑(B.obj j))
    (hNbc : letI : Algebra ↑(B.obj i) ↑(B.obj j) := (B.map h).hom.toAlgebra
      letI : Module ↑(B.obj i) ↑(N.obj j) := Module.compHom _ (B.map h).hom
      letI : IsScalarTower ↑(B.obj i) ↑(B.obj j) ↑(N.obj j) := .of_algebraMap_smul fun _ _ ↦ rfl
      IsBaseChange ↑(B.obj j)
        (⟨(N.map h).hom.toAddHom, hsmul h⟩ : ↑(N.obj i) →ₗ[↑(B.obj i)] ↑(N.obj j)))
    (I : Ideal R) (hI : I ≠ ⊤)
    (hQi : Module.Flat (↑(A.obj i) ⧸ I.comap (ρ.app i).hom)
      (↑(N.obj i) ⧸ (I.comap (ρ.app i).hom • (⊤ : Submodule ↑(A.obj i) ↑(N.obj i)))))
    (hQj : Module.Flat (↑(A.obj j) ⧸ I.comap (ρ.app j).hom)
      (↑(N.obj j) ⧸ (I.comap (ρ.app j).hom • (⊤ : Submodule ↑(A.obj j) ↑(N.obj j)))))
    {n p : ℕ} (a : Fin n → ↥(I.comap (ρ.app i).hom))
    (ha : Ideal.span (Set.range fun k ↦ (a k : A.obj i)) = I.comap (ρ.app i).hom)
    (w : Fin p → Fin n → N.obj i)
    (hw : ∀ v : Fin n → N.obj i, ∑ k, (a k : A.obj i) • v k = 0 →
      ∃ b : Fin p → B.obj i, ∀ k, v k = ∑ q, b q • w q k)
    (hz : ∀ q, ∑ k, (⟨A.map h (a k), map_mem_comap I h (a k).2⟩ : ↥(I.comap (ρ.app j).hom))
      ⊗ₜ[↑(A.obj j)] (N.map h (w q k)) = 0) :
    Module.Flat ↑(A.obj j) ↑(N.obj j) := by
  have hnat (x : A.obj i) : (φ.app j (A.map h x) : B.obj j) = B.map h (φ.app i x) := by simp
  let algAB (k : Λ) : Algebra (A.obj k) (B.obj k) := (φ.app k).hom.toAlgebra
  have towAB (k : Λ) : IsScalarTower (A.obj k) (B.obj k) (N.obj k) :=
    .of_algebraMap_smul fun x m ↦ (hmodA k x m).symm
  let : Algebra (A.obj i) (A.obj j) := (A.map h).hom.toAlgebra
  let : Algebra (B.obj i) (B.obj j) := (B.map h).hom.toAlgebra
  let : Algebra (A.obj i) (B.obj j) := ((B.map h).hom.comp (φ.app i).hom).toAlgebra
  have : IsScalarTower (A.obj i) (B.obj i) (B.obj j) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (A.obj i) (A.obj j) (B.obj j) :=
    .of_algebraMap_eq fun x ↦ (hnat x).symm
  let : Module (B.obj i) (N.obj j) := Module.compHom _ (B.map h).hom
  let : Module (A.obj i) (N.obj j) := Module.compHom _ ((B.map h).hom.comp (φ.app i).hom)
  have : IsScalarTower (A.obj i) (B.obj i) (N.obj j) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower (A.obj i) (A.obj j) (N.obj j) :=
    .of_algebraMap_smul fun x m ↦ (hmodA j _ m).trans (congrArg (fun y : B.obj j ↦ y • m) (hnat x))
  have : IsScalarTower (B.obj i) (B.obj j) (N.obj j) := .of_algebraMap_smul fun _ _ ↦ rfl
  let : Algebra (B.obj i ⊗[A.obj i] A.obj j) (B.obj j) := (Algebra.TensorProduct.productMap
    (IsScalarTower.toAlgHom (A.obj i) (B.obj i) (B.obj j))
    (IsScalarTower.toAlgHom (A.obj i) (A.obj j) (B.obj j))).toRingHom.toAlgebra
  obtain ⟨T, _⟩ := CommRingCat.exists_isLocalization_tensorProduct_of_pushout
    (Ri := A.obj i) (Si := B.obj i) (Rj := A.obj j) (Sj := B.obj j)
    (fun _ ↦ rfl) (φ.naturality h).symm hBloc
  exact of_sum_tmul_eq_zero (fun _ ↦ rfl) T (fun x hx ↦ map_mem_comap I h hx)
    (Ideal.comap_ne_top _ hI) ⟨(N.map h).hom.toAddHom, hsmul h⟩ hNbc hQi hQj a ha w hw hz

/-- Let `(A i → B i, N i)` be an approximating system with colimit `(R → S, M)`, let `I ≠ R` be an
ideal of `R` and `I_k` its inverse image in `A k`. Suppose that every relation `∑ₖ pₖ xₖ = 0` with
`pₖ ∈ I` and `xₖ ∈ M` implies `∑ₖ pₖ ⊗ xₖ = 0` in `I ⊗_R M`, and that `N k / I_k N k` is flat over
`A k / I_k` for cofinally many `k`. Then for every `i` there is `j ≥ i` such that `N j` is flat over
`A j`. -/
theorem exists_ge_flat_of_isColimit_of_rTensor_subtype_injective
    {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    {Λ : Type u} [Preorder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    {A B : Λ ⥤ CommRingCat.{u}} {φ : A ⟶ B} {N : Λ ⥤ AddCommGrpCat.{u}}
    (mod : ∀ i, Module (B.obj i) (N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (b : B.obj i) (m : N.obj i),
      N.map h (b • m) = B.map h b • N.map h m)
    {ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)}
    {σ : B ⟶ (Functor.const Λ).obj (CommRingCat.of S)}
    {ν : N ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M)}
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (hM : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν))
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S))
    (hν : ∀ (i : Λ) (b : B.obj i) (m : N.obj i),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (ν.app i m))
    (hAlocal : ∀ i, IsLocalRing (A.obj i)) (hBlocal : ∀ i, IsLocalRing (B.obj i))
    (hφlocal : ∀ i, IsLocalHom (φ.app i).hom)
    (hAft : ∀ i, Algebra.EssFiniteType ℤ (A.obj i))
    (hφft : ∀ i, (φ.app i).hom.EssFiniteType)
    (hNfin : ∀ i, Module.Finite (B.obj i) (N.obj i))
    (hBloc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI := (pushout.desc (B.map h) (φ.app j) (φ.naturality h).symm).hom.toAlgebra
      ∃ (q : Ideal ↑(pushout (φ.app i) (A.map h))) (_ : q.IsPrime),
        IsLocalization q.primeCompl ↑(B.obj j))
    (hNbc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI : Algebra ↑(B.obj i) ↑(B.obj j) := (B.map h).hom.toAlgebra
      letI : Module ↑(B.obj i) ↑(N.obj j) := Module.compHom _ (B.map h).hom
      letI : IsScalarTower ↑(B.obj i) ↑(B.obj j) ↑(N.obj j) :=
        .of_algebraMap_smul fun _ _ ↦ rfl
      IsBaseChange ↑(B.obj j)
        (⟨(N.map h).hom.toAddHom, hsmul h⟩ : ↑(N.obj i) →ₗ[↑(B.obj i)] ↑(N.obj j)))
    (I : Ideal R) (hI : I ≠ ⊤)
    (hTor : ∀ {n : ℕ} (p : Fin n → ↥I) (u : Fin n → M),
      (∑ k, HSMul.hSMul (α := R) (β := M) (p k : R) (u k) = 0) →
      ∑ k, (p k) ⊗ₜ[R] (u k) = (0 : ↥I ⊗[R] M))
    (hQflat : ∀ k : Λ, ∃ m, k ≤ m ∧
      (letI : Module ↑(A.obj m) ↑(N.obj m) := Module.compHom _ (φ.app m).hom
       Module.Flat (↑(A.obj m) ⧸ I.comap (ρ.app m).hom)
         (↑(N.obj m) ⧸ ((I.comap (ρ.app m).hom) • (⊤ : Submodule ↑(A.obj m) ↑(N.obj m))))))
    (i₀ : Λ) :
    ∃ j, i₀ ≤ j ∧
      (letI : Module ↑(A.obj j) ↑(N.obj j) := Module.compHom _ (φ.app j).hom
       Module.Flat ↑(A.obj j) ↑(N.obj j)) := by
  obtain ⟨i, hi₀i, hQi⟩ := hQflat i₀
  have hnat ⦃k l : Λ⦄ (h : k ⟶ l) (x : A.obj k) :
      (φ.app l (A.map h x) : B.obj l) = B.map h (φ.app k x) := by simp
  let modA (k : Λ) : Module (A.obj k) (N.obj k) := Module.compHom _ (φ.app k).hom
  have hνA (k : Λ) (x : A.obj k) (m : N.obj k) :
      (ν.app k (x • m) : M) = HSMul.hSMul (α := R) (β := M) (ρ.app k x) (ν.app k m) := by
    have h : (σ.app k (φ.app k x) : S) = algebraMap R S (ρ.app k x) := by
      simpa using ConcreteCategory.congr_hom (hφ k) x
    exact (hν k (φ.app k x) m).trans <|
      (congrArg (fun s : S ↦ HSMul.hSMul (β := M) s (ν.app k m)) h).trans (algebraMap_smul S _ _)
  have hA (k : Λ) : IsNoetherianRing (A.obj k) := Algebra.EssFiniteType.isNoetherianRing ℤ _
  let algAB (k : Λ) : Algebra (A.obj k) (B.obj k) := (φ.app k).hom.toAlgebra
  have towAB (k : Λ) : IsScalarTower (A.obj k) (B.obj k) (N.obj k) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hB (k : Λ) : IsNoetherianRing (B.obj k) :=
    have : Algebra.EssFiniteType (A.obj k) (B.obj k) := hφft k
    Algebra.EssFiniteType.isNoetherianRing (A.obj k) _
  have := hNfin i
  obtain ⟨n, p, a, w, j₀, hij₀, hg, hwspan, hz⟩ := exists_generating_relations_ge I modA
    (fun k l h x m ↦ (hsmul h (φ.app k x) m).trans (congrArg (· • N.map h m) (hnat h x)).symm)
    hR hM hνA hTor i (B.obj i)
  obtain ⟨j, hj₀j, hQj⟩ := hQflat j₀
  let h : i ⟶ j := homOfLE (hij₀.trans hj₀j)
  have := hAlocal j
  have := hBlocal j
  have := hφlocal j
  exact ⟨j, hi₀i.trans (leOfHom h), of_sum_tmul_eq_zero_of_hom mod hsmul modA (fun _ _ _ ↦ rfl) h
    (hBloc h) (hNbc h) I hI hQi hQj a hg w hwspan (hz j hj₀j h)⟩

/-- The legs of a filtered colimit of local rings along local homomorphisms are local, and the
colimit is a local ring. -/
private theorem isLocalRing_of_isColimit {R : Type u} [CommRing R] {Λ : Type u} [Preorder Λ]
    [Nonempty Λ] [IsDirected Λ (· ≤ ·)] {A : Λ ⥤ CommRingCat.{u}}
    {ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)}
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ)) (hA : ∀ i, IsLocalRing (A.obj i))
    (hmap : ∀ ⦃i j : Λ⦄ (h : i ⟶ j), IsLocalHom (A.map h).hom) :
    IsLocalRing R ∧ ∀ i, IsLocalHom (ρ.app i).hom := by
  have hρ ⦃i j : Λ⦄ (h : i ⟶ j) (x : A.obj i) : (ρ.app j (A.map h x) : R) = ρ.app i x := by simp
  have key {i j : Λ} (x : A.obj i) (y : A.obj j) (h : (ρ.app i x : R) = ρ.app j y) :
      ∃ (k : Λ) (f : i ⟶ k) (g : j ⟶ k), A.map f x = A.map g y :=
    (IsColimit.eq_iff A hR).1 h
  have hloc (i : Λ) : IsLocalHom (ρ.app i).hom := by
    refine ⟨fun x hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    obtain ⟨j, y, rfl⟩ := Concrete.isColimit_exists_rep A hR y
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
    obtain ⟨l, f, g, h⟩ := key (A.map (homOfLE hik) x * A.map (homOfLE hjk) y) (1 : A.obj k) <| by
      refine (map_mul (ρ.app k).hom _ _).trans (Eq.trans ?_ (map_one (ρ.app k).hom).symm)
      exact (congrArg₂ (fun a b : R ↦ a * b) (hρ _ x) (hρ _ y)).trans hy
    have hu : IsUnit (A.map (homOfLE hik ≫ f) x) := by
      refine .of_mul_eq_one (A.map (homOfLE hjk ≫ f) y) ?_
      simpa using h
    exact (hmap (homOfLE hik ≫ f)).map_nonunit x hu
  obtain ⟨i₀⟩ := ‹Nonempty Λ›
  have : Nontrivial R := by
    refine ⟨0, 1, fun h ↦ ?_⟩
    have := (hloc i₀).map_nonunit 0 (by simpa [map_zero] using (h ▸ isUnit_one : IsUnit (0 : R)))
    exact not_isUnit_zero this
  refine ⟨.of_isUnit_or_isUnit_one_sub_self fun r ↦ ?_, hloc⟩
  obtain ⟨i, x, rfl⟩ := Concrete.isColimit_exists_rep A hR r
  refine (IsLocalRing.isUnit_or_isUnit_one_sub_self x).imp (·.map (ρ.app i).hom) fun h ↦ ?_
  simpa using h.map (ρ.app i).hom

/-- Let `(A i → B i, N i)` be a directed system as in 00QX, with colimits `R → S` and `M`: each
`A i` is essentially of finite type over `ℤ`, each `A i → B i` is a local homomorphism of local
rings essentially of finite type, each transition map `A i → A j` is local, each `N i` is a finite
`B i`-module, each `B j` is a localization of `B i ⊗_{A i} A j` at a prime ideal, and each `N j` is
the base change of `N i` along `B i → B j`. If `M` is flat over `R`, then for every index `i` there
is `j ≥ i` such that `N j` is flat over `A j`. -/
@[stacks 00R6]
theorem exists_ge_flat_of_isColimit
    {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [Module.Flat R M]
    {Λ : Type u} [Preorder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
    {A B : Λ ⥤ CommRingCat.{u}} {φ : A ⟶ B} {N : Λ ⥤ AddCommGrpCat.{u}}
    (mod : ∀ i, Module (B.obj i) (N.obj i))
    (hsmul : ∀ ⦃i j : Λ⦄ (h : i ⟶ j) (b : B.obj i) (m : N.obj i),
      N.map h (b • m) = B.map h b • N.map h m)
    {ρ : A ⟶ (Functor.const Λ).obj (CommRingCat.of R)}
    {σ : B ⟶ (Functor.const Λ).obj (CommRingCat.of S)}
    {ν : N ⟶ (Functor.const Λ).obj (AddCommGrpCat.of M)}
    (hR : IsColimit (Cocone.mk (CommRingCat.of R) ρ))
    (_hS : IsColimit (Cocone.mk (CommRingCat.of S) σ))
    (hM : IsColimit (Cocone.mk (AddCommGrpCat.of M) ν))
    (hφ : ∀ i, φ.app i ≫ σ.app i = ρ.app i ≫ CommRingCat.ofHom (algebraMap R S))
    (hν : ∀ (i : Λ) (b : B.obj i) (m : N.obj i),
      (ν.app i (b • m) : M) = HSMul.hSMul (α := S) (β := M) (σ.app i b) (ν.app i m))
    (hAlocal : ∀ i, IsLocalRing (A.obj i)) (hBlocal : ∀ i, IsLocalRing (B.obj i))
    (hφlocal : ∀ i, IsLocalHom (φ.app i).hom)
    (hAmaplocal : ∀ ⦃i j : Λ⦄ (h : i ⟶ j), IsLocalHom (A.map h).hom)
    (hAft : ∀ i, Algebra.EssFiniteType ℤ (A.obj i))
    (hφft : ∀ i, (φ.app i).hom.EssFiniteType)
    (hNfin : ∀ i, Module.Finite (B.obj i) (N.obj i))
    (hBloc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI := (pushout.desc (B.map h) (φ.app j) (φ.naturality h).symm).hom.toAlgebra
      ∃ (q : Ideal ↑(pushout (φ.app i) (A.map h))) (_ : q.IsPrime),
        IsLocalization q.primeCompl ↑(B.obj j))
    (hNbc : ∀ ⦃i j : Λ⦄ (h : i ⟶ j),
      letI : Algebra ↑(B.obj i) ↑(B.obj j) := (B.map h).hom.toAlgebra
      letI : Module ↑(B.obj i) ↑(N.obj j) := Module.compHom _ (B.map h).hom
      letI : IsScalarTower ↑(B.obj i) ↑(B.obj j) ↑(N.obj j) :=
        .of_algebraMap_smul fun _ _ ↦ rfl
      IsBaseChange ↑(B.obj j)
        (⟨(N.map h).hom.toAddHom, hsmul h⟩ : ↑(N.obj i) →ₗ[↑(B.obj i)] ↑(N.obj j)))
    (i : Λ) :
    ∃ j, i ≤ j ∧
      (letI : Module ↑(A.obj j) ↑(N.obj j) := Module.compHom _ (φ.app j).hom
       Module.Flat ↑(A.obj j) ↑(N.obj j)) := by
  obtain ⟨_, hρ⟩ := isLocalRing_of_isColimit hR hAlocal hAmaplocal
  refine exists_ge_flat_of_isColimit_of_rTensor_subtype_injective mod hsmul hR hM hφ hν hAlocal
    hBlocal hφlocal hAft hφft hNfin hBloc hNbc (IsLocalRing.maximalIdeal R)
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top (fun p u h ↦ ?_) (fun k ↦ ⟨k, le_rfl, ?_⟩) i
  · refine rTensor_preserves_injective_linearMap (M := M) (IsLocalRing.maximalIdeal R).subtype
      Subtype.val_injective ((TensorProduct.lid R M).injective ?_)
    simpa using h
  · have := hAlocal k
    have := hρ k
    have : ((IsLocalRing.maximalIdeal R).comap (ρ.app k).hom).IsMaximal := by
      rw [IsLocalRing.maximalIdeal_comap]
      infer_instance
    let := Ideal.Quotient.field ((IsLocalRing.maximalIdeal R).comap (ρ.app k).hom)
    exact inferInstance

end Module.Flat
