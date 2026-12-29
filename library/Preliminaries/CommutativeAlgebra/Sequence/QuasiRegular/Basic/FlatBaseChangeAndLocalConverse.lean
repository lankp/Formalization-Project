/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Sequence/QuasiRegular/Basic/FlatBaseChangeAndLocalConverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Tactic.ENatToNat
import Std.Tactic.BVDecide.Normalize.Prop
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Defs.Defs
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.QuotientByPrefix

/-!
# Quasi-regular sequences: flat base change and regularity

## Main results

* `RingTheory.Sequence.IsQuasiRegular.of_flat_of_isBaseChange`: quasi-regularity is preserved by
  flat base change.
* `RingTheory.Sequence.IsRegular.of_isQuasiRegular_of_mem_maximalIdeal`: a quasi-regular sequence in
  the maximal ideal, on a nonzero finite module over a Noetherian local ring, is regular.

## References

* [Stacks Project, Tag 061S](https://stacks.math.columbia.edu/tag/061S)
* [Stacks Project, Tag 065L](https://stacks.math.columbia.edu/tag/065L)
-/

@[expose] public section

open scoped Finset

@[expose] public section

namespace DCAG.QuasiregularSequence.FlatBaseChange

open RingTheory.Sequence TensorProduct

section Reindex

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

end Reindex

/-! ### Generic base-change tools -/

section Tools

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {M N : Type*} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- `Submodule.baseChange`, in the spelling in which
`TensorProduct.AlgebraTensorModule.tensorQuotientEquiv` states its target. -/
theorem baseChange_eq_range_lTensor (P : Submodule R M) :
    P.baseChange S =
      LinearMap.range (AlgebraTensorModule.lTensor S S (P.subtype.restrictScalars R)) :=
  rfl

/-- **A submodule base-changes to the `S`-span of its image.** The identification
`hbc.equiv : S ⊗[R] M ≃ₗ[S] N` carries the base change `Submodule.baseChange S P` of a submodule
`P ⊆ M` onto the `S`-span of `bc '' P`. -/
theorem map_equiv_baseChange {bc : M →ₗ[R] N} (hbc : IsBaseChange S bc)
    (P : Submodule R M) :
    Submodule.map (hbc.equiv : S ⊗[R] M →ₗ[S] N) (P.baseChange S) =
      Submodule.span S (bc '' P) := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, ← Set.image_comp]
  refine congrArg _ (Set.image_congr' fun x => ?_)
  simp

/-- **A submodule of `M` base-changes to the `S`-span of its image in `N`.** If `bc : M →ₗ[R] N`
exhibits `N` as the base change of `M` along a flat ring map `R → S` and `P ⊆ M` is a submodule,
then the restriction of `bc` exhibits the `S`-span `P'` of `bc '' P` as the base change of `P`.
This is exactness of `0 → P → M`; flatness of `S` is what preserves it. -/
private theorem isBaseChange_of_submodule [Module.Flat R S] {bc : M →ₗ[R] N}
    (hbc : IsBaseChange S bc) (P : Submodule R M) (P' : Submodule S N)
    (hP' : P' = Submodule.span S (bc '' P)) (g : P →ₗ[R] P')
    (hg : ∀ x : P, ((g x : N)) = bc (x : M)) : IsBaseChange S g := by
  refine
    IsBaseChange.of_equiv
      ((Submodule.toBaseChange.toLinearEquiv S P).trans
        ((Submodule.equivMapOfInjective _ hbc.equiv.injective _).trans
          (LinearEquiv.ofEq _ _ ((map_equiv_baseChange hbc P).trans hP'.symm))))
      fun x => ?_
  exact Subtype.ext (by simpa using (hg x).symm)

/-- **A quotient base-changes to the quotient by the `S`-span of the image.** If `bc : M →ₗ[R] N`
exhibits `N` as the base change of `M` along `R → S` and `Q ⊆ M` is a submodule, then the induced
map exhibits `N/Q'` as the base change of `M/Q`, where `Q'` is the `S`-span of `bc '' Q`. This is
right exactness of the tensor product; no flatness is needed. -/
@[ega "0 15.1.17" "more general",
  ega "0 7.3.1" "more general",
  ega "0 7.7.2" "special case",
  ega "III 2.1.11" "special case"]
theorem isBaseChange_of_quotient {bc : M →ₗ[R] N} (hbc : IsBaseChange S bc)
    (Q : Submodule R M) (Q' : Submodule S N) (hQ' : Q' = Submodule.span S (bc '' Q))
    (g : (M ⧸ Q) →ₗ[R] (N ⧸ Q'))
    (hg : ∀ x : M, g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (bc x)) :
    IsBaseChange S g := by
  refine
    IsBaseChange.of_equiv
      ((AlgebraTensorModule.tensorQuotientEquiv S R S Q).trans
        (Submodule.Quotient.equiv _ Q' hbc.equiv
          (by
            rw [← baseChange_eq_range_lTensor];
            exact (map_equiv_baseChange hbc Q).trans hQ'.symm)))
      fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | H m =>
    rw [LinearEquiv.trans_apply, AlgebraTensorModule.tensorQuotientEquiv_apply_tmul, hg]
    change Submodule.Quotient.mk ((hbc.equiv : S ⊗[R] M →ₗ[S] N) (1 ⊗ₜ[R] m)) = _
    simp

/-- **Injectivity descends through a base-changed square.** If the two vertical maps of a commuting
square are base changes along a flat ring map `R → S` and the top map is injective, so is the
bottom map: the bottom map is the top map tensored with `S`. -/
private theorem injective_of_isBaseChange_square [Module.Flat R S] {A A' B B' : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A'] [Module S A']
    [IsScalarTower R S A'] [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
    [Module S B'] [IsScalarTower R S B'] {sm : A →ₗ[R] A'} (hsm : IsBaseChange S sm)
    {tm : B →ₗ[R] B'} (htm : IsBaseChange S tm) {φ : A →ₗ[R] B} (hφ : Function.Injective φ)
    (φ' : A' →ₗ[S] B') (hcomm : ∀ a, φ' (sm a) = tm (φ a)) : Function.Injective φ' := by
  have key :
    φ' ∘ₗ hsm.equiv.toLinearMap = htm.equiv.toLinearMap ∘ₗ AlgebraTensorModule.lTensor S S φ :=
    (TensorProduct.isBaseChange (R := R) (M := A) (S := S)).algHom_ext _ _ fun a => by simp [hcomm]
  refine
    Function.Injective.of_comp_right (f := φ') (g := (hsm.equiv : S ⊗[R] A → A')) ?_
      hsm.equiv.surjective
  rw [show φ' ∘ (hsm.equiv : S ⊗[R] A → A') = ⇑(φ' ∘ₗ hsm.equiv.toLinearMap) from rfl, key]
  exact htm.equiv.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap (M := S) φ hφ)

end Tools

/-! ### The monomial model of the source -/

section Monomials

variable {R : Type*} [CommRing R]

end Monomials

/-! ### The `J`-adic filtration -/

section Filtration

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {c : ℕ} (f : Fin c → R)

/-- **`J` annihilates `JⁿM/J^{n+1}M`, and `J^{n+1}M = J · JⁿM`.** The submodule `J^{n+1}M` of
`JⁿM` is `J • ⊤`, which is what lets the quotient base-change lemma apply to the graded pieces. -/
private theorem Tsub_eq_smul_top (n : ℕ) :
    Tsub M f n = Jid f • (⊤ : Submodule R (JpowM M f n)) := by
  have hmul : Jid f • (JpowM M f n) = JpowM M f (n + 1) := by
    simp only [JpowM]
    rw [pow_succ', ← Ideal.smul_eq_mul, Submodule.smul_assoc]
  refine Submodule.map_injective_of_injective (JpowM M f n).injective_subtype ?_
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype, hmul, Tsub,
    Submodule.map_comap_eq_self]
  simpa only [Submodule.range_subtype, JpowM] using
    Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n) (I := Jid f))

end Filtration

/-! ### Comparison of the canonical maps along a base change -/

section Comparison

variable {R : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] {M N : Type*}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
  {c : ℕ} (f : Fin c → R) (bc : M →ₗ[R] N)

/-- **`JⁿM` base-changes to `(J')ⁿN`.** Both sides are spanned by the elements `f^e y` with
`|e| = n`, over `R` and `S` respectively, and `N` is spanned over `S` by the image of `M`. -/
private theorem span_image_JpowM (hbc : IsBaseChange S bc) (n : ℕ) :
    Submodule.span S (bc '' (JpowM M f n)) = JpowM N (fun i => algebraMap R S (f i)) n := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro y ⟨x, hx, rfl⟩
    exact map_mem_JpowM S f bc n x hx
  · rw [JpowM_eq_span, Submodule.span_le]
    rintro y ⟨e, y', he, rfl⟩
    subst he
    have hy' : y' ∈ Submodule.span S (Set.range bc) := by
      rw [IsBaseChange.span_range_eq_top hbc]; trivial
    induction hy' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨m, rfl⟩ := hz
      exact Submodule.subset_span ⟨fpow f e • m, fpow_smul_mem f e m, map_fpow_smul S f bc e m⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [smul_add]; exact Submodule.add_mem _ ha hb
    | smul s a _ ha =>
      rw [smul_comm]; exact Submodule.smul_mem _ _ ha

/-- The `n = 1` case of `DCAG.QuasiregularSequence.FlatBaseChange.span_image_JpowM`, in the shape
in which `M/JM` occurs. -/
private theorem Jid_smul_top_eq_span (hbc : IsBaseChange S bc) :
    Jid (fun i => algebraMap R S (f i)) • (⊤ : Submodule S N) =
      Submodule.span S (bc '' (↑(Jid f • (⊤ : Submodule R M)) : Set M)) := by
  rw [← JpowM_one (M := N) fun i => algebraMap R S (f i), ← JpowM_one f]
  exact (span_image_JpowM S f bc hbc 1).symm

private theorem isBaseChange_barMap (hbc : IsBaseChange S bc) : IsBaseChange S (barMap S f bc) :=
  isBaseChange_of_quotient hbc _ _ (Jid_smul_top_eq_span S f bc hbc) (barMap S f bc) (fun _ => rfl)

private theorem isBaseChange_srcMap (hbc : IsBaseChange S bc) :
    IsBaseChange S (srcMap S f bc) := by
  refine
    (IsBaseChange.iff_of_equiv_comm ((srcFinsuppEquiv M f).restrictScalars R).symm
          ((srcFinsuppEquiv N (fun i => algebraMap R S (f i))).restrictScalars S).symm ?_).1
      (IsBaseChange.finsuppPow _ (isBaseChange_barMap S f bc hbc))
  refine LinearMap.ext fun y => ?_
  simp only [srcMap, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.restrictScalars_symm_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.apply_symm_apply]

private theorem isBaseChange_JpowMRestrict [Module.Flat R S] (hbc : IsBaseChange S bc) (n : ℕ) :
    IsBaseChange S (JpowMRestrict S f bc n) :=
  isBaseChange_of_submodule hbc _ _ (span_image_JpowM S f bc hbc n).symm (JpowMRestrict S f bc n)
    (fun _ => rfl)

private theorem isBaseChange_tgtMapComp [Module.Flat R S] (hbc : IsBaseChange S bc) (n : ℕ) :
    IsBaseChange S (tgtMapComp S f bc n) := by
  refine
    isBaseChange_of_quotient (isBaseChange_JpowMRestrict S f bc hbc n) (Tsub M f n)
      (Tsub N (fun i => algebraMap R S (f i)) n) ?_ (tgtMapComp S f bc n) (fun _ => rfl)
  simp only [Tsub_eq_smul_top]
  exact Jid_smul_top_eq_span S f (JpowMRestrict S f bc n) (isBaseChange_JpowMRestrict S f bc hbc n)

private theorem isBaseChange_tgtMap [Module.Flat R S] (hbc : IsBaseChange S bc) :
    IsBaseChange S (tgtMap S f bc) :=
  IsBaseChange.directSum fun n => isBaseChange_tgtMapComp S f bc hbc n

/-- **Quasi-regularity passes to a flat base change.** If the canonical map of `f` on `M` is
bijective then so is the canonical map of the image sequence on the base change `N`. -/
private theorem bijective_of_isBaseChange [Module.Flat R S] (hbc : IsBaseChange S bc)
    (h : Function.Bijective (quasiRegularCanonicalMap (M := M) f)) :
    Function.Bijective (quasiRegularCanonicalMap (M := N) (fun i => algebraMap R S (f i))) :=
  ⟨injective_of_isBaseChange_square (isBaseChange_srcMap S f bc hbc)
      (isBaseChange_tgtMap S f bc hbc) (φ :=
      (quasiRegularCanonicalMap (M := M) f).restrictScalars R) h.1
      ((quasiRegularCanonicalMap (M := N) (fun i => algebraMap R S (f i))).restrictScalars S)
      (quasiRegularCanonicalMap_srcMap S f bc),
    quasiRegularCanonicalMap_surjective _⟩

end Comparison

/-- **Stacks 065L.** Let `R → S` be a flat ring map, `M` an `R`-module and `rs = f_1, …, f_r` an
`M`-quasi-regular sequence in `R`. Then the images of `f_1, …, f_r` in `S` form a
`M ⊗_R S`-quasi-regular sequence, where the base change is taken abstractly: `N` is any
`S`-module receiving an `R`-linear `f : M →ₗ[R] N` that exhibits it as the base change of `M`. -/
@[stacks 065L]
public theorem _root_.RingTheory.Sequence.IsQuasiRegular.of_flat_of_isBaseChange {R S M N : Type*}
    [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] [Module.Flat R S] {f : M →ₗ[R] N} (hf : IsBaseChange S f) {rs : List R}
    (reg : IsQuasiRegular M rs) : IsQuasiRegular N (rs.map (algebraMap R S)) :=
  (isQuasiRegular_map_iff rs S N).2
    (bijective_of_isBaseChange S (fun i : Fin rs.length => rs[i]) f hf reg)

end DCAG.QuasiregularSequence.FlatBaseChange

end

@[expose] public section

namespace RingTheory.Sequence

end RingTheory.Sequence

end

@[expose] public section

namespace DCAG.QuasiregularSequence.LocalRegularity

open RingTheory.Sequence

section Bridge

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {c : ℕ}

end Bridge

section Order

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {c : ℕ}

/-- `J^0M = M`. -/
private theorem JpowM_zero (f : Fin c → R) : JpowM M f 0 = ⊤ := by simp [JpowM]

/-- **Monomial expansion of an element of `J^nM`.** Every `x ∈ J^nM` is a finite sum
`∑_t f^{d t} · m_t` of monomial multiples with all `|d t| = n`. -/
private theorem exists_sum_fpow_smul_eq_of_mem_JpowM {f : Fin c → R} {n : ℕ} {x : M}
    (hx : x ∈ JpowM M f n) :
    ∃ (k : ℕ) (d : Fin k → (Fin c →₀ ℕ)) (m : Fin k → M),
      (∀ t, qrMdeg (d t) = n) ∧ x = ∑ t, fpow f (d t) • m t := by
  classical
  rw [JpowM_eq_span] at hx
  obtain ⟨k, a, g, hgsum⟩ := Submodule.mem_span_set'.mp hx
  choose d mm hd hgd using fun t : Fin k => (g t).2
  refine ⟨k, d, fun t => a t • mm t, hd, ?_⟩
  rw [← hgsum]
  exact Finset.sum_congr rfl fun t _ => by rw [hgd t, smul_comm]

/-- **The converse of the degreewise relation condition, which needs no quasi-regularity.**
A degree-`n` monomial expansion all of whose fibre sums lie in `JM` lies in `J^{n+1}M`: group the
expansion by the fibres of `d` and cancel `J^n · J = J^{n+1}`. -/
private theorem sum_fpow_smul_mem_JpowM_succ {f : Fin c → R} {ι : Type*} (S : Finset ι)
    (d : ι → (Fin c →₀ ℕ)) (m : ι → M) (n : ℕ) (hdeg : ∀ t ∈ S, qrMdeg (d t) = n)
    (hfib : ∀ e, (∑ t ∈ S with d t = e, m t) ∈ Jid f • (⊤ : Submodule R M)) :
    (∑ t ∈ S, fpow f (d t) • m t) ∈ JpowM M f (n + 1) := by
  classical
  have heq : (Jid f ^ n) • (Jid f • (⊤ : Submodule R M)) = JpowM M f (n + 1) := by
    rw [JpowM, ← Submodule.smul_assoc, Ideal.smul_eq_mul, pow_succ]
  rw [←
    Finset.sum_fiberwise_of_maps_to (fun t ht => Finset.mem_image_of_mem d ht)
      (fun t => fpow f (d t) • m t),
    ← heq]
  refine Submodule.sum_mem _ fun e he => ?_
  obtain ⟨t₀, ht₀S, ht₀⟩ := Finset.mem_image.mp he
  have hqe : qrMdeg e = n := by
    rw [← ht₀]; exact hdeg t₀ ht₀S
  have hinner :
    (∑ t ∈ S with d t = e, fpow f (d t) • m t) = fpow f e • ∑ t ∈ S with d t = e, m t := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  rw [hinner]
  exact Submodule.smul_mem_smul (hqe ▸ fpow_mem f e) (hfib e)

/-- **Multiplication by a member of a quasi-regular sequence does not raise the `J`-adic order.**
If the canonical map of tag 061N is injective — that is, if `f_0, …, f_{c-1}` is `M`-quasi-regular
— then `f_jx ∈ J^{n+2}M` and `x ∈ J^nM` together force `x ∈ J^{n+1}M`.

This is the analytic heart of Lemma 061S. Expand `x = ∑_t f^{d t} · m_t` in degree `n`; then
`f_jx = ∑_t f^{d t + δ_j} · m_t` is an expansion in degree `n + 1` lying in `J^{n+2}M`, so the
degreewise relation condition puts each fibre sum of the `m_t` into `JM` — the fibres of
`t ↦ d t + δ_j` being those of `t ↦ d t`, translation by `δ_j` being injective — and that is
exactly what puts `x` into `J^{n+1}M`. -/
private theorem mem_JpowM_succ_of_smul_mem {f : Fin c → R}
    (hinj : Function.Injective (quasiRegularCanonicalMap (M := M) f)) (j : Fin c) {n : ℕ} {x : M}
    (hx : x ∈ JpowM M f n) (hfx : f j • x ∈ JpowM M f (n + 2)) : x ∈ JpowM M f (n + 1) := by
  classical
  obtain ⟨k, d, m, hd, hxsum⟩ := exists_sum_fpow_smul_eq_of_mem_JpowM hx
  set d' : Fin k → (Fin c →₀ ℕ) := fun t => d t + Finsupp.single j 1 with hd'
  have hshift : (∑ t, fpow f (d' t) • m t) = f j • x := by
    rw [hxsum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [hd', fpow_add_single, mul_smul]
  have hrel : (∑ t, fpow f (d' t) • m t) ∈ JpowM M f (n + 1 + 1) := by
    rw [hshift]; exact hfx
  rw [hxsum]
  refine sum_fpow_smul_mem_JpowM_succ _ d m n (fun t _ => hd t) fun e => ?_
  have h :=
    sum_filter_mem_of_injective hinj (n + 1) Finset.univ d' m
      (fun t _ => by rw [hd', qrMdeg_addSingle, hd t]) hrel (e + Finsupp.single j 1)
  have hfilt :
    (Finset.univ.filter fun t => d' t = e + Finsupp.single j 1) =
      Finset.univ.filter fun t => d t = e :=
    Finset.filter_congr fun t _ => by simp [hd']
  rwa [hfilt] at h

/-- If the `J`-adic filtration of `M` is separated, every nonzero `x ∈ M` has a well-defined
order: an `r` with `x ∈ J^rM` and `x ∉ J^{r+1}M`. -/
private theorem exists_mem_notMem_of_iInf_eq_bot {f : Fin c → R}
    (hbot : (⨅ n : ℕ, JpowM M f n) = ⊥) {x : M} (hx : x ≠ 0) :
    ∃ r : ℕ, x ∈ JpowM M f r ∧ x ∉ JpowM M f (r + 1) := by
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  have hmem : ∀ n : ℕ, x ∈ JpowM M f n := by
    intro n
    induction n with
    | zero =>
      rw [JpowM_zero]; exact Submodule.mem_top
    | succ n ih => exact hall n ih
  exact hx (by simpa [hbot] using Submodule.mem_iInf (fun n => JpowM M f n) |>.mpr hmem)

/-- **A member of a quasi-regular sequence with separated filtration is a nonzerodivisor.**
A nonzero `x` killed by `f_j` has an order `r`, and `f_jx = 0 ∈ J^{r+2}M` puts `x` back into
`J^{r+1}M` by `mem_JpowM_succ_of_smul_mem`, contradicting the choice of `r`. -/
private theorem isSMulRegular_of_injective_of_iInf_eq_bot {f : Fin c → R}
    (hinj : Function.Injective (quasiRegularCanonicalMap (M := M) f))
    (hbot : (⨅ n : ℕ, JpowM M f n) = ⊥) (j : Fin c) : IsSMulRegular M (f j) :=
  isSMulRegular_iff_right_eq_zero_of_smul.mpr fun x hfx => by
    by_contra hx
    obtain ⟨r, hr, hr'⟩ := exists_mem_notMem_of_iInf_eq_bot hbot hx
    exact
      hr'
        (mem_JpowM_succ_of_smul_mem hinj j hr
          (by
            rw [hfx]; exact Submodule.zero_mem _))

end Order

section Main

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A sequence of nonunits of a local ring generates a proper ideal. -/
private theorem Jid_ne_top [IsLocalRing R] {c : ℕ} {f : Fin c → R}
    (hf : ∀ j, f j ∈ IsLocalRing.maximalIdeal R) : Jid f ≠ ⊤ := fun htop =>
  (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (top_le_iff.mp (htop.ge.trans (Ideal.span_le.mpr (Set.range_subset_iff.mpr hf))))

/-- **A member of a quasi-regular sequence of nonunits of a local Noetherian ring is a
nonzerodivisor.** Over a local Noetherian ring `S` and for a finite `S`-module `N`, Krull's
intersection theorem separates the `J`-adic filtration of `N` as soon as `J ≠ S`, so
`isSMulRegular_of_injective_of_iInf_eq_bot` applies. -/
@[ega "0 15.1.2" "converse"]
private theorem isSMulRegular_of_isQuasiRegular_of_ne_top {S : Type*} [CommRing S] [IsLocalRing S]
    [IsNoetherianRing S] {N : Type*} [AddCommGroup N] [Module S N] [Module.Finite S N] {c : ℕ}
    (f : Fin c → S) (hinj : Function.Injective (quasiRegularCanonicalMap (M := N) f))
    (hne : Jid f ≠ ⊤) (j : Fin c) : IsSMulRegular N (f j) :=
  isSMulRegular_of_injective_of_iInf_eq_bot hinj
    (Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (Jid f) hne) j

/-- **The inductive step of Lemma 061S.** Let `(R, 𝔪)` be a local Noetherian ring, `M` a finite
`R`-module, `K ⊆ 𝔪` an ideal and `l` a list of elements of `𝔪` whose image in `R/K` is an
`M/KM`-quasi-regular sequence. Then every member of `l` is a nonzerodivisor on `M/KM`.

The point is that `R/K` is again local Noetherian and `M/KM` is again finite over it, so the
previous lemma applies to the image of the sequence, which consists of nonunits because
`K ⊆ 𝔪` makes `R → R/K` a local homomorphism. -/
private theorem isSMulRegular_quotient_of_isQuasiRegular [IsLocalRing R] [IsNoetherianRing R]
    [Module.Finite R M] (K : Ideal R) (hK : K ≤ IsLocalRing.maximalIdeal R) {l : List R}
    (hl : ∀ r ∈ l, r ∈ IsLocalRing.maximalIdeal R)
    (reg : IsQuasiRegular (M ⧸ (K • ⊤ : Submodule R M)) (l.map (Ideal.Quotient.mk K))) (i : ℕ)
    (hi : i < l.length) : IsSMulRegular (M ⧸ (K • ⊤ : Submodule R M)) l[i] := by
  have hKne : K ≠ ⊤ := fun h =>
    (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h.ge.trans hK))
  have : Nontrivial (R ⧸ K) := Submodule.Quotient.nontrivial_iff.mpr hKne
  have : IsLocalRing (R ⧸ K) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk K) :=
    isLocalHom_of_le_jacobson_bot K
      (hK.trans (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge)
  have : Module.Finite (R ⧸ K) (M ⧸ (K • ⊤ : Submodule R M)) :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ K) _
  have hreg :=
    isSMulRegular_of_isQuasiRegular_of_ne_top
      (fun j : Fin (l.map (Ideal.Quotient.mk K)).length => (l.map (Ideal.Quotient.mk K))[(j : ℕ)])
      reg.injective
      (Jid_ne_top fun j => by
        rw [List.getElem_map]
        exact map_nonunit _ _ (hl _ (List.getElem_mem _)))
      ⟨i, by simpa using hi⟩
  rw [List.getElem_map] at hreg
  exact (isSMulRegular_algebraMap_iff (R ⧸ K)).mp hreg

end Main

/-- **Stacks 061S.** Let `(R, 𝔪)` be a local Noetherian ring and let `M` be a nonzero finite
`R`-module. An `M`-quasi-regular sequence `f_1, …, f_c` of elements of `𝔪` is an `M`-regular
sequence. -/
@[stacks 061S,
  ega "0 15.1.9" "converse, local",
  ega "0 15.1.11" "converse, local case",
  ega "0 15.2.2" "converse: q-reg ⇒ reg",
  ega "IV 16.9.11" "local Noetherian ring",
  ega "0 15.1.10" "sufficiency",
  ega "0 15.1.3" "partial",
  ega "IV 16.9.12" "parenthetical",
  ega "IV 19.5.1" "special case"]
public theorem _root_.RingTheory.Sequence.IsRegular.of_isQuasiRegular_of_mem_maximalIdeal
    {R M : Type*} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Nontrivial M]
    [Module.Finite R M] {rs : List R} (mem : ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R)
    (reg : IsQuasiRegular M rs) : IsRegular M rs := by
  rw [IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal mem,
    isWeaklyRegular_iff_Fin]
  intro i
  simpa using
    isSMulRegular_quotient_of_isQuasiRegular (Ideal.ofList (rs.take (i : ℕ)))
      (Ideal.span_le.mpr fun x hx => mem x (List.mem_of_mem_take hx))
      (fun r hr => mem r (List.mem_of_mem_drop hr)) (reg.quasiRegular_drop_mod_prev (i : ℕ)) 0
      (by simp [i.isLt])

end DCAG.QuasiregularSequence.LocalRegularity

end

@[expose] public section

namespace RingTheory.Sequence

end RingTheory.Sequence

end
