/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineDescentSpan.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineDescentDatum
public import SchemeTheory.Descent.BigSiteColimits.AffineEssentialSurjectivity

/-!
# Cancelling a base change against a self-product of rings

A descent datum built from the sections of a presheaf of modules over a covering object needs two
comparisons: an additive identification `B ⊗[A] N ≃+ Nv` of a base change of the sections over the
covering object with the sections over the double self-product, and a map
`B ⊗[A] (B ⊗[A] N) →+ N₃` into the sections over the triple self-product.  What quasi-coherence
supplies instead is a comparison in the *coefficient ring of the overlap*: the sections over the
double self-product are the base change of the sections over the covering object along the ring
map of one projection.  Passing from one to the other is a cancellation
`D ⊗[C] N ≃ B ⊗[A] N` for a ring `D` which is a tensor product `B ⊗[A] C`, read through a ring
isomorphism exhibiting that tensor product.

This cancellation is in Mathlib as `Algebra.IsPushout.cancelBaseChange`, but in a form which does
not apply here.  That statement takes the two ring maps `C → D` and `B → D` from the two `Algebra`
instances it quantifies over, and for a *self*-product — the case `C = B`, which is the one the
double overlap of a single covering morphism presents — those two instances are the same instance,
so the hypothesis `Algebra.IsPushout A B B D` cannot name the two inclusions of `B` into `B ⊗[A] B`
separately and the conclusion is not the cancellation wanted.  The statements below therefore take
one of the two maps as an explicit `RingHom` argument and the identification of `D` with the
tensor product as an explicit `RingEquiv`, which keeps the diagonal case admissible; this is the
same reason a triple base change has to take its three algebra structures as arguments.

Nothing is assumed flat, and no finiteness or affineness enters: the content is that a tensor
product over `A` of a free rank-one situation cancels, and the proof is an explicit pair of
additive maps checked on pure tensors.  The maps are built with `TensorProduct.liftAddHom`, so no
module structure over `A` on the target is needed to construct them; the `A`-linearity of the
resulting equivalence is proved afterwards, and is what makes the comparison one degree up
available, since tensoring the first comparison with `B` needs it to be linear.

## Main results

* `Module.Descent.exists_cancelBaseChange`: **a base change along `A → B` of a module over `C` is
  the base change along `C → D` of that module**, when `D` is `B ⊗[A] C` and the module over `C`
  base-changes to the given module over `D`.  The equivalence carries `b ⊗ₜ n` to `v₁ b • ρ n`,
  where `v₁ : B →+* D` is the explicit map corresponding to `b ↦ b ⊗ₜ 1`.
* `Module.Descent.exists_cancelBaseChange_pi`: **the same cancellation for a finite family**, where
  the base change is along the product of the coefficient rings of the members and the target is
  the double product of the sections over the overlaps.  This is the instantiation a covering
  family needs, the product being the ring over which faithful flatness is available.

The last two results are the step after the descent datum rather than before it.  A span condition
obtained from `Module.Descent.span_range_eq_top_of_comparison` for a covering family is a span over
the product `∀ i, B i`, inside the product `∀ i, N(Y i)` of the modules of sections; what
`AlgebraicGeometry.FibredSite.isGeneratedByUnit_over_of_sectionSpan_eq_top` asks for is a span over
the sections of the structure sheaf at a single member.  Those two steps are independent of
everything above and of each other.

## Implementation notes

The hypotheses on the ring isomorphism are its values on the two pure tensors `b ⊗ₜ 1` and
`1 ⊗ₜ c` rather than a statement about the induced algebra structures, since a consumer holding
`AlgebraicGeometry.FibredSite.algEquivTensorGammaOfIsPullback` holds exactly those values, by
`AlgebraicGeometry.FibredSite.algEquivTensorGammaOfIsPullback_tmul`.  Only the second one is
stated through `algebraMap`, because that is the map along which the base change of the module is
taken, and a base change has to be taken along an `Algebra` instance.

The comparison one degree up is a composite of the first comparison tensored with `B` and a second
cancellation, so its injectivity is that of a composite of two injective maps rather than a
separate argument.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 0238](https://stacks.math.columbia.edu/tag/0238)
-/

@[expose] public section

open CategoryTheory Opposite TensorProduct

namespace Module.Descent

/-- **Cancelling a base change against a self-product of rings.**  Let `A` be a base ring, `B` and
`C` two `A`-algebras, and `D` a `C`-algebra identified with `B ⊗[A] C` by a ring isomorphism `ψ`
carrying `b ⊗ₜ 1` to a given ring map `v₁ b` and `1 ⊗ₜ c` to the structural map of `D` over `C`.
Let `N` be a `C`-module and `Nv` a `D`-module which is the base change of `N` along `C → D`, the
comparison being `ρ`.  Then `Nv` is also, additively and `A`-linearly, the base change of `N`
along `A → B`, by an equivalence carrying `b ⊗ₜ n` to `v₁ b • ρ n`.

The two maps `B → D` and `C → D` are not interchangeable here even when `B = C`, and the point of
taking `v₁` as an explicit argument rather than as `algebraMap B D` is exactly that case: a double
self-product of a covering morphism has `B = C`, its two projections induce the two inclusions of
`B` into `B ⊗[A] B`, and an instance-valued statement such as `Algebra.IsPushout.cancelBaseChange`
collapses them. -/
theorem exists_cancelBaseChange
    (A B C D : Type*) [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra C D]
    {N : Type*} [AddCommGroup N] [Module A N] [Module C N] [IsScalarTower A C N]
    {Nv : Type*} [AddCommGroup Nv] [Module A Nv] [Module C Nv] [Module D Nv]
    [IsScalarTower A C Nv] [IsScalarTower C D Nv]
    (v₁ : B →+* D) (ψ : B ⊗[A] C ≃+* D)
    (hv₁ : ∀ b : B, ψ (b ⊗ₜ[A] (1 : C)) = v₁ b)
    (hv₂ : ∀ c : C, ψ ((1 : B) ⊗ₜ[A] c) = algebraMap C D c)
    (ρ : N →ₗ[C] Nv) (hρ : Function.Bijective (ρ.liftBaseChange D)) :
    ∃ e : B ⊗[A] N ≃ₗ[A] Nv, ∀ (b : B) (n : N), e (b ⊗ₜ[A] n) = v₁ b • ρ n := by
  have hbase : ∀ a : A, v₁ (algebraMap A B a) = algebraMap C D (algebraMap A C a) := by
    intro a
    rw [← hv₁, ← hv₂, Algebra.algebraMap_eq_smul_one (R := A) (A := B) a,
      Algebra.algebraMap_eq_smul_one (R := A) (A := C) a, TensorProduct.smul_tmul]
  let g : B ⊗[A] C →+ N →+ B ⊗[A] N :=
    TensorProduct.liftAddHom
      { toFun := fun b =>
          { toFun := fun c =>
              { toFun := fun n => b ⊗ₜ[A] (c • n)
                map_zero' := by simp
                map_add' := fun n n' => by rw [smul_add, TensorProduct.tmul_add] }
            map_zero' := by ext n; simp
            map_add' := fun c c' => by ext n; simp [add_smul, TensorProduct.tmul_add] }
        map_zero' := by ext c n; simp
        map_add' := fun b b' => by ext c n; simp [TensorProduct.add_tmul] }
      fun a b c => by
        ext n
        change (a • b) ⊗ₜ[A] (c • n) = b ⊗ₜ[A] ((a • c) • n)
        rw [TensorProduct.smul_tmul, smul_assoc]
  have hg : ∀ (b : B) (c : C) (n : N), g (b ⊗ₜ[A] c) n = b ⊗ₜ[A] (c • n) := fun _ _ _ => rfl
  let α : B ⊗[A] N →+ D ⊗[C] N :=
    TensorProduct.liftAddHom
      { toFun := fun b =>
          { toFun := fun n => (v₁ b) ⊗ₜ[C] n
            map_zero' := by simp
            map_add' := fun n n' => TensorProduct.tmul_add _ _ _ }
        map_zero' := by ext n; simp
        map_add' := fun b b' => by ext n; simp [TensorProduct.add_tmul] }
      fun a b n => by
        change v₁ (a • b) ⊗ₜ[C] n = v₁ b ⊗ₜ[C] (a • n)
        rw [← IsScalarTower.algebraMap_smul C a n, ← TensorProduct.smul_tmul,
          Algebra.smul_def a b, map_mul, hbase, Algebra.smul_def (algebraMap A C a) (v₁ b)]
  have hα : ∀ (b : B) (n : N), α (b ⊗ₜ[A] n) = v₁ b ⊗ₜ[C] n := fun _ _ => rfl
  have hψ₁ : ∀ b : B, ψ.symm (v₁ b) = b ⊗ₜ[A] (1 : C) := fun b => ψ.symm_apply_eq.2 (hv₁ b).symm
  have hψ₂ : ∀ c : C, ψ.symm (algebraMap C D c) = (1 : B) ⊗ₜ[A] c :=
    fun c => ψ.symm_apply_eq.2 (hv₂ c).symm
  have hgmul : ∀ (c : C) (y : B ⊗[A] C) (n : N),
      g (((1 : B) ⊗ₜ[A] c) * y) n = g y (c • n) := by
    intro c y n
    induction y with
    | tmul b c' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hg, hg, smul_smul, mul_comm c c']
    | add y y' hy hy' => simp [mul_add, hy, hy']
  let β : D ⊗[C] N →+ B ⊗[A] N :=
    TensorProduct.liftAddHom (g.comp (ψ.symm.toAddEquiv : D ≃+ B ⊗[A] C).toAddMonoidHom)
      fun c d n => by
        change g (ψ.symm (c • d)) n = g (ψ.symm d) (c • n)
        rw [Algebra.smul_def, map_mul, hψ₂, hgmul]
  have hβ : ∀ (d : D) (n : N), β (d ⊗ₜ[C] n) = g (ψ.symm d) n := fun _ _ => rfl
  have hαg : ∀ (y : B ⊗[A] C) (n : N), α (g y n) = ψ y ⊗ₜ[C] n := by
    intro y n
    induction y with
    | tmul b c =>
      rw [hg, hα, ← TensorProduct.smul_tmul, Algebra.smul_def, ← hv₂, ← hv₁, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    | add y y' hy hy' => simp [hy, hy', TensorProduct.add_tmul]
  have hleft : ∀ x : B ⊗[A] N, β (α x) = x := by
    intro x
    induction x with
    | tmul b n => rw [hα, hβ, hψ₁, hg, one_smul]
    | add x x' hx hx' => simp [hx, hx']
  have hright : ∀ z : D ⊗[C] N, α (β z) = z := by
    intro z
    induction z with
    | tmul d n => rw [hβ, hαg, ψ.apply_symm_apply]
    | add z z' hz hz' => simp [hz, hz']
  have hαbij : Function.Bijective α :=
    Function.bijective_iff_has_inverse.2 ⟨β, hleft, hright⟩
  let e₀ : B ⊗[A] N ≃+ Nv :=
    (AddEquiv.ofBijective α hαbij).trans
      (AddEquiv.ofBijective (ρ.liftBaseChange D).toAddMonoidHom hρ)
  have he₀ : ∀ (b : B) (n : N), e₀ (b ⊗ₜ[A] n) = v₁ b • ρ n := fun b n => by
    change (ρ.liftBaseChange D) (α (b ⊗ₜ[A] n)) = v₁ b • ρ n
    rw [hα]
    rfl
  refine ⟨AddEquiv.toLinearEquiv e₀ ?_, he₀⟩
  intro a x
  induction x with
  | tmul b n =>
    rw [TensorProduct.smul_tmul', he₀, he₀, Algebra.smul_def a b, map_mul, hbase,
      ← IsScalarTower.algebraMap_smul C a (v₁ b • ρ n),
      ← IsScalarTower.algebraMap_smul D (algebraMap A C a) (v₁ b • ρ n), smul_smul]
  | add x x' hx hx' => simp [hx, hx']

/-- **The cancellation for a finite family.**  A covering family `{Y i ⟶ T}` presents the sections
over its overlaps as base changes member by member, and the descent datum it carries lives over the
product `∀ i, B i` of the coefficient rings.  This statement assembles the member-wise
cancellations into one: if for each pair `(i, k)` the ring `D i k` is `B i ⊗[A] C k` and the
`D i k`-module `Mv i k` is the base change of the `C k`-module `M k`, then the base change along
`A → ∀ i, B i` of the product `∀ k, M k` is the double product `∀ i k, Mv i k`, by an equivalence
carrying `s ⊗ₜ u` at the slot `(i, k)` to `v i k (s i) • ρ i k (u k)`.

Both index types are finite because the identification is the one of
`TensorProduct.piRight`: a tensor product commutes with a product of modules only over a finite
index.  Only one family of `Algebra` instances is assumed, `Algebra (C k) (D i k)`; the other
inclusion of a coefficient ring into the ring of an overlap is the explicit `v i k`, which is what
makes the diagonal `i = k` of a self-product admissible.

The equivalence is `A`-linear and not merely additive so that it can be tensored with
`∀ i, B i` again, which is how the comparison one degree up is obtained from it — the step
`Module.Descent.exists_cancelBaseChange_pair` performs in the one-member case. -/
theorem exists_cancelBaseChange_pi
    (A : Type*) [CommRing A] {ι κ : Type*} [Finite ι] [Finite κ]
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (C : κ → Type*) [∀ k, CommRing (C k)] [∀ k, Algebra A (C k)]
    (D : ι → κ → Type*) [∀ i k, CommRing (D i k)] [∀ i k, Algebra (C k) (D i k)]
    {M : κ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module A (M k)] [∀ k, Module (C k) (M k)]
    [∀ k, IsScalarTower A (C k) (M k)]
    {Mv : ι → κ → Type*} [∀ i k, AddCommGroup (Mv i k)] [∀ i k, Module A (Mv i k)]
    [∀ i k, Module (C k) (Mv i k)] [∀ i k, Module (D i k) (Mv i k)]
    [∀ i k, IsScalarTower A (C k) (Mv i k)] [∀ i k, IsScalarTower (C k) (D i k) (Mv i k)]
    (v : ∀ i k, B i →+* D i k) (ψ : ∀ i k, B i ⊗[A] C k ≃+* D i k)
    (hv : ∀ (i : ι) (k : κ) (b : B i), ψ i k (b ⊗ₜ[A] (1 : C k)) = v i k b)
    (hw : ∀ (i : ι) (k : κ) (c : C k), ψ i k ((1 : B i) ⊗ₜ[A] c) = algebraMap (C k) (D i k) c)
    (ρ : ∀ i k, M k →ₗ[C k] Mv i k)
    (hρ : ∀ i k, Function.Bijective ((ρ i k).liftBaseChange (D i k))) :
    ∃ e : (∀ i, B i) ⊗[A] (∀ k, M k) ≃ₗ[A] (∀ i k, Mv i k),
      ∀ (s : ∀ i, B i) (u : ∀ k, M k) (i : ι) (k : κ),
        e (s ⊗ₜ[A] u) i k = v i k (s i) • ρ i k (u k) := by
  classical
  have _ := Fintype.ofFinite ι
  have _ := Fintype.ofFinite κ
  have key : ∀ (i : ι) (k : κ), ∃ f : B i ⊗[A] M k ≃ₗ[A] Mv i k,
      ∀ (b : B i) (m : M k), f (b ⊗ₜ[A] m) = v i k b • ρ i k m := fun i k =>
    exists_cancelBaseChange A (B i) (C k) (D i k) (v i k) (ψ i k) (hv i k) (hw i k)
      (ρ i k) (hρ i k)
  choose F hF using key
  let split : (∀ i, B i) ⊗[A] (∀ k, M k) ≃ₗ[A] ∀ i k, B i ⊗[A] M k :=
    ((TensorProduct.comm A (∀ i, B i) (∀ k, M k)).trans
      ((TensorProduct.piRight A A (∀ k, M k) B).trans
        (LinearEquiv.piCongrRight fun i =>
          TensorProduct.comm A (∀ k, M k) (B i)))).trans
      (LinearEquiv.piCongrRight fun i => TensorProduct.piRight A A (B i) M)
  have hsplit : ∀ (s : ∀ i, B i) (u : ∀ k, M k) (i : ι) (k : κ),
      split (s ⊗ₜ[A] u) i k = s i ⊗ₜ[A] u k := fun _ _ _ _ => rfl
  refine ⟨split.trans
    (LinearEquiv.piCongrRight fun i => LinearEquiv.piCongrRight fun k => F i k),
    fun s u i k => ?_⟩
  change F i k (split (s ⊗ₜ[A] u) i k) = v i k (s i) • ρ i k (u k)
  rw [hsplit, hF]

end Module.Descent

end
