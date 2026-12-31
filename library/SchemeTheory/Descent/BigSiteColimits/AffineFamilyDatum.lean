/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineFamilyDatum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineDescentDatum
public import SchemeTheory.Descent.BigSiteColimits.AffineDescentSpan
public import SchemeTheory.Descent.BigSiteColimits.CechAmitsur
public import SchemeTheory.Descent.BigSiteColimits.FiniteDisjointSections

/-!
# The descent datum of sections over a covering family

Let `N` be a presheaf of modules and `{Y i ⟶ T}` a finite family with double and triple fibre
products `Pb i j` and `Pb₃ i j k`.

## Main results

* `Module.Descent.exists_cancelBaseChange_pi_pair`: the tensor products of `∏ i, B i` with
  `∏ i, M i`, once and twice, in terms of base changes for the pairs and triples.
* `PresheafOfModules.exists_family_datum_of_baseChange`: `∏ i, N(Y i)` carries a descent datum over
  `∏ i, B i`.
* `SheafOfModules.exists_restrictₛₗ_eq_of_pairwise_eq`: sections of a sheaf over the `Y i` that
  agree on the `Pb i j` come from a section over `T`.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 0238](https://stacks.math.columbia.edu/tag/0238)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory Opposite TensorProduct

universe y z v u

namespace Module.Descent

/-- Let `D i j = B i ⊗[A] B j` and `D₃ i j k = B i ⊗[A] D j k`, let `Mv i j` be the base change of
the `B j`-module `M j` along `B j → D i j`, and `Mv₃ i j k` that of `Mv j k` along
`D j k → D₃ i j k`. Then `(∏ i, B i) ⊗[A] ∏ i, M i` is the product of the `Mv i j`, and the tensor
product of it with `∏ i, B i` injects into the product of the `Mv₃ i j k`. -/
theorem exists_cancelBaseChange_pi_pair
    (A : Type*) [CommRing A] {ι : Type*} [Finite ι]
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)]
    (D : ι → ι → Type*) [∀ i j, CommRing (D i j)] [∀ i j, Algebra A (D i j)]
    [∀ i j, Algebra (B j) (D i j)]
    (D₃ : ι → ι → ι → Type*) [∀ i j k, CommRing (D₃ i j k)]
    [∀ i j k, Algebra (D j k) (D₃ i j k)]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)] [∀ i, Module (B i) (M i)]
    [∀ i, IsScalarTower A (B i) (M i)]
    {Mv : ι → ι → Type*} [∀ i j, AddCommGroup (Mv i j)] [∀ i j, Module A (Mv i j)]
    [∀ i j, Module (B j) (Mv i j)] [∀ i j, Module (D i j) (Mv i j)]
    [∀ i j, IsScalarTower A (B j) (Mv i j)] [∀ i j, IsScalarTower (B j) (D i j) (Mv i j)]
    [∀ i j, IsScalarTower A (D i j) (Mv i j)]
    {Mv₃ : ι → ι → ι → Type*} [∀ i j k, AddCommGroup (Mv₃ i j k)]
    [∀ i j k, Module A (Mv₃ i j k)] [∀ i j k, Module (D j k) (Mv₃ i j k)]
    [∀ i j k, Module (D₃ i j k) (Mv₃ i j k)]
    [∀ i j k, IsScalarTower A (D j k) (Mv₃ i j k)]
    [∀ i j k, IsScalarTower (D j k) (D₃ i j k) (Mv₃ i j k)]
    (v : ∀ i j, B i →+* D i j) (ψ : ∀ i j, B i ⊗[A] B j ≃+* D i j)
    (hv : ∀ (i j : ι) (b : B i), ψ i j (b ⊗ₜ[A] (1 : B j)) = v i j b)
    (hw : ∀ (i j : ι) (c : B j), ψ i j ((1 : B i) ⊗ₜ[A] c) = algebraMap (B j) (D i j) c)
    (u : ∀ i j k, B i →+* D₃ i j k) (ψ₃ : ∀ i j k, B i ⊗[A] D j k ≃+* D₃ i j k)
    (hu : ∀ (i j k : ι) (b : B i), ψ₃ i j k (b ⊗ₜ[A] (1 : D j k)) = u i j k b)
    (hw₃ : ∀ (i j k : ι) (d : D j k),
      ψ₃ i j k ((1 : B i) ⊗ₜ[A] d) = algebraMap (D j k) (D₃ i j k) d)
    (ρ : ∀ i j, M j →ₗ[B j] Mv i j)
    (hρ : ∀ i j, Function.Bijective ((ρ i j).liftBaseChange (D i j)))
    (ρ₃ : ∀ i j k, Mv j k →ₗ[D j k] Mv₃ i j k)
    (hρ₃ : ∀ i j k, Function.Bijective ((ρ₃ i j k).liftBaseChange (D₃ i j k))) :
    ∃ (e : (∀ i, B i) ⊗[A] (∀ i, M i) ≃+ ∀ i j, Mv i j)
      (e₃ : (∀ i, B i) ⊗[A] ((∀ i, B i) ⊗[A] (∀ i, M i)) →+ ∀ i j k, Mv₃ i j k),
      (∀ (s : ∀ i, B i) (m : ∀ i, M i) (i j : ι),
          e (s ⊗ₜ[A] m) i j = v i j (s i) • ρ i j (m j)) ∧
        Function.Injective e₃ ∧
        ∀ (s : ∀ i, B i) (y : (∀ i, B i) ⊗[A] (∀ i, M i)) (i j k : ι),
          e₃ (s ⊗ₜ[A] y) i j k = u i j k (s i) • ρ₃ i j k (e y j k) := by
  obtain ⟨e, he⟩ := exists_cancelBaseChange_pi A B B D v ψ hv hw ρ hρ
  obtain ⟨f, hf⟩ := exists_cancelBaseChange_pi A B (fun q : Σ _ : ι, ι ↦ D q.1 q.2)
    (fun i q ↦ D₃ i q.1 q.2) (fun i q ↦ u i q.1 q.2) (fun i q ↦ ψ₃ i q.1 q.2)
    (fun i q ↦ hu i q.1 q.2) (fun i q ↦ hw₃ i q.1 q.2)
    (fun i q ↦ ρ₃ i q.1 q.2) (fun i q ↦ hρ₃ i q.1 q.2)
  let cur : (∀ i j, Mv i j) ≃ₗ[A] ∀ q : Σ _ : ι, ι, Mv q.1 q.2 :=
    (LinearEquiv.piCurry A fun i j ↦ Mv i j).symm
  let cur₃ : (∀ (i : ι) (q : Σ _ : ι, ι), Mv₃ i q.1 q.2) ≃ₗ[A] ∀ i j k, Mv₃ i j k :=
    LinearEquiv.piCongrRight fun i ↦ LinearEquiv.piCurry A fun j k ↦ Mv₃ i j k
  refine ⟨e.toAddEquiv, ((TensorProduct.congr (LinearEquiv.refl A (∀ i, B i))
      (e.trans cur)).trans (f.trans cur₃)).toAddMonoidHom, he, ?_, fun s y i j k ↦ ?_⟩
  · exact ((TensorProduct.congr (LinearEquiv.refl A (∀ i, B i))
      (e.trans cur)).trans (f.trans cur₃)).injective
  · change cur₃ (f (TensorProduct.congr (LinearEquiv.refl A (∀ i, B i)) (e.trans cur)
      (s ⊗ₜ[A] y))) i j k = _
    rw [TensorProduct.congr_tmul]
    exact hf s (cur (e y)) i ⟨j, k⟩

end Module.Descent

namespace PresheafOfModules

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{z}}

/-- A map from `(∏ i, B i) ⊗[A] ∏ i, M i` to a product over pairs that multiplies by the `i`-th
component of the ring on pure tensors is semilinear in it. -/
private theorem apply_smul_of_apply_tmul {A : Type*} [CommRing A] {ι : Type*} {B : ι → Type*}
    [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] {D : ι → ι → Type*} [∀ i j, CommRing (D i j)]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]
    {W : ι → ι → Type*} [∀ i j, AddCommGroup (W i j)] [∀ i j, Module (D i j) (W i j)]
    (v : ∀ i j, B i →+* D i j) (ρ : ∀ i j, M j → W i j)
    (e : (∀ i, B i) ⊗[A] (∀ i, M i) →+ ∀ i j, W i j)
    (he : ∀ s m i j, e (s ⊗ₜ m) i j = v i j (s i) • ρ i j (m j))
    (s : ∀ i, B i) (y : (∀ i, B i) ⊗[A] (∀ i, M i)) (i j : ι) :
    e (s • y) i j = v i j (s i) • e y i j := by
  induction y with
  | tmul t m =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, he, he, Pi.mul_apply, map_mul, mul_smul]
  | add y y' hy hy' =>
    rw [smul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hy, hy', Pi.add_apply,
      Pi.add_apply, smul_add]

/-- An additive map from `(∏ i, B i) ⊗[A] ∏ i, M i` to `M i` with the values of the action on pure
tensors is the `i`-th component of the action. -/
private theorem eq_counit_apply {A : Type*} [CommRing A] {ι : Type*} {B : ι → Type*}
    [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module A (M i)] [∀ i, Module (B i) (M i)] [∀ i, IsScalarTower A (B i) (M i)] {i : ι}
    (r : (∀ i, B i) ⊗[A] (∀ i, M i) →+ M i) (hr : ∀ s m, r (s ⊗ₜ m) = s i • m i)
    (x : (∀ i, B i) ⊗[A] (∀ i, M i)) :
    r x = Module.Descent.counit A (∀ i, B i) (∀ i, M i) x i := by
  induction x with
  | tmul s m => rw [hr, Module.Descent.counit_tmul, Pi.smul_apply']
  | add x x' hx hx' => rw [map_add, map_add, Pi.add_apply, hx, hx']

/-- Restriction along `g` and then along a section `f` of `g` is the identity. -/
private theorem restrictₛₗ_restrictₛₗ_of_comp_eq_id {N : PresheafOfModules.{y} R} {Y Z : C}
    {f : Y ⟶ Z} {g : Z ⟶ Y} (h : f ≫ g = 𝟙 Y) (m : N.obj (op Y)) :
    N.restrictₛₗ f.op (N.restrictₛₗ g.op m) = m :=
  (N.restrictₛₗ_restrictₛₗ_op _ _ _).trans (by rw [h]; simp)

/-- Let `{Y i}` be a family with objects `Pb i j` over the pairs and `Pb₃ i j k` over the triples,
with the projections and diagonals of a covering. Let restriction be semilinear over the given ring
maps, let `e` identify `(∏ i, B i) ⊗[A] ∏ i, N(Y i)` with the product of the `N(Pb i j)`, and let
`e₃` inject the tensor product with a second factor `∏ i, B i` into the product of the
`N(Pb₃ i j k)`. Then `∏ i, N(Y i)` carries a descent datum over `∏ i, B i` whose coaction is
restriction along the first projections. -/
theorem exists_family_datum_of_baseChange {N : PresheafOfModules.{y} R}
    {ι : Type*} {Y : ι → C} {Pb : ι → ι → C} {Pb₃ : ι → ι → ι → C}
    (pr₁ : ∀ i j, Pb i j ⟶ Y i) (pr₂ : ∀ i j, Pb i j ⟶ Y j) (δ : ∀ i, Y i ⟶ Pb i i)
    (t₁₂ : ∀ i j k, Pb₃ i j k ⟶ Pb i j) (t₁₃ : ∀ i j k, Pb₃ i j k ⟶ Pb i k)
    (t₂₃ : ∀ i j k, Pb₃ i j k ⟶ Pb j k)
    (hδ₁ : ∀ i, δ i ≫ pr₁ i i = 𝟙 (Y i)) (hδ₂ : ∀ i, δ i ≫ pr₂ i i = 𝟙 (Y i))
    (hc₁ : ∀ i j k, t₁₂ i j k ≫ pr₁ i j = t₁₃ i j k ≫ pr₁ i k)
    (hc₂ : ∀ i j k, t₁₂ i j k ≫ pr₂ i j = t₂₃ i j k ≫ pr₁ j k)
    (hc₃ : ∀ i j k, t₁₃ i j k ≫ pr₂ i k = t₂₃ i j k ≫ pr₂ j k)
    (A : Type*) [CommRing A] (Bi : ι → Type*) [∀ i, CommRing (Bi i)] [∀ i, Algebra A (Bi i)]
    (D : ι → ι → Type*) [∀ i j, CommRing (D i j)]
    (D₃ : ι → ι → ι → Type*) [∀ i j k, CommRing (D₃ i j k)]
    [∀ i, Module A (N.obj (op (Y i)))] [∀ i, Module (Bi i) (N.obj (op (Y i)))]
    [∀ i, IsScalarTower A (Bi i) (N.obj (op (Y i)))]
    [∀ i j, Module (D i j) (N.obj (op (Pb i j)))]
    [∀ i j k, Module (D₃ i j k) (N.obj (op (Pb₃ i j k)))]
    (v₁ : ∀ i j, Bi i →+* D i j) (u₁ : ∀ i j k, Bi i →+* D₃ i j k)
    (w₁₂ : ∀ i j k, D i j →+* D₃ i j k) (w₁₃ : ∀ i j k, D i k →+* D₃ i j k)
    (wδ : ∀ i, D i i →+* Bi i)
    (hwδ : ∀ (i : ι) (b : Bi i), wδ i (v₁ i i b) = b)
    (h₁₂ : ∀ (i j k : ι) (b : Bi i), w₁₂ i j k (v₁ i j b) = u₁ i j k b)
    (h₁₃ : ∀ (i j k : ι) (b : Bi i), w₁₃ i j k (v₁ i k b) = u₁ i j k b)
    (hsmq₁ : ∀ (i j : ι) (b : Bi i) (n : N.obj (op (Y i))),
      N.restrictₛₗ (pr₁ i j).op (b • n) = v₁ i j b • N.restrictₛₗ (pr₁ i j).op n)
    (hsmδ : ∀ (i : ι) (d : D i i) (w : N.obj (op (Pb i i))),
      N.restrictₛₗ (δ i).op (d • w) = wδ i d • N.restrictₛₗ (δ i).op w)
    (hsm₁₂ : ∀ (i j k : ι) (d : D i j) (w : N.obj (op (Pb i j))),
      N.restrictₛₗ (t₁₂ i j k).op (d • w) = w₁₂ i j k d • N.restrictₛₗ (t₁₂ i j k).op w)
    (hsm₁₃ : ∀ (i j k : ι) (d : D i k) (w : N.obj (op (Pb i k))),
      N.restrictₛₗ (t₁₃ i j k).op (d • w) = w₁₃ i j k d • N.restrictₛₗ (t₁₃ i j k).op w)
    (e : (∀ i, Bi i) ⊗[A] (∀ i, N.obj (op (Y i))) ≃+ ∀ i j, N.obj (op (Pb i j)))
    (he : ∀ (s : ∀ i, Bi i) (uu : ∀ i, N.obj (op (Y i))) (i j : ι),
      e (s ⊗ₜ[A] uu) i j = v₁ i j (s i) • N.restrictₛₗ (pr₂ i j).op (uu j))
    (e₃ : (∀ i, Bi i) ⊗[A] ((∀ i, Bi i) ⊗[A] (∀ i, N.obj (op (Y i)))) →+
      ∀ i j k, N.obj (op (Pb₃ i j k)))
    (he₃ : Function.Injective e₃)
    (he₃tmul : ∀ (s : ∀ i, Bi i) (y : (∀ i, Bi i) ⊗[A] (∀ i, N.obj (op (Y i)))) (i j k : ι),
      e₃ (s ⊗ₜ[A] y) i j k = u₁ i j k (s i) • N.restrictₛₗ (t₂₃ i j k).op (e y j k)) :
    ∃ d : Module.Descent.Datum A (∀ i, Bi i) (∀ i, N.obj (op (Y i))),
      ∀ (uu : ∀ i, N.obj (op (Y i))) (i j : ι),
        e (d.coaction uu) i j = N.restrictₛₗ (pr₁ i j).op (uu i) := by
  let P : (∀ i, N.obj (op (Y i))) →+ ∀ i j, N.obj (op (Pb i j)) :=
    .mk' (fun uu i j ↦ N.restrictₛₗ (pr₁ i j).op (uu i)) fun _ _ ↦ by ext; exact map_add _ _ _
  let U : (∀ i j, N.obj (op (Pb i j))) →+ ∀ i j k, N.obj (op (Pb₃ i j k)) :=
    .mk' (fun w i j k ↦ N.restrictₛₗ (t₁₂ i j k).op (w i j)) fun _ _ ↦ by ext; exact map_add _ _ _
  let V : (∀ i j, N.obj (op (Pb i j))) →+ ∀ i j k, N.obj (op (Pb₃ i j k)) :=
    .mk' (fun w i j k ↦ N.restrictₛₗ (t₁₃ i j k).op (w i k)) fun _ _ ↦ by ext; exact map_add _ _ _
  let ε (i : ι) := (N.restrictₛₗ (δ i).op).toAddMonoidHom.comp <|
    (Pi.evalAddMonoidHom _ i).comp <| (Pi.evalAddMonoidHom _ i).comp e.toAddMonoidHom
  refine (Module.Descent.exists_datum_of_comparison A (∀ i, Bi i) e P
    (fun s uu y (hy : P uu = e y) ↦ funext₂ fun i j ↦ ?_) (fun w i ↦ N.restrictₛₗ (δ i).op (w i i))
    (fun uu ↦ funext fun i ↦ ?_)
    (fun x ↦ funext fun i ↦ eq_counit_apply (ε i) (fun s uu ↦ ?_) x) e₃ he₃ U V
    (fun s uu y hy ↦ funext₃ fun i j k ↦ ?_) (fun s uu ↦ funext₃ fun i j k ↦ ?_)
    (fun uu ↦ funext₃ fun i j k ↦ ?_)).imp fun d hd uu i j ↦ congrFun₂ (hd uu) i j
  · exact (hsmq₁ i j (s i) (uu i)).trans <| (congrArg (v₁ i j (s i) • ·) (congrFun₂ hy i j)).trans
      (apply_smul_of_apply_tmul v₁ (fun i j ↦ N.restrictₛₗ (pr₂ i j).op) ↑e he s y i j).symm
  · exact restrictₛₗ_restrictₛₗ_of_comp_eq_id (hδ₁ i) _
  · change N.restrictₛₗ (δ i).op (e (s ⊗ₜ uu) i i) = _
    rw [he, hsmδ, hwδ, restrictₛₗ_restrictₛₗ_of_comp_eq_id (hδ₂ i)]
  · change _ = N.restrictₛₗ (t₁₂ i j k).op (e (s ⊗ₜ uu) i j)
    have hy' : N.restrictₛₗ (pr₁ j k).op (uu j) = e y j k := congrFun₂ hy j k
    rw [he₃tmul, ← hy', N.restrictₛₗ_restrictₛₗ_op, he, hsm₁₂, h₁₂,
      N.restrictₛₗ_restrictₛₗ_op, hc₂]
  · change _ = N.restrictₛₗ (t₁₃ i j k).op (e (s ⊗ₜ uu) i k)
    rw [he₃tmul, he, Pi.one_apply, map_one, one_smul, N.restrictₛₗ_restrictₛₗ_op, he, hsm₁₃, h₁₃,
      N.restrictₛₗ_restrictₛₗ_op, hc₃]
  · change N.restrictₛₗ (t₁₂ i j k).op (N.restrictₛₗ (pr₁ i j).op (uu i)) =
      N.restrictₛₗ (t₁₃ i j k).op (N.restrictₛₗ (pr₁ i k).op (uu i))
    rw [N.restrictₛₗ_restrictₛₗ_op, N.restrictₛₗ_restrictₛₗ_op, hc₁]

end PresheafOfModules

namespace SheafOfModules

universe w uC vC r m

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- Sections of a sheaf of modules over the members of a covering of `T` that agree on the fibre
products are the restrictions of a section over `T`. -/
theorem exists_restrictₛₗ_eq_of_pairwise_eq (N : SheafOfModules.{m} R) {T : C} {ι : Type w}
    {Y : ι → C} (g : ∀ i, Y i ⟶ T) {Pb : ι → ι → C}
    (pr₁ : ∀ i j, Pb i j ⟶ Y i) (pr₂ : ∀ i j, Pb i j ⟶ Y j)
    (hpb : ∀ i j, IsPullback (pr₁ i j) (pr₂ i j) (g i) (g j))
    (hcov : Sieve.ofArrows Y g ∈ J T) (uu : ∀ i, N.val.obj (op (Y i)))
    (hagree : ∀ i j, N.val.restrictₛₗ (pr₁ i j).op (uu i) =
      N.val.restrictₛₗ (pr₂ i j).op (uu j)) :
    ∃ n : N.val.obj (op T), ∀ i, N.val.restrictₛₗ (g i).op n = uu i := by
  have hcompat : Presieve.Arrows.Compatible
      (N.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m}) g uu := by
    intro i j Z gi gj hcomm
    have h₁ : N.val.restrictₛₗ gi.op (uu i) =
        N.val.restrictₛₗ ((hpb i j).lift gi gj hcomm).op
          (N.val.restrictₛₗ (pr₁ i j).op (uu i)) := by
      rw [N.val.restrictₛₗ_restrictₛₗ_op, (hpb i j).lift_fst]
    have h₂ : N.val.restrictₛₗ gj.op (uu j) =
        N.val.restrictₛₗ ((hpb i j).lift gi gj hcomm).op
          (N.val.restrictₛₗ (pr₂ i j).op (uu j)) := by
      rw [N.val.restrictₛₗ_restrictₛₗ_op, (hpb i j).lift_snd]
    exact h₁.trans ((congrArg _ (hagree i j)).trans h₂.symm)
  obtain ⟨n, hn, -⟩ := (Presieve.isSheafFor_arrows_iff _ g).1
    (N.isSheafFor_ofArrows g hcov) uu hcompat
  exact ⟨n, hn⟩

end SheafOfModules
