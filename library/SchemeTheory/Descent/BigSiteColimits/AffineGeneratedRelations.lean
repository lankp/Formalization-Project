/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffineGeneratedRelations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.BigSiteColimits.AffineCokernelDescent
public import SchemeTheory.Descent.BigSiteColimits.SheafBaseChange

/-!
# Descent of images and kernels on sections

## Main results

* `Module.Descent.mem_range_of_mem_range_of_baseChangeHom`: an element is in the image of a linear
  map if it is after a faithfully flat base change.
* `Module.BaseChange.mem_range_of_forall_mem_range_of_liftBaseChange`: the same for a finite family
  of algebras whose product is faithfully flat.
* `SheafOfModules.bijective_liftBaseChange_of_exact_sections`: the sections over `W` of a module
  with a presentation that is exact on sections are the base change of those over `T`.
* `SheafOfModules.injective_val_app_of_isLimit_kernelFork`,
  `SheafOfModules.mem_range_val_app_of_isLimit_kernelFork`: a kernel of sheaves of modules is a
  kernel on sections.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe y v w u t

namespace Module.Descent

variable (A Sa : Type*) [CommRing A] [CommRing Sa] [Algebra A Sa] [Module.FaithfullyFlat A Sa]

/-- Let `Sa` be faithfully flat over `A`, and let `fS` be a map that is the base change of `f`
through a surjection `eM` and an injection `eM'`. If the image of `1 ⊗ m'` is a value of `fS`, then
`m'` is a value of `f`. -/
theorem mem_range_of_mem_range_of_baseChangeHom
    {M M' MS M'S : Type*} [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A M']
    [AddCommGroup MS] [AddCommGroup M'S] (f : M →ₗ[A] M') (fS : MS →+ M'S)
    (eM : Sa ⊗[A] M →+ MS) (heM : Function.Surjective eM)
    (eM' : Sa ⊗[A] M' →+ M'S) (heM' : Function.Injective eM')
    (hsq : ∀ z, fS (eM z) = eM' (LinearMap.lTensor Sa f z))
    {m' : M'} (hm : ∃ q, fS q = eM' ((1 : Sa) ⊗ₜ[A] m')) :
    m' ∈ LinearMap.range f := by
  obtain ⟨q, hq⟩ := hm
  obtain ⟨z, rfl⟩ := heM q
  exact mem_range_of_one_tmul_mem_range A Sa f ⟨z, heM' ((hsq z).symm.trans hq)⟩

end Module.Descent

namespace Module.BaseChange

variable (A : Type*) [CommRing A] {ιi : Type*} [Finite ιi] (Bi : ιi → Type*)
  [∀ i, CommRing (Bi i)] [∀ i, Algebra A (Bi i)]

/-- Let the product of finitely many `A`-algebras `B i` be faithfully flat over `A`. Let
`B i ⊗[A] PT → PW i` be surjective and `B i ⊗[A] NT → NW i` injective, compatibly with
`bT : PT → NT` and `bW i : PW i → NW i`. If the image of `n` in every `NW i` is a value of `bW i`,
then `n` is a value of `bT`. -/
theorem mem_range_of_forall_mem_range_of_liftBaseChange
    [Module.FaithfullyFlat A (∀ i, Bi i)]
    {PT NT : Type*} [AddCommGroup PT] [Module A PT] [AddCommGroup NT] [Module A NT]
    {PW NW : ιi → Type*} [∀ i, AddCommGroup (PW i)] [∀ i, Module A (PW i)]
    [∀ i, Module (Bi i) (PW i)] [∀ i, IsScalarTower A (Bi i) (PW i)]
    [∀ i, AddCommGroup (NW i)] [∀ i, Module A (NW i)]
    [∀ i, Module (Bi i) (NW i)] [∀ i, IsScalarTower A (Bi i) (NW i)]
    (bT : PT →ₗ[A] NT) (bW : ∀ i, PW i →ₗ[Bi i] NW i)
    (rP : ∀ i, PT →ₗ[A] PW i) (rN : ∀ i, NT →ₗ[A] NW i)
    (hsq : ∀ (i) (q : PT), rN i (bT q) = bW i (rP i q))
    (hP : ∀ i, Function.Surjective ((rP i).liftBaseChange (Bi i)))
    (hN : ∀ i, Function.Injective ((rN i).liftBaseChange (Bi i)))
    {n : NT} (hn : ∀ i, rN i n ∈ LinearMap.range (bW i)) :
    n ∈ LinearMap.range bT := by
  obtain ⟨EP, hEP : ∀ (s : ∀ i, Bi i) (m : PT) (i : ιi), EP (s ⊗ₜ[A] m) i = s i ⊗ₜ[A] m⟩ :=
    exists_piAddEquiv A PT Bi (fun i ↦ Bi i ⊗[A] PT) fun _ ↦ AddEquiv.refl _
  obtain ⟨EN, hEN : ∀ (s : ∀ i, Bi i) (m : NT) (i : ιi), EN (s ⊗ₜ[A] m) i = s i ⊗ₜ[A] m⟩ :=
    exists_piAddEquiv A NT Bi (fun i ↦ Bi i ⊗[A] NT) fun _ ↦ AddEquiv.refl _
  let eP : (∀ i, Bi i) ⊗[A] PT →+ (∀ i, PW i) :=
    (AddMonoidHom.piMap fun i ↦ ((rP i).liftBaseChange (Bi i) : _ →+ _)).comp EP.toAddMonoidHom
  let eN : (∀ i, Bi i) ⊗[A] NT →+ (∀ i, NW i) :=
    (AddMonoidHom.piMap fun i ↦ ((rN i).liftBaseChange (Bi i) : _ →+ _)).comp EN.toAddMonoidHom
  let fS : (∀ i, PW i) →+ (∀ i, NW i) := AddMonoidHom.piMap fun i ↦ (bW i : _ →+ _)
  have heP : Function.Surjective eP := fun q ↦ by
    choose z hz using fun i ↦ hP i (q i)
    exact ⟨EP.symm z, funext fun i ↦ (congrArg (fun w ↦ (rP i).liftBaseChange (Bi i) (w i))
      (EP.apply_symm_apply z)).trans (hz i)⟩
  have heN : Function.Injective eN := fun z z' hzz' ↦
    EN.injective (funext fun i ↦ hN i (congrFun hzz' i))
  have hsqS : ∀ z, fS (eP z) = eN (LinearMap.lTensor (∀ i, Bi i) bT z) := fun z ↦ by
    induction z with
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul s q =>
      refine funext fun i ↦ ?_
      change bW i ((rP i).liftBaseChange (Bi i) (EP (s ⊗ₜ[A] q) i)) =
        (rN i).liftBaseChange (Bi i) (EN (LinearMap.lTensor (∀ i, Bi i) bT (s ⊗ₜ[A] q)) i)
      rw [hEP s q i, LinearMap.lTensor_tmul, hEN s (bT q) i, LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul, map_smul, hsq i q]
  refine Module.Descent.mem_range_of_mem_range_of_baseChangeHom A (∀ i, Bi i) bT fS eP heP eN heN
    hsqS ?_
  choose q hq using hn
  refine ⟨fun i ↦ q i, funext fun i ↦ ?_⟩
  change bW i (q i) = (rN i).liftBaseChange (Bi i) (EN ((1 : ∀ i, Bi i) ⊗ₜ[A] n) i)
  rw [hEN (1 : ∀ i, Bi i) n i, LinearMap.liftBaseChange_tmul, Pi.one_apply, one_smul, hq i]

end Module.BaseChange

namespace SheafOfModules

section Generic

universe uC vC rr tt ww

variable {C : Type uC} [Category.{vC} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{rr}}
  {T W : C} {K I : Type ww} {Q P N : SheafOfModules.{max tt rr} R}
  (κ : ∀ _ : K, uliftForPresentation.{uC, vC, rr, rr, tt} (unit R) ⟶ Q)
  (ι : ∀ _ : I, uliftForPresentation.{uC, vC, rr, rr, tt} (unit R) ⟶ P)
  (h : W ⟶ T) (A Bc : Type*) [CommRing A] [CommRing Bc] [Algebra A Bc]
  [Module A (Q.val.obj (op T))] [Module A (P.val.obj (op T))] [Module A (N.val.obj (op T))]
  [Module A (Q.val.obj (op W))] [Module Bc (Q.val.obj (op W))]
  [IsScalarTower A Bc (Q.val.obj (op W))]
  [Module A (P.val.obj (op W))] [Module Bc (P.val.obj (op W))]
  [IsScalarTower A Bc (P.val.obj (op W))]
  [Module A (N.val.obj (op W))] [Module Bc (N.val.obj (op W))]
  [IsScalarTower A Bc (N.val.obj (op W))]
  (basQT : Module.Basis K A (Q.val.obj (op T))) (basQW : Module.Basis K Bc (Q.val.obj (op W)))
  (basPT : Module.Basis I A (P.val.obj (op T))) (basPW : Module.Basis I Bc (P.val.obj (op W)))
  (hbasQT : ∀ k, basQT k = tautGen κ k (op T)) (hbasQW : ∀ k, basQW k = tautGen κ k (op W))
  (hbasPT : ∀ i, basPT i = tautGen ι i (op T)) (hbasPW : ∀ i, basPW i = tautGen ι i (op W))
  (rQ : Q.val.obj (op T) →ₗ[A] Q.val.obj (op W)) (hrQ : ∀ y, rQ y = Q.val.restrictₛₗ h.op y)
  (rP : P.val.obj (op T) →ₗ[A] P.val.obj (op W)) (hrP : ∀ y, rP y = P.val.restrictₛₗ h.op y)
  (rN : N.val.obj (op T) →ₗ[A] N.val.obj (op W)) (hrN : ∀ y, rN y = N.val.restrictₛₗ h.op y)

include hbasQT hbasQW hbasPT hbasPW hrQ hrP hrN in
/-- Let `Q ⟶ P ⟶ N` be a presentation by coproducts of copies of the structure sheaf that have the
images of the unit sections as bases over `T` and `W`. If `P ⟶ N` is surjective on the sections over
`T` and `W`, and its kernel over `W` is the image of `Q`, then the sections of `N` over `W` are the
base change of those over `T`. -/
theorem bijective_liftBaseChange_of_exact_sections (a : Q ⟶ P) (b : P ⟶ N)
    (aT : Q.val.obj (op T) →ₗ[A] P.val.obj (op T)) (haT : ∀ q, aT q = a.val.app (op T) q)
    (bT : P.val.obj (op T) →ₗ[A] N.val.obj (op T)) (hbT : ∀ q, bT q = b.val.app (op T) q)
    (aW : Q.val.obj (op W) →ₗ[Bc] P.val.obj (op W)) (haW : ∀ q, aW q = a.val.app (op W) q)
    (bW : P.val.obj (op W) →ₗ[Bc] N.val.obj (op W)) (hbW : ∀ q, bW q = b.val.app (op W) q)
    (hab : ∀ q, b.val.app (op T) (a.val.app (op T) q) = 0)
    (hsurjT : Function.Surjective (b.val.app (op T)))
    (hsurjW : Function.Surjective (b.val.app (op W)))
    (hkerW : ∀ y, b.val.app (op W) y = 0 → y ∈ LinearMap.range (a.val.app (op W)).hom) :
    Function.Bijective (rN.liftBaseChange Bc) := by
  refine Module.BaseChange.bijective_liftBaseChange_of_presentation aT bT aW bW rQ rP rN
    (fun q ↦ ?_) (fun q ↦ ?_)
    (bijective_liftBaseChange_of_tautBasis κ h A Bc basQT basQW hbasQT hbasQW rQ hrQ)
    (bijective_liftBaseChange_of_tautBasis ι h A Bc basPT basPW hbasPT hbasPW rP hrP)
    (fun n ↦ ?_) (fun n ↦ ?_) (fun q ↦ ?_) fun q hq ↦ ?_
  · rw [haT, hrP, haW, hrQ]
    exact (PresheafOfModules.naturality_apply a.val h.op q).symm
  · rw [hbT, hrN, hbW, hrP]
    exact (PresheafOfModules.naturality_apply b.val h.op q).symm
  · obtain ⟨q, hq⟩ := hsurjT n
    exact ⟨q, by rw [hbT]; exact hq⟩
  · obtain ⟨q, hq⟩ := hsurjW n
    exact ⟨q, by rw [hbW]; exact hq⟩
  · rw [hbT, haT]
    exact hab q
  · obtain ⟨y, hy⟩ := hkerW q (by rw [← hbW]; exact hq)
    exact ⟨y, by rw [haW]; exact hy⟩

end Generic

section Kernel

universe uK vK rK mK

variable {C : Type uK} [Category.{vK} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{rK}}
  {P N Z : SheafOfModules.{mK} R} {b : P ⟶ N} {k : Z ⟶ P} {hk : k ≫ b = 0}

/-- The inclusion of a kernel of sheaves of modules is injective on sections. -/
theorem injective_val_app_of_isLimit_kernelFork (hZ : IsLimit (KernelFork.ofι k hk)) (X : Cᵒᵖ) :
    Function.Injective (k.val.app X) := by
  have _ : (evaluation R X).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  exact (ModuleCat.mono_iff_injective _).1
    (mono_of_isLimit_fork (KernelFork.mapIsLimit _ hZ (evaluation R X)))

/-- A section that a morphism of sheaves of modules sends to zero comes from the kernel. -/
theorem mem_range_val_app_of_isLimit_kernelFork (hZ : IsLimit (KernelFork.ofι k hk)) (X : Cᵒᵖ)
    {q : P.val.obj X} (hq : b.val.app X q = 0) :
    q ∈ LinearMap.range (k.val.app X).hom := by
  have _ : (evaluation R X).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  have hz : (evaluation R X).map k ≫ (evaluation R X).map b = 0 := by
    rw [← Functor.map_comp, hk, Functor.map_zero]
  have hex := (ShortComplex.mk _ _ hz).exact_of_f_is_kernel
    (KernelFork.mapIsLimit _ hZ (evaluation R X))
  rw [ShortComplex.moduleCat_exact_iff] at hex
  exact hex q hq

end Kernel

end SheafOfModules
