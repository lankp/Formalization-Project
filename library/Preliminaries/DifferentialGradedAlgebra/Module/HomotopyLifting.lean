/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/HomotopyLifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; rewritten; products and filtrations
by one lemma on submodules of a product
-/
module

public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import Mathlib.LinearAlgebra.Prod
public import Preliminaries.DifferentialGradedAlgebra.Module.AdmissibleCriterion
public import Preliminaries.DifferentialGradedAlgebra.Module.QuasiIsomorphism

/-!
# Modules without maps from acyclic modules

The differential graded modules `I` for which `Hom_{K(A)}(N, I) = 0` for all acyclic `N` are closed
under products and under extensions along separated and complete filtrations.  A null-homotopy of
`N ⟶ I` is built from null-homotopies on the factors, or modulo the stages of the filtration.

## Main results

* `DifferentialGradedModule.rightOrthogonal_acyclic_iff`: the condition in terms of homotopies.
* `DifferentialGradedModule.rightOrthogonal_acyclic_of_product`: products.
* `DifferentialGradedModule.rightOrthogonal_acyclic_of_completeFiltration`: filtrations.

## References

* [Stacks Project, Tag 09KS](https://stacks.math.columbia.edu/tag/09KS)
-/

@[expose] public section

open CategoryTheory

universe u v w w' t

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A : DifferentialGradedAlgebra.{u, v} R}
  {M : DifferentialGradedModule.{u, v, w} A} {N : DifferentialGradedModule.{u, v, w'} A}

private theorem d_map_add_map_d_op_smul (h : M.M →ₗ[MulOpposite A.A] N.M)
    (hgr : ∀ (n : ℤ) (x : M.M), x ∈ M.grading n → h x ∈ N.grading (n - 1)) (x : M.M) (a : A.A) :
    N.d (h (MulOpposite.op a • x)) + h (M.d (MulOpposite.op a • x)) =
      MulOpposite.op a • (N.d (h x) + h (M.d x)) := by
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | @homogeneous n x =>
    have hw : ((n - 1).negOnePow : ℤ) = -(n.negOnePow : ℤ) := by
      simp [Int.negOnePow_sub]
    rw [map_smul, leibniz_apply N (n - 1) (h x) (hgr n x x.2) a, leibniz_apply M n x x.2 a,
      map_add, map_smul, map_zsmul, map_smul, hw, neg_smul, smul_add]
    abel
  | add x y hx hy =>
    rw [smul_add, map_add, map_add, map_add, map_add, add_add_add_comm, hx, hy, ← smul_add,
      map_add, map_add, map_add, map_add, add_add_add_comm]

/-- The homomorphism `d h + h d` given by an `A`-linear map `h` of degree `-1`. -/
def commutatorHom (h : M.M →ₗ[MulOpposite A.A] N.M)
    (hgr : ∀ (n : ℤ) (x : M.M), x ∈ M.grading n → h x ∈ N.grading (n - 1)) : Hom M N where
  toFun := N.d ∘ₗ h.restrictScalars R + (h.restrictScalars R) ∘ₗ M.d
  map_smul x a := by exact d_map_add_map_d_op_smul h hgr x a
  map_grading := by
    intro n x hx
    refine (N.grading n).add_mem ?_ ?_
    · have := N.d_mem (n - 1) (h x) (hgr n x hx)
      rwa [show n - 1 + 1 = n from by ring] at this
    · have := hgr (n + 1) (M.d x) (M.d_mem n x hx)
      rwa [show n + 1 - 1 = n from by ring] at this
  map_d := by
    ext x
    have hM := LinearMap.congr_fun M.d_comp_d x
    have hN := LinearMap.congr_fun N.d_comp_d (h x)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hM hN
    simp only [LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.restrictScalars_apply, map_add, hM, hN, map_zero]
    abel

/-- The value of `d h + h d`. -/
@[simp] theorem commutatorHom_toFun_apply (h : M.M →ₗ[MulOpposite A.A] N.M)
    (hgr : ∀ (n : ℤ) (x : M.M), x ∈ M.grading n → h x ∈ N.grading (n - 1)) (x : M.M) :
    (commutatorHom h hgr).toFun x = N.d (h x) + h (M.d x) := rfl

/-- A graded homomorphism as a map of right `A`-modules. -/
def GradedHom.opLinearMap (f : GradedHom M N) : M.M →ₗ[MulOpposite A.A] N.M where
  toFun := f.toFun
  map_add' := f.toFun.map_add
  map_smul' s x := by
    rw [← MulOpposite.op_unop s]
    exact f.map_smul x s.unop

/-- `f.opLinearMap` has the same values as `f`. -/
@[simp] theorem GradedHom.opLinearMap_apply (f : GradedHom M N) (x : M.M) :
    f.opLinearMap x = f.toFun x := rfl

/-- A differential graded module is orthogonal on the right to the acyclic modules in `K(A, d)` if
and only if every homomorphism to it from an acyclic module is null-homotopic. -/
theorem rightOrthogonal_acyclic_iff (M : DifferentialGradedModule.{u, v, w} A) :
    (acyclic A).rightOrthogonal ((toHomotopyCategory A).obj M) ↔
      ∀ (N : DifferentialGradedModule.{u, v, w} A), N.toCochainComplex.Acyclic →
        ∀ g : N ⟶ M, Homotopic g 0 := by
  refine ⟨fun hM N hN g ↦ (toHomotopyCategory_map_eq_zero_iff g).mp (hM _ hN), fun hM Y f hY ↦ ?_⟩
  obtain ⟨g, rfl⟩ := (toHomotopyCategory A).map_surjective (X := Y.as) (Y := M) f
  exact (toHomotopyCategory_map_eq_zero_iff g).mpr (hM _ hY g)

/-- Let `Γ ⊆ N × I` be a submodule that contains no `(0, z)` with `z ≠ 0`, and that contains, for
every homogeneous `x`, some `(x, z)` with `deg z = deg x - 1`. Then `Γ` contains the graph of an
`A`-linear map of degree `-1`. -/
theorem exists_linearMap_mem {I : DifferentialGradedModule.{u, v, w} A}
    (Γ : Submodule (MulOpposite A.A) (N.M × I.M)) (huniq : ∀ z, (0, z) ∈ Γ → z = 0)
    (hex : ∀ (n : ℤ) (x : N.M), x ∈ N.grading n → ∃ z ∈ I.grading (n - 1), (x, z) ∈ Γ) :
    ∃ h : N.M →ₗ[MulOpposite A.A] I.M,
      (∀ (n : ℤ) (x : N.M), x ∈ N.grading n → h x ∈ I.grading (n - 1)) ∧ ∀ x, (x, h x) ∈ Γ := by
  have huniq' {x z z'} (hz : (x, z) ∈ Γ) (hz' : (x, z') ∈ Γ) : z = z' :=
    sub_eq_zero.1 (huniq _ (by simpa using Γ.sub_mem hz hz'))
  have hex' (x : N.M) : ∃ z, (x, z) ∈ Γ := by
    induction x using DirectSum.Decomposition.inductionOn N.grading with
    | zero => exact ⟨0, Γ.zero_mem⟩
    | homogeneous x => exact (hex _ x x.2).imp fun _ h ↦ h.2
    | add x y hx hy => exact ⟨_, Γ.add_mem hx.choose_spec hy.choose_spec⟩
  choose h hh using hex'
  refine ⟨{ toFun := h
            map_add' := fun x y ↦ huniq' (hh _) (Γ.add_mem (hh x) (hh y))
            map_smul' := fun a x ↦ huniq' (hh _) (Γ.smul_mem a (hh x)) }, fun n x hx ↦ ?_, hh⟩
  obtain ⟨z, hz, hz'⟩ := hex n x hx
  rw [huniq' hz' (hh x)] at hz
  exact hz

/-- A product of modules that are orthogonal on the right to the acyclic modules is orthogonal on
the right to the acyclic modules. Here `P` is the product of the `Q i` with projections `π i` if
elements with components zero vanish and every family of elements of degree `n` comes from one of
degree `n`. -/
theorem rightOrthogonal_acyclic_of_product {ι : Type t}
    {Q : ι → DifferentialGradedModule.{u, v, w} A} {P : DifferentialGradedModule.{u, v, w} A}
    (π : ∀ i, P ⟶ Q i)
    (hsep : ∀ y : P.M, (∀ i, (π i).toFun y = 0) → y = 0)
    (hlift : ∀ (n : ℤ) (q : ∀ i, (Q i).M), (∀ i, q i ∈ (Q i).grading n) →
      ∃ y ∈ P.grading n, ∀ i, (π i).toFun y = q i)
    (hQ : ∀ i, (acyclic A).rightOrthogonal ((toHomotopyCategory A).obj (Q i))) :
    (acyclic A).rightOrthogonal ((toHomotopyCategory A).obj P) := by
  rw [rightOrthogonal_acyclic_iff]
  intro N hN f
  have h (i : ι) : Homotopy (f ≫ π i) 0 :=
    ((rightOrthogonal_acyclic_iff (Q i)).1 (hQ i) N hN (f ≫ π i)).some
  obtain ⟨H, hH, hπ⟩ := exists_linearMap_mem (N := N) (I := P)
    (⨅ i, LinearMap.eqLocus ((π i).toGradedHom.opLinearMap ∘ₗ LinearMap.snd _ _ _)
      ((h i).toLinearMap ∘ₗ LinearMap.fst _ _ _))
    (fun z hz ↦ hsep z fun i ↦ ((Submodule.mem_iInf _).1 hz i).trans (map_zero (h i).toLinearMap))
    (fun n x hx ↦ (hlift (n - 1) _ fun i ↦ (h i).map_grading n x hx).imp fun z hz ↦
      ⟨hz.1, (Submodule.mem_iInf _).2 hz.2⟩)
  have hπ' (i : ι) (x : N.M) : (π i).toFun (H x) = (h i).toLinearMap x :=
    (Submodule.mem_iInf _).1 (hπ x) i
  refine ⟨{ toLinearMap := H, map_grading := hH, homotopy_eq := fun x ↦
    sub_eq_zero.1 (hsep _ fun i ↦ ?_) }⟩
  have hi := (h i).homotopy_eq x
  simp only [Hom.hom_zero_toFun, LinearMap.zero_apply, sub_zero, Hom.comp_toFun_apply] at hi ⊢
  rw [map_sub, map_add, Hom.toFun_d_apply, hπ', hπ', hi, sub_self]

/-- A homomorphism whose values lie in the image of an injective homomorphism factors through it. -/
theorem exists_factor_of_range_le {K L : DifferentialGradedModule.{u, v, w} A} (incl : K ⟶ L)
    (hinj : Function.Injective incl.toFun) {T : DifferentialGradedModule.{u, v, w} A} (e : T ⟶ L)
    (he : ∀ x, ∃ y, incl.toFun y = e.toFun x) :
    ∃ ebar : T ⟶ K, ∀ x, incl.toFun (ebar.toFun x) = e.toFun x := by
  let φ : T.M →ₗ[R] K.M :=
    (LinearEquiv.ofInjective incl.toFun hinj).symm.toLinearMap ∘ₗ e.toFun.codRestrict _ he
  have hφ (x : T.M) : incl.toFun (φ x) = e.toFun x :=
    congrArg Subtype.val ((LinearEquiv.ofInjective incl.toFun hinj).apply_symm_apply _)
  refine ⟨{ toFun := φ, map_smul := fun x a ↦ hinj ?_, map_grading := fun n x hx ↦ ?_
            map_d := LinearMap.ext fun x ↦ hinj ?_ }, hφ⟩
  · rw [hφ, e.map_smul, incl.map_smul, hφ]
  · exact Hom.mem_grading_of_injective hinj (hφ x ▸ e.map_grading n x hx)
  · exact (hφ _).trans ((Hom.toFun_d_apply e x).trans
      ((congrArg L.d (hφ x).symm).trans (Hom.toFun_d_apply incl _).symm))

section Filtration

variable {N I : DifferentialGradedModule.{u, v, w} A}

/-- Let `F₂ ⟶ F₁ ⟶ G` be an admissible short exact sequence with `F₁ ⊆ I`, such that every
homomorphism `N ⟶ G` is null-homotopic. A null-homotopy `h` of `f : N ⟶ I` modulo `F₁` becomes a
null-homotopy modulo `F₂` after the addition of a map `N ⟶ F₁`. -/
private theorem exists_homotopy_mod_next_stage {F₁ F₂ G : DifferentialGradedModule.{u, v, w} A}
    {emb : F₁ ⟶ I} {incl : F₂ ⟶ F₁} {quot : F₁ ⟶ G} (hemb : Function.Injective emb.toFun)
    (hadm : IsAdmissibleShortExact incl quot) (hG : ∀ e : N ⟶ G, Homotopic e 0) (f : N ⟶ I)
    (h : N.M →ₗ[MulOpposite A.A] I.M)
    (hgr : ∀ (n : ℤ) (x : N.M), x ∈ N.grading n → h x ∈ I.grading (n - 1))
    (hmod : ∀ x, ∃ y, emb.toFun y = f.toFun x - (I.d (h x) + h (N.d x))) :
    ∃ k : N.M →ₗ[MulOpposite A.A] F₁.M,
      (∀ (n : ℤ) (x : N.M), x ∈ N.grading n → k x ∈ F₁.grading (n - 1)) ∧
      ∀ x, ∃ y, emb.toFun (incl.toFun y) = f.toFun x
        - (I.d (h x + emb.toFun (k x)) + (h (N.d x) + emb.toFun (k (N.d x)))) := by
  let e' : N ⟶ I := f - commutatorHom h hgr
  have he' (x : N.M) : e'.toFun x = f.toFun x - (I.d (h x) + h (N.d x)) :=
    LinearMap.congr_fun (Hom.hom_sub_toFun f (commutatorHom h hgr)) x
  obtain ⟨e, he⟩ := exists_factor_of_range_le emb hemb e' fun x ↦
    (hmod x).imp fun y hy ↦ hy.trans (he' x).symm
  obtain ⟨H⟩ := hG (e ≫ quot)
  obtain ⟨σ, hσ⟩ := hadm.admissibleEpi
  let k := σ.opLinearMap ∘ₗ H.toLinearMap
  have hk (x : N.M) : quot.toFun (k x) = H.toLinearMap x := hσ _
  refine ⟨k, fun n x hx ↦ σ.map_grading (n - 1) _ (H.map_grading n x hx), fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ : e.toFun x - (F₁.d (k x) + k (N.d x)) ∈ LinearMap.range incl.toFun := by
    have hx := H.homotopy_eq x
    rw [Hom.hom_zero_toFun, LinearMap.zero_apply, sub_zero, Hom.comp_toFun_apply] at hx
    rw [hadm.exact, LinearMap.mem_ker, map_sub, map_add, Hom.toFun_d_apply, hk, hk, hx, sub_self]
  refine ⟨y, ?_⟩
  rw [hy, map_sub, he, map_add, Hom.toFun_d_apply, he', map_add]
  abel

variable {F G : ℕ → DifferentialGradedModule.{u, v, w} A} {emb : ∀ i, F i ⟶ I}
  {incl : ∀ i, F (i + 1) ⟶ F i} {quot : ∀ i, F i ⟶ G i}

/-- Under the hypotheses of `rightOrthogonal_acyclic_of_completeFiltration`, a homomorphism `N ⟶ I`
has null-homotopies `h i` modulo `F i` with `h (i + 1) - h i` in `F i`. -/
private theorem exists_homotopy_mod_stages (hemb : ∀ i, Function.Injective (emb i).toFun)
    (hincl : ∀ i x, (emb i).toFun ((incl i).toFun x) = (emb (i + 1)).toFun x)
    (hadm : ∀ i, IsAdmissibleShortExact (incl i) (quot i))
    (htop : Function.Surjective (emb 0).toFun)
    (hG : ∀ i (e : N ⟶ G i), Homotopic e 0) (f : N ⟶ I) :
    ∃ h : ℕ → N.M →ₗ[MulOpposite A.A] I.M,
      (∀ i (n : ℤ) (x : N.M), x ∈ N.grading n → h i x ∈ I.grading (n - 1)) ∧
      (∀ i x, ∃ y, (emb i).toFun y = f.toFun x - (I.d (h i x) + h i (N.d x))) ∧
      ∀ i x, ∃ y, (emb i).toFun y = h (i + 1) x - h i x := by
  let T (i : ℕ) := {h : N.M →ₗ[MulOpposite A.A] I.M //
    (∀ (n : ℤ) (x : N.M), x ∈ N.grading n → h x ∈ I.grading (n - 1)) ∧
      ∀ x, ∃ y, (emb i).toFun y = f.toFun x - (I.d (h x) + h (N.d x))}
  have step (i : ℕ) (h : T i) : ∃ h' : T (i + 1), ∀ x, ∃ y, (emb i).toFun y = h'.1 x - h.1 x := by
    obtain ⟨k, hk, hk'⟩ := exists_homotopy_mod_next_stage (hemb i) (hadm i) (hG i) f h.1 h.2.1 h.2.2
    refine ⟨⟨h.1 + (emb i).toGradedHom.opLinearMap ∘ₗ k, fun n x hx ↦ ?_, fun x ↦ ?_⟩, fun x ↦
      ⟨k x, (add_sub_cancel_left _ _).symm⟩⟩
    · exact add_mem (h.2.1 n x hx) ((emb i).map_grading (n - 1) _ (hk n x hx))
    · exact (hk' x).imp fun y hy ↦ (hincl i y).symm.trans hy
  choose next hnext using step
  let h (i : ℕ) : T i := Nat.rec ⟨0, fun _ _ _ ↦ zero_mem _, fun x ↦ htop _⟩ next i
  exact ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2, fun i ↦ hnext i (h i)⟩

/-- Let `I = F₀ ⊇ F₁ ⊇ ⋯` be a separated and complete filtration whose inclusions are admissible
monomorphisms. If the quotients `Gᵢ = Fᵢ / Fᵢ₊₁` are orthogonal on the right to the acyclic modules,
then so is `I`. -/
theorem rightOrthogonal_acyclic_of_completeFiltration
    (hemb : ∀ i, Function.Injective (emb i).toFun)
    (hincl : ∀ i x, (emb i).toFun ((incl i).toFun x) = (emb (i + 1)).toFun x)
    (hadm : ∀ i, IsAdmissibleShortExact (incl i) (quot i))
    (htop : Function.Surjective (emb 0).toFun)
    (hsep : ∀ x : I.M, (∀ i, ∃ y, (emb i).toFun y = x) → x = 0)
    (hcomplete : ∀ (n : ℤ) (x : ℕ → I.M), (∀ i, x i ∈ I.grading n) →
      (∀ i, ∃ y, y ∈ (F i).grading n ∧ x (i + 1) - x i = (emb i).toFun y) →
      ∃ z, z ∈ I.grading n ∧ ∀ i, ∃ y, y ∈ (F i).grading n ∧ z - x i = (emb i).toFun y)
    (hG : ∀ i, (acyclic A).rightOrthogonal ((toHomotopyCategory A).obj (G i))) :
    (acyclic A).rightOrthogonal ((toHomotopyCategory A).obj I) := by
  rw [rightOrthogonal_acyclic_iff]
  intro N hN f
  obtain ⟨h, hgr, hf, hdiff⟩ := exists_homotopy_mod_stages hemb hincl hadm htop
    (fun i ↦ (rightOrthogonal_acyclic_iff (G i)).1 (hG i) N hN) f
  have hmem (i : ℕ) (n : ℤ) (y : (F i).M) (hy : (emb i).toFun y ∈ I.grading n) :
      y ∈ (F i).grading n :=
    Hom.mem_grading_of_injective (hemb i) hy
  obtain ⟨H, hH, hh⟩ := exists_linearMap_mem (N := N) (I := I)
    (⨅ i, (LinearMap.range (emb i).toGradedHom.opLinearMap).comap
      (LinearMap.snd _ _ _ - h i ∘ₗ LinearMap.fst _ _ _))
    (fun z hz ↦ hsep z fun i ↦ ((Submodule.mem_iInf _).1 hz i).imp fun y hy ↦ hy.trans (by simp))
    (fun n x hx ↦ by
      obtain ⟨z, hz, hz'⟩ := hcomplete (n - 1) (fun i ↦ h i x) (fun i ↦ hgr i n x hx) fun i ↦
        (hdiff i x).imp fun y (hy : (emb i).toFun y = h (i + 1) x - h i x) ↦
          ⟨hmem i _ y (hy.symm ▸ sub_mem (hgr _ n x hx) (hgr _ n x hx)), hy.symm⟩
      exact ⟨z, hz, (Submodule.mem_iInf _).2 fun i ↦ (hz' i).imp fun y hy ↦ hy.2.symm⟩)
  have hh' (i : ℕ) (x : N.M) : ∃ y, (emb i).toFun y = H x - h i x :=
    (Submodule.mem_iInf _).1 (hh x) i
  refine ⟨{ toLinearMap := H, map_grading := hH, homotopy_eq := fun x ↦
    sub_eq_zero.1 (hsep _ fun i ↦ ?_) }⟩
  obtain ⟨y, hy⟩ := hf i x
  obtain ⟨w, hw⟩ := hh' i x
  obtain ⟨w', hw'⟩ := hh' i (N.d x)
  refine ⟨y - ((F i).d w + w'), ?_⟩
  rw [map_sub, map_add, Hom.toFun_d_apply, hy, hw, hw', Hom.hom_zero_toFun, LinearMap.zero_apply,
    sub_zero, map_sub]
  abel

end Filtration

end DifferentialGradedModule
