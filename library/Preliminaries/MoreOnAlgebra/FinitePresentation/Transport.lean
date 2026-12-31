/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/FinitePresentation/Transport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Relative

/-!
# Transport of finite presentation

## Main results

* `Module.finitePresentation_of_compHom_comp`: descent along a surjective ring map.
* `Module.FinitePresentation.of_ringEquiv`: transport along a ring isomorphism and a semilinear
  isomorphism.
* `Module.FinitePresentation.compHom_ringEquiv`, `Module.Finite.compHom_of_surjective`: restriction
  of scalars.
* `Module.finitePresentation_iff_of_finite_of_finitePresentation`: finite presentation over the
  source and the target of a finite, finitely presented ring map agree.

## References

* [Stacks Project, Tag 0564](https://stacks.math.columbia.edu/tag/0564)
-/

@[expose] public section

open scoped TensorProduct

universe u

/-- If `p : S → T` is surjective and the `U`-module `N` is finitely presented over `S` via `g ∘ p`,
then it is finitely presented over `T` via `g : T → U`. -/
theorem Module.finitePresentation_of_compHom_comp {S T U N : Type*} [CommRing S] [CommRing T]
    [CommRing U] [AddCommGroup N] [Module U N] (g : T →+* U) (p : S →+* T)
    (hp : Function.Surjective p)
    (h : @Module.FinitePresentation S N _ _ (Module.compHom N (g.comp p))) :
    @Module.FinitePresentation T N _ _ (Module.compHom N g) := by
  let _ : Module T N := Module.compHom N g
  exact Module.finitePresentation_of_compHom p hp h

/-- Spanning transfers along a surjective ring map when the actions agree through it. -/
private theorem span_eq_top_of_smul_eq {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
    [Module A N] [Module B N] (f : A →+* B) (hf : Function.Surjective f)
    (hsmul : ∀ (a : A) (n : N), a • n = f a • n) {T : Set N} (h : Submodule.span B T = ⊤) :
    Submodule.span A T = ⊤ := by
  refine eq_top_iff.2 fun n _ ↦ ?_
  have hn : n ∈ Submodule.span B T := h ▸ Submodule.mem_top
  clear ‹n ∈ ⊤›
  induction hn using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul b x _ hx =>
    obtain ⟨a, rfl⟩ := hf b
    exact hsmul a x ▸ Submodule.smul_mem _ a hx

/-- The relations of a finite family transport along a ring isomorphism when the actions agree
through it. -/
private theorem fg_ker_linearCombination_of_smul_eq {A B N : Type*} [Ring A] [Ring B]
    [AddCommGroup N] [Module A N] [Module B N] (e : A ≃+* B)
    (hsmul : ∀ (a : A) (n : N), a • n = e a • n) {s : Set N}
    (hker : (LinearMap.ker (Finsupp.linearCombination A (Subtype.val : s → N))).FG) :
    (LinearMap.ker (Finsupp.linearCombination B (Subtype.val : s → N))).FG := by
  let σ := (e : A →+* B)
  let ip1 : RingHomInvPair σ (e.symm : B →+* A) := RingHomInvPair.of_ringEquiv e
  let ip2 : RingHomInvPair (e.symm : B →+* A) σ := RingHomInvPair.of_ringEquiv e.symm
  have : RingHomSurjective σ := ⟨e.surjective⟩
  let emE : A ≃ₛₗ[σ] B := { (σ : A →+* B).toSemilinearMap with
    invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv }
  let FE : (s →₀ A) ≃ₛₗ[σ] (s →₀ B) := Finsupp.mapRange.linearEquiv emE
  have hcomm : ∀ c : (s →₀ A),
      Finsupp.linearCombination B (Subtype.val : s → N) (FE c) =
        Finsupp.linearCombination A (Subtype.val : s → N) c := by
    intro c
    simp only [FE, Finsupp.mapRange.linearEquiv_apply, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_mapRange_index (by simp)]
    exact Finsupp.sum_congr fun i _ ↦ (hsmul _ _).symm
  have hmapeq : Submodule.map (FE : (s →₀ A) →ₛₗ[σ] (s →₀ B))
        (LinearMap.ker (Finsupp.linearCombination A (Subtype.val : s → N))) =
      LinearMap.ker (Finsupp.linearCombination B (Subtype.val : s → N)) := by
    apply le_antisymm
    · rintro _ ⟨c, hc, rfl⟩
      simp only [LinearMap.mem_ker, LinearEquiv.coe_coe] at hc ⊢
      rwa [hcomm]
    · intro y hy
      refine ⟨FE.symm y, ?_, by simp⟩
      rwa [SetLike.mem_coe, LinearMap.mem_ker, ← hcomm, FE.apply_symm_apply]
  rw [← hmapeq]
  exact Submodule.FG.map (FE : (s →₀ A) →ₛₗ[σ] (s →₀ B)) hker

/-- Let `e : S ≃+* S'` be a ring isomorphism and `φ : N ≃+ N'` additive with
`φ (s • x) = e s • φ x`. If `N` is finitely presented over `S`, then `N'` is finitely presented over
`S'`. -/
theorem Module.FinitePresentation.of_ringEquiv
    (S S' : Type*) [CommRing S] [CommRing S'] (e : S ≃+* S')
    (N : Type*) [AddCommGroup N] [Module S N]
    (N' : Type*) [AddCommGroup N'] [Module S' N']
    (φ : N ≃+ N') (hφ : ∀ (s : S) (x : N), φ (s • x) = e s • φ x)
    (h : Module.FinitePresentation S N) :
    Module.FinitePresentation S' N' := by
  let mS : Module S N' := Module.compHom N' (e : S →+* S')
  have hFP_S : Module.FinitePresentation S N' :=
    .of_equiv (M := N) { φ with map_smul' := hφ }
  obtain ⟨s, hspan, hker⟩ := hFP_S.out
  refine ⟨s, span_eq_top_of_smul_eq (e.symm : S' →+* S) e.symm.surjective
    (fun a n ↦ ?_) hspan, fg_ker_linearCombination_of_smul_eq e (fun _ _ ↦ rfl) hker⟩
  change a • n = e (e.symm a) • n
  rw [e.apply_symm_apply]

/-- A finitely presented `T`-module is finitely presented over `S` via a ring isomorphism
`e : S ≃+* T`. -/
theorem Module.FinitePresentation.compHom_ringEquiv {S T X : Type*} [CommRing S] [CommRing T]
    [AddCommGroup X] [Module T X] (e : S ≃+* T) [Module.FinitePresentation T X] :
    @Module.FinitePresentation S X _ _ (Module.compHom X (e : S →+* T)) :=
  @Module.FinitePresentation.of_ringEquiv T S _ _ e.symm X _ _ X _
    (Module.compHom X (e : S →+* T)) (AddEquiv.refl X)
    (fun t x ↦ by
      change (t • x : X) = e (e.symm t) • x
      rw [e.apply_symm_apply])
    inferInstance

/-- A finite module stays finite when the scalars are restricted along a surjective ring map. -/
theorem Module.Finite.compHom_of_surjective {S S' M : Type*} [CommRing S] [CommRing S']
    [AddCommGroup M]
    (β : S' →+* S) (hβ : Function.Surjective β) [Module S M]
    [hfin : Module.Finite S M] :
    @Module.Finite S' M _ _ (Module.compHom M β) := by
  let _ : Module S' M := Module.compHom M β
  obtain ⟨T, hT⟩ := hfin.fg_top
  exact ⟨T, span_eq_top_of_smul_eq β hβ (fun _ _ ↦ rfl) hT⟩

/-- Let `Q` be a `P`-algebra that is finite and of finite presentation.  A `Q`-module is finitely
presented over `P` if and only if it is finitely presented over `Q` [Stacks, Tag 0564]. See also
[EGA, IV 1.4.7]. -/
theorem Module.finitePresentation_iff_of_finite_of_finitePresentation
    (P Q : Type*) [CommRing P] [CommRing Q] [Algebra P Q]
    (M : Type*) [AddCommGroup M] [Module P M] [Module Q M] [IsScalarTower P Q M]
    (hfin : Module.Finite P Q) (hfp : Algebra.FinitePresentation P Q) :
    Module.FinitePresentation P M ↔ Module.FinitePresentation Q M := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Module.Finite Q M := Module.Finite.of_restrictScalars_finite P Q M
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Q) (M := M)
    set l : (Fin n → Q) →ₗ[Q] M := Fintype.linearCombination Q s with hl
    have hsurj : Function.Surjective l := by
      rw [← LinearMap.range_eq_top, hl, Fintype.range_linearCombination, hs]
    have hker : (l.ker.restrictScalars P).FG :=
      Module.FinitePresentation.fg_ker (l.restrictScalars P) hsurj
    exact Module.finitePresentation_of_free_of_surjective l hsurj (hker.of_restrictScalars P)
  · have : Module.FinitePresentation P Q :=
      (Module.FinitePresentation.iff_finitePresentation_of_finite P Q).mpr hfp
    exact Module.FinitePresentation.trans P M Q
