/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/Lazard.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.Flat.DirectLimit
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Lazard's theorem

A flat module is a directed colimit of finite free modules. The colimit system is indexed by a
finite set `J ⊆ M × ℕ` and a finitely generated submodule `N` of `R^J` that maps to zero in `M`.

## Main definitions

* `LazIdx`: the index set of pairs `(J, N)`.
* `LazIdx.sub`: the submodule `N` of `R^J`.
* `LazIdx.Comp`: the module `R^J ⧸ N`.
* `LazIdx.inc`: the inclusion `R^J → R^{J'}` for `J ⊆ J'`.
* `LazIdx.transition`: the transition map `R^J ⧸ N → R^{J'} ⧸ N'`.
* `LazIdx.supportedToM`: the map `R^J → M`.
* `LazIdx.toM`: the map `R^J ⧸ N → M`.

## Main results

* `flat_iff_directLimit_free_finite`: a module is flat if and only if it is a directed colimit of
  finite free modules.

## References

* [Stacks Project, Tag 058G](https://stacks.math.columbia.edu/tag/058G)
-/

@[expose] public section

universe u

/-! ### The directed system -/

open Module in
/-- The colimit of a directed system over a cofinal sub-preorder `{i // P i}` is `R`-linearly
isomorphic to the colimit over the whole index. -/
theorem Module.DirectLimit.nonempty_linearEquiv_of_cofinal {R : Type u} [CommRing R] {ι : Type u}
    [Preorder ι]
    [IsDirected ι (· ≤ ·)] [Nonempty ι] [DecidableEq ι] {G : ι → Type u}
    [(i : ι) → AddCommGroup (G i)] [(i : ι) → Module R (G i)]
    {f : (i j : ι) → i ≤ j → G i →ₗ[R] G j} [DirectedSystem G (fun i j h ↦ f i j h)]
    (P : ι → Prop) [DecidableEq {i : ι // P i}]
    [IsDirected {i : ι // P i} (· ≤ ·)] [Nonempty {i : ι // P i}]
    (hcof : ∀ i : ι, ∃ j : ι, P j ∧ i ≤ j) :
    Nonempty
      (Module.DirectLimit (ι := {i : ι // P i})
        (fun i ↦ G i.1) (fun i j h ↦ f i.1 j.1 h) ≃ₗ[R]
       Module.DirectLimit G f) := by
  set Gsub : {i : ι // P i} → Type u := fun i ↦ G i.val with hGsub
  set fsub : (i j : {i : ι // P i}) → i ≤ j → Gsub i →ₗ[R] Gsub j :=
    fun i j h ↦ f i.val j.val h with hfsub
  -- Forward map
  let Φ : Module.DirectLimit Gsub fsub →ₗ[R] Module.DirectLimit G f :=
    Module.DirectLimit.lift R {i : ι // P i} Gsub fsub
      (fun i ↦ Module.DirectLimit.of R ι G f i.val)
      (fun i j hij x ↦ Module.DirectLimit.of_f)
  refine ⟨LinearEquiv.ofBijective Φ ⟨?_, ?_⟩⟩
  · -- injective
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨c, v, rfl⟩ := Module.DirectLimit.exists_of z
    rw [Module.DirectLimit.lift_of] at hz
    obtain ⟨d, hcd, hfv⟩ := Module.DirectLimit.of.zero_exact hz
    -- hfv : f c.1 d hcd v = 0
    obtain ⟨c', hc'P, hdc'⟩ := hcof d
    have hcc' : c ≤ (⟨c', hc'P⟩ : {i : ι // P i}) := hcd.trans hdc'
    have hkey : fsub c ⟨c', hc'P⟩ hcc' v = 0 := by
      change f c.val c' hcc' v = 0
      rw [← DirectedSystem.map_map (F := G) (f := fun i j h ↦ f i j h) hcd hdc' v, hfv,
        map_zero]
    rw [← Module.DirectLimit.of_f (hij := hcc'), hkey, map_zero]
  · -- surjective
    intro z
    obtain ⟨i, v, rfl⟩ := Module.DirectLimit.exists_of z
    obtain ⟨j, hjP, hij⟩ := hcof i
    refine ⟨Module.DirectLimit.of R {i : ι // P i} Gsub fsub ⟨j, hjP⟩ (f i j hij v), ?_⟩
    rw [Module.DirectLimit.lift_of]
    exact Module.DirectLimit.of_f

/-! ### The concrete `(J,N)` system -/

section LazardSystem

open Module

/-- A pair of a finite set `J ⊆ M × ℕ` and a finitely generated submodule `N` of `R^J` that maps to
zero in `M`, where `(m, n)` maps to `m`. -/
structure LazIdx (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] where
  /-- The finite set of indices `J ⊆ M × ℕ`. -/
  J : Finset (M × ℕ)
  /-- The submodule `N` of relations, a finitely generated submodule of `ker π` supported on
  `J`. -/
  N : Submodule R ((M × ℕ) →₀ R)
  hNfg : N.FG
  hNK : N ≤ LinearMap.ker (Finsupp.linearCombination R (Prod.fst : M × ℕ → M))
  hNJ : N ≤ Finsupp.supported R R (↑J : Set (M × ℕ))

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- Order: `(J,N) ≤ (J',N')` if and only if `J ⊆ J'` and `N ≤ N'` (as submodules of the fixed
ambient `(M × ℕ) →₀ R`). -/
instance : Preorder (LazIdx R M) where
  le σ τ := σ.J ⊆ τ.J ∧ σ.N ≤ τ.N
  le_refl σ := ⟨subset_refl _, le_refl _⟩
  le_trans σ τ ρ h1 h2 := ⟨subset_trans h1.1 h2.1, le_trans h1.2 h2.2⟩

/-- The submodule `N` viewed inside the supported subspace `R^J`. -/
noncomputable def LazIdx.sub (σ : LazIdx R M) :
    Submodule R (Finsupp.supported R R (↑σ.J : Set (M × ℕ))) :=
  σ.N.comap (Finsupp.supported R R (↑σ.J : Set (M × ℕ))).subtype

/-- An element `v` of `R^J` lies in `LazIdx.sub σ` if and only if its image in `(M × ℕ) →₀ R` lies
in `N`. -/
@[simp]
theorem LazIdx.mem_sub {σ : LazIdx R M} {v : Finsupp.supported R R (↑σ.J : Set (M × ℕ))} :
    v ∈ LazIdx.sub σ ↔ (v : (M × ℕ) →₀ R) ∈ σ.N :=
  Iff.rfl

/-- The component module `R^J / N`. -/
noncomputable abbrev LazIdx.Comp (σ : LazIdx R M) : Type u :=
  (Finsupp.supported R R (↑σ.J : Set (M × ℕ))) ⧸ LazIdx.sub σ

/-- Canonical inclusion `R^J ↪ R^{J'}` of supported subspaces for `J ⊆ J'`. -/
noncomputable def LazIdx.inc {σ τ : LazIdx R M} (h : σ ≤ τ) :
    Finsupp.supported R R (↑σ.J : Set (M × ℕ)) →ₗ[R]
      Finsupp.supported R R (↑τ.J : Set (M × ℕ)) :=
  Submodule.inclusion (Finsupp.supported_mono (by exact_mod_cast h.1))

/-- The inclusion `LazIdx.inc h` carries `LazIdx.sub σ` into `LazIdx.sub τ`. -/
theorem LazIdx.inc_mem_sub {σ τ : LazIdx R M} (h : σ ≤ τ)
    (v : Finsupp.supported R R (↑σ.J : Set (M × ℕ))) (hv : v ∈ LazIdx.sub σ) :
    LazIdx.inc h v ∈ LazIdx.sub τ :=
  h.2 hv

/-- Transition map `R^J/N → R^{J'}/N'`, the canonical inclusion followed by the quotient
projection. -/
noncomputable def LazIdx.transition {σ τ : LazIdx R M} (h : σ ≤ τ) :
    LazIdx.Comp σ →ₗ[R] LazIdx.Comp τ :=
  (LazIdx.sub σ).mapQ (LazIdx.sub τ) (LazIdx.inc h) (LazIdx.inc_mem_sub h)

/-- The transition map sends the class of `v` to the class of its inclusion `LazIdx.inc h v`. -/
@[simp]
theorem LazIdx.transition_mk {σ τ : LazIdx R M} (h : σ ≤ τ)
    (v : Finsupp.supported R R (↑σ.J : Set (M × ℕ))) :
    LazIdx.transition h (Submodule.Quotient.mk v) = Submodule.Quotient.mk (LazIdx.inc h v) :=
  rfl

/-- The canonical map `R^J → M`: restrict `π = linearCombination Prod.fst` to `R^J`. -/
noncomputable def LazIdx.supportedToM (σ : LazIdx R M) :
    (Finsupp.supported R R (↑σ.J : Set (M × ℕ))) →ₗ[R] M :=
  (Finsupp.linearCombination R (Prod.fst : M × ℕ → M)).comp
    (Finsupp.supported R R (↑σ.J : Set (M × ℕ))).subtype

/-- `LazIdx.sub σ ≤ ker` of the restricted `π`, so `π` descends to `R^J/N → M`. -/
theorem LazIdx.sub_le_ker_supportedToM (σ : LazIdx R M) :
    LazIdx.sub σ ≤ LinearMap.ker (LazIdx.supportedToM σ) :=
  fun _ hv ↦ σ.hNK hv

/-- The canonical map `R^J/N → M` induced by `π`. -/
noncomputable def LazIdx.toM (σ : LazIdx R M) : LazIdx.Comp σ →ₗ[R] M :=
  (LazIdx.sub σ).liftQ (LazIdx.supportedToM σ) (LazIdx.sub_le_ker_supportedToM σ)

/-- The map `LazIdx.toM σ` sends the class of `v` to `∑ v (m, n) • m`, the image of `v` under
`π = linearCombination Prod.fst`. -/
@[simp]
theorem LazIdx.toM_mk (σ : LazIdx R M) (v : Finsupp.supported R R (↑σ.J : Set (M × ℕ))) :
    LazIdx.toM σ (Submodule.Quotient.mk v) =
      Finsupp.linearCombination R Prod.fst (v : (M × ℕ) →₀ R) :=
  rfl

/-- The index type is nonempty, witnessed by `(∅, ⊥)`. -/
instance : Nonempty (LazIdx R M) := ⟨⟨∅, ⊥, Submodule.fg_bot, bot_le, bot_le⟩⟩

/-- Decidable equality on `LazIdx R M`, given classically. -/
noncomputable instance lazDecEq : DecidableEq (LazIdx R M) := Classical.decEq _

/-- The transition maps `LazIdx.transition` form a directed system. -/
instance lazDirectedSystem :
    DirectedSystem (fun σ : LazIdx R M ↦ LazIdx.Comp σ) (fun _ _ h ↦ LazIdx.transition h) where
  map_self := by
    intro σ x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  map_map := by
    intro k j i hij hjk x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- `LazIdx R M` is directed: `(J₁ ∪ J₂, N₁ ⊔ N₂)` dominates `(J₁,N₁)` and `(J₂,N₂)`. -/
instance LazIdx.instIsDirected : IsDirected (LazIdx R M) (· ≤ ·) := by
  classical
  refine ⟨fun σ τ ↦ ?_⟩
  refine ⟨⟨σ.J ∪ τ.J, σ.N ⊔ τ.N, σ.hNfg.sup τ.hNfg, sup_le σ.hNK τ.hNK,
      sup_le (le_trans σ.hNJ (Finsupp.supported_mono ?_))
        (le_trans τ.hNJ (Finsupp.supported_mono ?_))⟩,
    ⟨Finset.subset_union_left, le_sup_left⟩, ⟨Finset.subset_union_right, le_sup_right⟩⟩
  · rw [Finset.coe_union]; exact Set.subset_union_left
  · rw [Finset.coe_union]; exact Set.subset_union_right

/-- Each component `R^J/N` is finitely presented. -/
instance LazIdx.finitePresentation_comp (σ : LazIdx R M) :
    Module.FinitePresentation R (LazIdx.Comp σ) := by
  set sup := Finsupp.supported R R (↑σ.J : Set (M × ℕ))
  have : Module.Free R sup :=
    Module.Free.of_equiv (Finsupp.supportedEquivFinsupp (↑σ.J : Set (M × ℕ))).symm
  have : Module.Finite R sup :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp (↑σ.J : Set (M × ℕ))).symm
  have hfg : (LazIdx.sub σ).FG := by
    have key := Submodule.comapSubtypeEquivOfLe σ.hNJ
    have : Module.Finite R σ.N := Module.Finite.iff_fg.mpr σ.hNfg
    have : Module.Finite R (LazIdx.sub σ) := by
      rw [LazIdx.sub]; exact Module.Finite.equiv key.symm
    exact Module.Finite.iff_fg.mp inferInstance
  change Module.FinitePresentation R (sup ⧸ LazIdx.sub σ)
  refine Module.finitePresentation_of_free_of_surjective (LazIdx.sub σ).mkQ
    (Submodule.mkQ_surjective _) ?_
  rw [Submodule.ker_mkQ]
  exact hfg

/-- An element of `R^J ⧸ N` that maps to zero in `M` becomes zero at a later index. -/
theorem LazIdx.exists_transition_eq_zero (σ : LazIdx R M) (x : LazIdx.Comp σ)
    (hx : LazIdx.toM σ x = 0) : ∃ (τ : LazIdx R M) (h : σ ≤ τ), LazIdx.transition h x = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨⟨σ.J, σ.N ⊔ Submodule.span R {(v : (M × ℕ) →₀ R)},
    σ.hNfg.sup (Submodule.fg_span_singleton _),
    sup_le σ.hNK ((Submodule.span_singleton_le_iff_mem _ _).mpr hx),
    sup_le σ.hNJ ((Submodule.span_singleton_le_iff_mem _ _).mpr v.property)⟩,
    ⟨subset_refl _, le_sup_left⟩, ?_⟩
  rw [LazIdx.transition_mk, Submodule.Quotient.mk_eq_zero, LazIdx.mem_sub]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

/-- The colimit of the `(J,N)` system is `M`, for any module `M`. -/
theorem LazIdx.nonempty_directLimit_linearEquiv :
    Nonempty (Module.DirectLimit (fun σ : LazIdx R M ↦ LazIdx.Comp σ)
      (fun _ _ h ↦ LazIdx.transition h) ≃ₗ[R] M) := by
  have h (σ τ : LazIdx R M) (h : σ ≤ τ) (x : LazIdx.Comp σ) :
      LazIdx.toM τ (LazIdx.transition h x) = LazIdx.toM σ x := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact LazIdx.toM_mk τ _
  refine ⟨LinearEquiv.ofBijective (Module.DirectLimit.lift R _ _ _ LazIdx.toM h)
    ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, fun m ↦ ?_⟩⟩
  · obtain ⟨σ, x, rfl⟩ := Module.DirectLimit.exists_of z
    rw [Module.DirectLimit.lift_of] at hz
    obtain ⟨τ, hστ, hx⟩ := σ.exists_transition_eq_zero x hz
    rw [← Module.DirectLimit.of_f (hij := hστ), hx, map_zero]
  · let σ : LazIdx R M := ⟨{(m, 0)}, ⊥, Submodule.fg_bot, bot_le, bot_le⟩
    let v : Finsupp.supported R R (σ.J : Set (M × ℕ)) :=
      ⟨Finsupp.single (m, 0) 1, Finsupp.single_mem_supported R 1 (by simp [σ])⟩
    refine ⟨Module.DirectLimit.of R _ _ _ σ (Submodule.Quotient.mk v), ?_⟩
    rw [Module.DirectLimit.lift_of, LazIdx.toM_mk, Finsupp.linearCombination_single, one_smul]

/-- Two linear maps that agree on `e_z` for `z ∈ s` agree on `R^s`. -/
private theorem eq_of_mem_supported {α P : Type*} [AddCommGroup P] [Module R P] {s : Set α}
    {F G : (α →₀ R) →ₗ[R] P} (h : ∀ z ∈ s, F (Finsupp.single z 1) = G (Finsupp.single z 1))
    {v : α →₀ R} (hv : v ∈ Finsupp.supported R R s) : F v = G v := by
  rw [Finsupp.supported_eq_span_single] at hv
  exact LinearMap.eqOn_span (Set.forall_mem_image.mpr h) hv

omit [AddCommGroup M] in
/-- For a finite set `J ⊆ M × ℕ` there are elements `(m t, n t)` outside `J`, so that a function on
`J` has an extension with prescribed values at them. -/
private theorem exists_extension_eq_single {V : Type*} (J : Finset (M × ℕ)) (g : M × ℕ → V) {k : ℕ}
    (m : Fin k → M) (v : Fin k → V) [Zero V] :
    ∃ (c : Fin k → M × ℕ) (w : M × ℕ → V), (∀ t, (c t).1 = m t) ∧ (∀ z ∈ J, w z = g z) ∧
      ∀ t, w (c t) = v t := by
  classical
  let n := J.sup (·.2) + 1
  have hn (t : Fin k) : (m t, n + t) ∉ J := fun h ↦ by
    have := Finset.le_sup (f := (·.2)) h
    lia
  refine ⟨fun t ↦ (m t, n + t), fun z ↦ if z ∈ J then g z else
    if h : z.2 - n < k then v ⟨z.2 - n, h⟩ else 0, fun _ ↦ rfl, fun z hz ↦ ite_eq_left hz,
    fun t ↦ ?_⟩
  simp [hn t]

/-- Let `R^J ⧸ N → M` factor as `y ∘ a` through `R^k`. For some `J' ⊇ J`, the map `R^J → R^k`
extends to a surjection `A : R^J' → R^k` such that `R^J' → M` is `y ∘ A`. -/
private theorem LazIdx.exists_extension (σ : LazIdx R M) {k : ℕ}
    (a : LazIdx.Comp σ →ₗ[R] Fin k →₀ R) (y : (Fin k →₀ R) →ₗ[R] M) (hya : LazIdx.toM σ = y ∘ₗ a) :
    ∃ (J' : Finset (M × ℕ)) (A : ((M × ℕ) →₀ R) →ₗ[R] Fin k →₀ R), σ.J ⊆ J' ∧
      (∀ v : Finsupp.supported R R (σ.J : Set (M × ℕ)), A v = a (Submodule.Quotient.mk v)) ∧
      (∀ v ∈ Finsupp.supported R R (J' : Set (M × ℕ)),
        Finsupp.linearCombination R Prod.fst v = y (A v)) ∧
      Function.Surjective (A ∘ₗ (Finsupp.supported R R (J' : Set (M × ℕ))).subtype) := by
  classical
  let a' := a ∘ₗ (LazIdx.sub σ).mkQ ∘ₗ Finsupp.restrictDom R R (σ.J : Set (M × ℕ))
  -- the new indices have the values of `y` as first coordinates
  obtain ⟨c, w, hc, hw, hwc⟩ := exists_extension_eq_single σ.J (fun z ↦ a' (Finsupp.single z 1))
    (fun t ↦ y (Finsupp.single t 1)) fun t ↦ Finsupp.single t 1
  let A := Finsupp.linearCombination R w
  have hA (z : M × ℕ) : A (Finsupp.single z 1) = w z := by simp [A]
  refine ⟨σ.J ∪ Finset.univ.image c, A, Finset.subset_union_left, fun v ↦ ?_, fun v hv ↦ ?_,
    fun x ↦ ⟨⟨x.mapDomain c, ?_⟩, ?_⟩⟩
  · exact (eq_of_mem_supported (G := a') (fun z hz ↦ (hA z).trans (hw z hz)) v.2).trans <|
      congrArg (a ∘ₗ (LazIdx.sub σ).mkQ)
        (LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (M := R) (R := R) _) v)
  · refine eq_of_mem_supported (G := y ∘ₗ A) (fun z hz ↦ ?_) hv
    rw [LinearMap.comp_apply, hA, Finsupp.linearCombination_single, one_smul]
    rcases Finset.mem_union.mp hz with h | h
    · rw [hw _ h, ← LinearMap.comp_apply, ← LinearMap.comp_assoc, ← hya, LinearMap.comp_apply,
        LinearMap.comp_apply, Submodule.mkQ_apply, LazIdx.toM_mk, Finsupp.restrictDom_apply,
        Finsupp.filter_single_of_pos (· ∈ (σ.J : Set (M × ℕ))) h,
        Finsupp.linearCombination_single, one_smul]
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp h
      rw [hwc, hc]
  · exact (Finset.coe_subset.mpr Finsupp.mapDomain_support).trans (Finset.coe_subset.mpr
      ((Finset.image_subset_image (Finset.subset_univ _)).trans Finset.subset_union_right))
  · have h : A ∘ₗ Finsupp.lmapDomain R R c = LinearMap.id :=
      Finsupp.basisSingleOne.ext fun t ↦ by simp [hA, hwc]
    exact LinearMap.congr_fun h x

/-- Let `A : R^J → R^k` be a surjection whose kernel maps to zero in `M`. Then `(J, Ker A)` is an
index whose component is free. -/
private theorem LazIdx.exists_eq_ker {J : Finset (M × ℕ)} {k : ℕ}
    (A : Finsupp.supported R R (J : Set (M × ℕ)) →ₗ[R] Fin k →₀ R) (hA : Function.Surjective A)
    (hK : ∀ v, A v = 0 → Finsupp.linearCombination R Prod.fst (v : (M × ℕ) →₀ R) = 0) :
    ∃ τ : LazIdx R M, τ.J = J ∧ τ.N = (LinearMap.ker A).map (Submodule.subtype _) ∧
      Module.Free R (LazIdx.Comp τ) := by
  have e := Finsupp.supportedEquivFinsupp (M := R) (R := R) (J : Set (M × ℕ))
  have := Module.Free.of_equiv e.symm
  have := Module.Finite.equiv e.symm
  let τ : LazIdx R M := ⟨J, (LinearMap.ker A).map (Submodule.subtype _),
    (Module.FinitePresentation.fg_ker A hA).map _, Submodule.map_le_iff_le_comap.mpr hK,
    Submodule.map_subtype_le _ _⟩
  have hτ : LazIdx.sub τ = LinearMap.ker A :=
    Submodule.comap_map_eq_of_injective (Submodule.injective_subtype _) _
  exact ⟨τ, rfl, rfl, .of_equiv ((Submodule.quotEquivOfEq _ _ hτ).trans
    (A.quotKerEquivOfSurjective hA)).symm⟩

/-- For flat `M`, every index of the `(J,N)` system lies below one whose component is free
and finite. -/
theorem LazIdx.exists_free_finite_le [Module.Flat R M] (σ : LazIdx R M) :
    ∃ τ : LazIdx R M,
      (Module.Free R (LazIdx.Comp τ) ∧ Module.Finite R (LazIdx.Comp τ)) ∧ σ ≤ τ := by
  obtain ⟨k, a, y, hya⟩ :=
    Module.Flat.exists_factorization_of_finitePresentation (M := M) (LazIdx.toM σ)
  obtain ⟨J', A, hJ, hAσ, hAy, hA⟩ := σ.exists_extension a y hya
  -- the relations are the kernel of `R^J' → R^k`
  have hK (v : Finsupp.supported R R (J' : Set (M × ℕ))) (hv : A v = 0) :
      Finsupp.linearCombination R Prod.fst (v : (M × ℕ) →₀ R) = 0 := by
    rw [hAy v v.2, hv, map_zero]
  have h := LazIdx.exists_eq_ker (J := J') (A ∘ₗ Submodule.subtype _) hA
  obtain ⟨τ, rfl, hτ, hfree⟩ := h fun v hv ↦ hK v hv
  refine ⟨τ, ⟨hfree, inferInstance⟩, hJ, fun v hv ↦ ?_⟩
  have h : A v = 0 := by
    let v' : Finsupp.supported R R (σ.J : Set (M × ℕ)) := ⟨v, σ.hNJ hv⟩
    have hv' : v' ∈ LazIdx.sub σ := LazIdx.mem_sub.mpr hv
    exact (hAσ v').trans
      ((congrArg a ((Submodule.Quotient.mk_eq_zero _).mpr hv')).trans (map_zero a))
  rw [hτ]
  exact ⟨⟨v, Finsupp.supported_mono (Finset.coe_subset.mpr hJ) (σ.hNJ hv)⟩, h, rfl⟩

end LazardSystem

open Module in
/-- A flat module is the colimit of a directed system of modules of finite presentation in which the
finite free ones are cofinal. -/
theorem flat_exists_finitePresentation_system_free_cofinal {R : Type u} [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Flat R M] :
    ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (_ : DecidableEq ι) (G : ι → Type u) (_ : (i : ι) → AddCommGroup (G i))
      (_ : (i : ι) → Module R (G i)) (f : (i j : ι) → i ≤ j → G i →ₗ[R] G j)
      (_ : DirectedSystem G fun i j h ↦ f i j h),
      (∀ i, Module.FinitePresentation R (G i)) ∧
      (∀ i : ι, ∃ j : ι, (Module.Free R (G j) ∧ Module.Finite R (G j)) ∧ i ≤ j) ∧
        Nonempty (Module.DirectLimit G f ≃ₗ[R] M) :=
  ⟨LazIdx R M, inferInstance, inferInstance, inferInstance, lazDecEq, LazIdx.Comp,
    inferInstance, inferInstance, fun _ _ h ↦ LazIdx.transition h, lazDirectedSystem,
    inferInstance, LazIdx.exists_free_finite_le, LazIdx.nonempty_directLimit_linearEquiv⟩

open Module in
/-- If `M` is flat, then `M` is the colimit of a directed system of free finite `R`-modules. See
also [SGA, 3 VIIA 4.2.1], [SGA, 4 V 8.2.12], [SGA, 4 XVII 5.5.1.2], [SGA, 4 XVII 5.5.6.3]. -/
@[sga "4 XVII 5.5.1.1" "commutative rings"]
theorem flat_exists_directLimit_free_finite {R : Type u} [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] [Module.Flat R M] :
    ∃ (ι' : Type u) (_ : Preorder ι') (_ : IsDirected ι' (· ≤ ·)) (_ : Nonempty ι')
      (_ : DecidableEq ι') (G' : ι' → Type u) (_ : (i : ι') → AddCommGroup (G' i))
      (_ : (i : ι') → Module R (G' i)) (f' : (i j : ι') → i ≤ j → G' i →ₗ[R] G' j)
      (_ : DirectedSystem G' fun i j h ↦ f' i j h),
      (∀ i, Module.Free R (G' i)) ∧ (∀ i, Module.Finite R (G' i)) ∧
        Nonempty (Module.DirectLimit G' f' ≃ₗ[R] M) := by
  obtain ⟨ι, hpre, hdir, hne, hdec, G, hag, hmod, f, hds, -, hcof, ⟨e⟩⟩ :=
    flat_exists_finitePresentation_system_free_cofinal (R := R) M
  set P : ι → Prop := fun i ↦ Module.Free R (G i) ∧ Module.Finite R (G i)
  have : DecidableEq {i : ι // P i} := Classical.decEq _
  have : Nonempty {i : ι // P i} := by
    obtain ⟨j, hj, _⟩ := hcof (Classical.arbitrary ι)
    exact ⟨⟨j, hj⟩⟩
  have hdir2 : IsDirected {i : ι // P i} (· ≤ ·) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a.val b.val
    obtain ⟨d, hd, hcd⟩ := hcof c
    exact ⟨⟨d, hd⟩, Subtype.coe_le_coe.mp (le_trans hac hcd),
      Subtype.coe_le_coe.mp (le_trans hbc hcd)⟩
  have hdssub : DirectedSystem (fun i : {i : ι // P i} ↦ G i.val)
      (fun i j h ↦ f i.val j.val h) :=
    { map_self := fun {i} x ↦ DirectedSystem.map_self
        (f := fun i j h ↦ (f i j h : G i → G j)) (i := i.val) x
      map_map := fun {i j k} hij hjk x ↦ DirectedSystem.map_map
        (f := fun i j h ↦ (f i j h : G i → G j)) hij hjk x }
  obtain ⟨ecof⟩ := Module.DirectLimit.nonempty_linearEquiv_of_cofinal (G := G) (f := f) P hcof
  exact ⟨{i : ι // P i}, inferInstance, hdir2, inferInstance, inferInstance,
    fun i ↦ G i.val, fun i ↦ hag i.val, fun i ↦ hmod i.val, fun i j h ↦ f i.val j.val h,
    hdssub, fun i ↦ i.2.1, fun i ↦ i.2.2, ⟨ecof.trans e⟩⟩

/-- A module is flat if and only if it is isomorphic to the colimit of a directed system of finite
free modules. See also [EGA, 0 6.1.2], [EGA, 0 6.2.3], [EGA, 0 6.3.4], [SGA, 3 VIIA 4.2.1],
[SGA, 4 V 8.2.12], [SGA, 4 VI 8.6.4], [SGA, 4 XVII 5.5.1.1], [SGA, 4 XVII 5.5.1.2],
[SGA, 4 XVII 5.5.6.3], [SGA, 4 V 1.2]. -/
@[stacks 058G]
theorem flat_iff_directLimit_free_finite {R : Type u} [CommRing R] (M : Type u)
    [AddCommGroup M] [Module R M] :
    Module.Flat R M ↔
      ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
        (_ : DecidableEq ι) (G : ι → Type u) (_ : (i : ι) → AddCommGroup (G i))
        (_ : (i : ι) → Module R (G i)) (f : (i j : ι) → i ≤ j → G i →ₗ[R] G j)
        (_ : DirectedSystem G fun i j h ↦ f i j h),
        (∀ i, Module.Free R (G i)) ∧ (∀ i, Module.Finite R (G i)) ∧
          Nonempty (Module.DirectLimit G f ≃ₗ[R] M) := by
  refine ⟨fun _ ↦ flat_exists_directLimit_free_finite M, ?_⟩
  rintro ⟨ι, _, _, _, _, G, _, _, f, _, hfree, _, ⟨e⟩⟩
  have : Module.Flat R (Module.DirectLimit G f) := Module.Flat.directLimit G f
  exact Module.Flat.of_linearEquiv e.symm
