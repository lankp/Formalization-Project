/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Kaehler/Colimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.RingTheory.Kaehler.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Kähler differentials and directed colimits

Let `(R_i → S_i)` be a directed system of ring maps with colimit `R → S`. Then
`colim_i Ω_{S_i / R_i} ≃ Ω_{S / R}`.

## Main definitions

In the namespace `DCAG.KaehlerDifferential.Colimit`:

* `sqMap`: the map of Kähler differentials of a commutative square of rings.
* `IsCompatible`: the ring maps `R_i → S_i` commute with the transition maps.
* `Rinf`, `Sinf`, `uinf`: the colimit `R → S`.
* `OmegaColim`, `omegaTrans`: the group `colim_i Ω_{S_i / R_i}` and its transition maps.
* `colimitComparison`: the map `colim_i Ω_{S_i / R_i} → Ω_{S / R}`.
* `omegaColimModule`: the `S`-module `colim_i Ω_{S_i / R_i}`.
* `δFun`: the universal derivation `S → colim_i Ω_{S_i / R_i}`.

## Main results

* `colimitComparison_surjective`, `colimitComparison_injective`, `colimitComparison_bijective`: the
  map `colimitComparison` is bijective.

## Implementation notes

The colimit of the differentials is a `Module.DirectLimit` over `ℤ`, since the rings `S_i` differ.

## References

* [Stacks Project, Tag 031G](https://stacks.math.columbia.edu/tag/031G)
-/

@[expose] public section

open scoped TensorProduct

namespace DCAG.KaehlerDifferential.Colimit

/-! ## Differentials and commutative squares -/

/-- The functoriality map of Kähler differentials attached to a commuting square of ring maps, as a
morphism of abelian groups. -/
noncomputable def sqMap (R A T B : Type*) [CommRing R] [CommRing A] [CommRing T]
    [CommRing B] [Algebra R A] [Algebra T B]
    (ψ : R →+* T) (β : A →+* B)
    (h : (algebraMap T B).comp ψ = β.comp (algebraMap R A)) :
    Ω[A⁄R] →ₗ[ℤ] Ω[B⁄T] := by
  letI : Algebra A B := β.toAlgebra
  letI : Algebra R B := ((algebraMap T B).comp ψ).toAlgebra
  letI : Algebra R T := ψ.toAlgebra
  haveI : IsScalarTower R A B := by
    apply IsScalarTower.of_algebraMap_eq; intro x
    change ((algebraMap T B).comp ψ) x = (β.comp (algebraMap R A)) x; rw [h]
  haveI : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq (fun x ↦ rfl)
  haveI : SMulCommClass T A B := by
    constructor; intro t a b
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; ring
  exact (KaehlerDifferential.map R T A B).toAddMonoidHom.toIntLinearMap

/-- `sqMap` sends `d a` to `d (β a)` and is `β`-semilinear. -/
private theorem sqMap_D_and_smul (R A T B : Type*) [CommRing R] [CommRing A] [CommRing T]
    [CommRing B] [Algebra R A] [Algebra T B]
    (ψ : R →+* T) (β : A →+* B)
    (h : (algebraMap T B).comp ψ = β.comp (algebraMap R A)) :
    (∀ a : A, sqMap R A T B ψ β h (KaehlerDifferential.D R A a)
      = KaehlerDifferential.D T B (β a)) ∧
    ∀ (c : A) (x : Ω[A⁄R]), sqMap R A T B ψ β h (c • x) = β c • sqMap R A T B ψ β h x := by
  let : Algebra A B := β.toAlgebra
  let : Algebra R B := ((algebraMap T B).comp ψ).toAlgebra
  let : Algebra R T := ψ.toAlgebra
  have : IsScalarTower R A B := by
    apply IsScalarTower.of_algebraMap_eq; intro x
    change ((algebraMap T B).comp ψ) x = (β.comp (algebraMap R A)) x; rw [h]
  have : IsScalarTower R T B := IsScalarTower.of_algebraMap_eq (fun x ↦ rfl)
  have : SMulCommClass T A B := by
    constructor; intro t a b
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; ring
  refine ⟨fun a ↦ ?_, fun c x ↦ ?_⟩
  · change (KaehlerDifferential.map R T A B) (KaehlerDifferential.D R A a) = _
    rw [KaehlerDifferential.map_D]; rfl
  · change (KaehlerDifferential.map R T A B) (c • x) = β c • (KaehlerDifferential.map R T A B) x
    rw [map_smul]; congr 1

/-- Characterisation of `sqMap` on `d`-generators: `sqMap (d a) = d (β a)`. -/
theorem sqMap_D (R A T B : Type*) [CommRing R] [CommRing A] [CommRing T]
    [CommRing B] [Algebra R A] [Algebra T B]
    (ψ : R →+* T) (β : A →+* B)
    (h : (algebraMap T B).comp ψ = β.comp (algebraMap R A)) (a : A) :
    sqMap R A T B ψ β h (KaehlerDifferential.D R A a)
      = KaehlerDifferential.D T B (β a) :=
  (sqMap_D_and_smul R A T B ψ β h).1 a

/-- Semilinearity of `sqMap`: `sqMap (c • x) = β c • sqMap x`. -/
@[ega "0 20.5.2" "partial"]
theorem sqMap_smul (R A T B : Type*) [CommRing R] [CommRing A] [CommRing T]
    [CommRing B] [Algebra R A] [Algebra T B]
    (ψ : R →+* T) (β : A →+* B)
    (h : (algebraMap T B).comp ψ = β.comp (algebraMap R A)) (c : A) (x : Ω[A⁄R]) :
    sqMap R A T B ψ β h (c • x) = β c • sqMap R A T B ψ β h x :=
  (sqMap_D_and_smul R A T B ψ β h).2 c x

/-- Two semilinear maps on `Ω[A⁄R]` that agree on the differentials `d a` are equal. -/
private theorem eq_of_forall_D {R A B M : Type*} [CommRing R] [CommRing A] [Algebra R A] [Ring B]
    [AddCommGroup M] [Module B M] (σ : A →+* B) {f g : Ω[A⁄R] →ₗ[ℤ] M}
    (hf : ∀ c x, f (c • x) = σ c • f x) (hg : ∀ c x, g (c • x) = σ c • g x)
    (h : ∀ a, f (KaehlerDifferential.D R A a) = g (KaehlerDifferential.D R A a)) (x : Ω[A⁄R]) :
    f x = g x := by
  have hx : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D R A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hx using Submodule.span_induction with
  | mem _ hy => obtain ⟨a, rfl⟩ := hy; exact h a
  | zero => simp
  | add _ _ _ _ hp hq => rw [map_add, map_add, hp, hq]
  | smul c _ _ hp => rw [hf, hg, hp]

/-! ## Set-up: a system of ring maps over a directed set `I`. -/

variable {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I] [DecidableEq I]
variable {R S : I → Type*}
variable [∀ i, CommRing (R i)] [∀ i, CommRing (S i)]
variable [∀ i, Algebra (R i) (S i)]
variable (fR : ∀ ⦃i j⦄, i ≤ j → R i →+* R j) (fS : ∀ ⦃i j⦄, i ≤ j → S i →+* S j)

/-- The commuting squares defining a system of ring maps over `I`:
`u_{i'} ∘ φ^R_{ii'} = φ^S_{ii'} ∘ u_i`, written with `algebraMap` for `u`. -/
def IsCompatible : Prop :=
  ∀ ⦃i j⦄ (h : i ≤ j),
    (fS h).comp (algebraMap (R i) (S i)) = (algebraMap (R j) (S j)).comp (fR h)

/-! ## Colimit rings and the induced ring map `u : R → S`. -/

/-- `R = colim_i R_i`. -/
abbrev Rinf : Type _ := Ring.DirectLimit R (fun _ _ h ↦ (fR h : R _ → R _))

/-- `S = colim_i S_i`. -/
abbrev Sinf : Type _ := Ring.DirectLimit S (fun _ _ h ↦ (fS h : S _ → S _))

/-- The induced ring map `u : colim_i R_i → colim_i S_i`. -/
noncomputable def uinf (hsq : IsCompatible fR fS) : Rinf fR →+* Sinf fS :=
  Ring.DirectLimit.lift R (fun _ _ h ↦ (fR h : R _ → R _)) _
    (fun i ↦ (Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i).comp
      (algebraMap (R i) (S i)))
    (by
      intro i j hij x
      simp only [RingHom.comp_apply]
      have : (fS hij) ((algebraMap (R i) (S i)) x)
          = (algebraMap (R j) (S j)) ((fR hij) x) := by
        have := hsq hij; rw [RingHom.ext_iff] at this; simpa using this x
      rw [← this]
      exact Ring.DirectLimit.of_f hij _)

omit [IsDirectedOrder I] [Nonempty I] [DecidableEq I] in
/-- Computation rule for `uinf`. -/
theorem uinf_of (hsq : IsCompatible fR fS) (i : I) (x : R i) :
    uinf fR fS hsq (Ring.DirectLimit.of R (fun _ _ h ↦ (fR h : R _ → R _)) i x)
      = Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i
          (algebraMap (R i) (S i) x) :=
  Ring.DirectLimit.lift_of _ _ _ _ _

/-- The algebra structure `R = colim R_i → S = colim S_i` induced by `uinf`. -/
@[reducible] noncomputable def alginf (hsq : IsCompatible fR fS) :
    Algebra (Rinf fR) (Sinf fS) :=
  (uinf fR fS hsq).toAlgebra

/-! ## The directed system of differentials and its colimit. -/

/-- The transition map `Ω_{ii'} : Ω[S_i⁄R_i] → Ω[S_{i'}⁄R_{i'}]` for `i ≤ j`, induced by the
commuting square at `i ≤ j`, as a morphism of abelian groups. -/
noncomputable def omegaTrans (hsq : IsCompatible fR fS) (i j : I) (hij : i ≤ j) :
    Ω[S i⁄R i] →ₗ[ℤ] Ω[S j⁄R j] :=
  sqMap (R i) (S i) (R j) (S j) (fR hij) (fS hij) (hsq hij).symm

/-- `colim_i Ω[S_i⁄R_i]`, the colimit of differentials, taken in abelian groups (= `ℤ`-modules). -/
abbrev OmegaColim (hsq : IsCompatible fR fS) : Type _ :=
  Module.DirectLimit (R := ℤ) (ι := I) (fun i ↦ Ω[S i⁄R i]) (omegaTrans fR fS hsq)

omit [IsDirectedOrder I] [Nonempty I] [DecidableEq I] in
/-- `omegaTrans` on `d`-generators. -/
theorem omegaTrans_D (hsq : IsCompatible fR fS) (i j : I) (hij : i ≤ j) (a : S i) :
    omegaTrans fR fS hsq i j hij (KaehlerDifferential.D (R i) (S i) a)
      = KaehlerDifferential.D (R j) (S j) (fS hij a) :=
  sqMap_D _ _ _ _ _ _ _ a

omit [IsDirectedOrder I] [Nonempty I] [DecidableEq I] in
/-- `omegaTrans` semilinearity. -/
theorem omegaTrans_smul (hsq : IsCompatible fR fS) (i j : I) (hij : i ≤ j)
    (c : S i) (x : Ω[S i⁄R i]) :
    omegaTrans fR fS hsq i j hij (c • x) = fS hij c • omegaTrans fR fS hsq i j hij x :=
  sqMap_smul _ _ _ _ _ _ _ c x

/-! ## The comparison map `Θ`. -/

/-- The per-level map `Ω_i : Ω[S_i⁄R_i] → Ω[S⁄R]`, induced by the square comparing level
`i` with the colimit, as a morphism of abelian groups. -/
noncomputable def omegaToColim (hsq : IsCompatible fR fS) (i : I) :
    Ω[S i⁄R i] →ₗ[ℤ] @KaehlerDifferential (Rinf fR) (Sinf fS) _ _ (alginf fR fS hsq) :=
  letI := alginf fR fS hsq
  sqMap (R i) (S i) (Rinf fR) (Sinf fS)
    (Ring.DirectLimit.of R (fun _ _ h ↦ (fR h : R _ → R _)) i)
    (Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i)
    (by
      let := alginf fR fS hsq
      ext x
      simp only [RingHom.comp_apply]
      change uinf fR fS hsq (Ring.DirectLimit.of R (fun _ _ h ↦ (fR h : R _ → R _)) i x)
        = Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i (algebraMap (R i) (S i) x)
      rw [uinf_of])

omit [IsDirectedOrder I] [Nonempty I] [DecidableEq I] in
/-- The map `Ω[S_i⁄R_i] → Ω[S⁄R]` sends `d a` to `d a`. -/
private theorem omegaToColim_D (hsq : IsCompatible fR fS) (i : I) (a : S i) :
    letI := alginf fR fS hsq
    omegaToColim fR fS hsq i (KaehlerDifferential.D (R i) (S i) a) =
      KaehlerDifferential.D (Rinf fR) (Sinf fS) (Ring.DirectLimit.of S (fun _ _ h ↦ fS h) i a) :=
  letI := alginf fR fS hsq
  sqMap_D ..

omit [IsDirectedOrder I] [Nonempty I] [DecidableEq I] in
/-- The map `Ω[S_i⁄R_i] → Ω[S⁄R]` is semilinear. -/
private theorem omegaToColim_smul (hsq : IsCompatible fR fS) (i : I) (c : S i) (x : Ω[S i⁄R i]) :
    letI := alginf fR fS hsq
    omegaToColim fR fS hsq i (c • x) =
      Ring.DirectLimit.of S (fun _ _ h ↦ fS h) i c • omegaToColim fR fS hsq i x :=
  letI := alginf fR fS hsq
  sqMap_smul ..

omit [IsDirectedOrder I] [Nonempty I] [DecidableEq I] in
/-- The maps `Ω[S_i⁄R_i] → Ω[S⁄R]` are compatible with the transition maps. -/
private theorem omegaToColim_omegaTrans (hsq : IsCompatible fR fS) (i j : I) (hij : i ≤ j)
    (x : Ω[S i⁄R i]) :
    omegaToColim fR fS hsq j (omegaTrans fR fS hsq i j hij x) = omegaToColim fR fS hsq i x := by
  let := alginf fR fS hsq
  have h (c : S i) : Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) j (fS hij c) =
      Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i c := Ring.DirectLimit.of_f hij c
  refine eq_of_forall_D (Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i)
    (f := (omegaToColim fR fS hsq j).comp (omegaTrans fR fS hsq i j hij)) (fun c x ↦ ?_)
    (omegaToColim_smul fR fS hsq i) (fun a ↦ ?_) x
  · rw [LinearMap.comp_apply, omegaTrans_smul, omegaToColim_smul, h, LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, omegaTrans_D, omegaToColim_D, omegaToColim_D, h]

/-- The canonical comparison map `Θ : colim_i Ω[S_i⁄R_i] → Ω[S⁄R]`. -/
noncomputable def colimitComparison (hsq : IsCompatible fR fS) :
    OmegaColim fR fS hsq →ₗ[ℤ]
      @KaehlerDifferential (Rinf fR) (Sinf fS) _ _ (alginf fR fS hsq) :=
  Module.DirectLimit.lift (R := ℤ) (ι := I) (fun i ↦ Ω[S i⁄R i]) (omegaTrans fR fS hsq)
    (omegaToColim fR fS hsq) (by exact omegaToColim_omegaTrans fR fS hsq)

/-! ## Cocycle / identity laws for `fS` and `omegaTrans`. -/

section Cocycle
variable (hsq : IsCompatible fR fS)

omit [IsDirectedOrder I] [Nonempty I] [DecidableEq I] in
/-- The transition maps of a directed system compose: `fS hjk ∘ fS hij = fS hik`. -/
theorem fS_trans (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _)))
    {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k) (x : S i) :
    fS hjk (fS hij x) = fS hik x :=
  DirectedSystem.map_map (self := hdirS) hij hjk x

omit [IsDirectedOrder I] [Nonempty I] [DecidableEq I] in
/-- Transitivity (cocycle) law for `omegaTrans`. -/
theorem omegaTrans_trans (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _)))
    {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k)
    (x : Ω[S i⁄R i]) :
    omegaTrans fR fS hsq j k hjk (omegaTrans fR fS hsq i j hij x)
      = omegaTrans fR fS hsq i k hik x := by
  refine eq_of_forall_D (fS hik)
    (f := (omegaTrans fR fS hsq j k hjk).comp (omegaTrans fR fS hsq i j hij)) (fun c x ↦ ?_)
    (omegaTrans_smul fR fS hsq i k hik) (fun a ↦ ?_) x
  · rw [LinearMap.comp_apply, omegaTrans_smul, omegaTrans_smul, fS_trans fS hdirS hij hjk hik,
      LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, omegaTrans_D, omegaTrans_D, omegaTrans_D,
      fS_trans fS hdirS hij hjk hik]

end Cocycle

/-! ## The `Sinf`-module structure on `OmegaColim`. -/

section Action

/-- A chosen common upper bound of `i` and `j`. -/
noncomputable def upperBound (i j : I) : I := (IsDirected.directed (r := (· ≤ ·)) i j).choose
omit [Nonempty I] [DecidableEq I] in
/-- `upperBound i j` is an upper bound of `i`. -/
theorem le_upperBound_left (i j : I) : i ≤ upperBound i j :=
  (IsDirected.directed (r := (· ≤ ·)) i j).choose_spec.left

omit [Nonempty I] [DecidableEq I] in
/-- `upperBound i j` is an upper bound of `j`. -/
theorem le_upperBound_right (i j : I) : j ≤ upperBound i j :=
  (IsDirected.directed (r := (· ≤ ·)) i j).choose_spec.right

variable (hsq : IsCompatible fR fS)

/-- Two elements of a directed colimit of rings come from a common level. -/
private theorem exists_of_common {J : Type*} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    {T : J → Type*} [∀ i, CommRing (T i)] (g : ∀ ⦃i j⦄, i ≤ j → T i →+* T j)
    (s t : Ring.DirectLimit T (fun _ _ h ↦ (g h : T _ → T _))) :
    ∃ (k : J) (a b : T k), s = Ring.DirectLimit.of T (fun _ _ h ↦ (g h : T _ → T _)) k a ∧
      t = Ring.DirectLimit.of T (fun _ _ h ↦ (g h : T _ → T _)) k b := by
  refine s.induction_on fun i a ↦ t.induction_on fun i' b ↦ ?_
  obtain ⟨k, hik, hi'k⟩ := IsDirected.directed (r := (· ≤ ·)) i i'
  exact ⟨k, g hik a, g hi'k b, (Ring.DirectLimit.of_f hik a).symm,
    (Ring.DirectLimit.of_f hi'k b).symm⟩

/-- A family `F i : T i → M` invariant under the transition maps is constant on
representatives of the same element of a directed colimit of rings. -/
private theorem eq_of_of_eq {J : Type*} [Preorder J] [IsDirectedOrder J]
    {T : J → Type*} [∀ i, CommRing (T i)] {g : ∀ ⦃i j⦄, i ≤ j → T i →+* T j}
    (hdir : DirectedSystem T (fun _ _ h ↦ (g h : T _ → T _))) {M : Type*} (F : ∀ i, T i → M)
    (hF : ∀ i i' (h : i ≤ i') (s : T i), F i' (g h s) = F i s) {i i' : J} {s : T i} {s' : T i'}
    (heq : Ring.DirectLimit.of T (fun _ _ h ↦ (g h : T _ → T _)) i s
         = Ring.DirectLimit.of T (fun _ _ h ↦ (g h : T _ → T _)) i' s') :
    F i s = F i' s' := by
  obtain ⟨k, hik, hi'k⟩ := IsDirected.directed (r := (· ≤ ·)) i i'
  have hsub : Ring.DirectLimit.of T (fun _ _ h ↦ (g h : T _ → T _)) k
      (g hik s - g hi'k s') = 0 := by
    rw [map_sub, Ring.DirectLimit.of_f, Ring.DirectLimit.of_f, heq, sub_self]
  obtain ⟨m, hkm, hz⟩ := Ring.DirectLimit.of.zero_exact (f' := fun _ _ h ↦ (g h)) hsub
  have hab : g hkm (g hik s) = g hkm (g hi'k s') := by
    rw [← sub_eq_zero, ← map_sub]; exact hz
  rw [← hF _ _ hik, ← hF _ _ hkm, hab, hF _ _ hkm, hF _ _ hi'k]

/-- Abbreviation for the colimit inclusion of differentials. -/
noncomputable abbrev ofΩ (i : I) : Ω[S i⁄R i] →ₗ[ℤ] OmegaColim fR fS hsq :=
  Module.DirectLimit.of ℤ I (fun i ↦ Ω[S i⁄R i]) (omegaTrans fR fS hsq) i

/-- Every element of the colimit comes from some `Ω[S j⁄R j]`. -/
theorem exists_ofΩ_eq (ω : OmegaColim fR fS hsq) :
    ∃ j x, ofΩ fR fS hsq j x = ω :=
  Module.DirectLimit.exists_of ω

/-- Multiplication by `c : S j` as a `ℤ`-linear endomorphism of `Ω[S j⁄R j]`. -/
noncomputable abbrev mulZ {j : I} (c : S j) : Ω[S j⁄R j] →ₗ[ℤ] Ω[S j⁄R j] :=
  (LinearMap.lsmul (S j) (Ω[S j⁄R j]) c).restrictScalars ℤ

/-- The component map of `actLevel i s` at level `j`. -/
noncomputable def gComp (i : I) (s : S i) (j : I) : Ω[S j⁄R j] →ₗ[ℤ] OmegaColim fR fS hsq :=
  (ofΩ fR fS hsq (upperBound i j)).comp
    ((mulZ (fS (le_upperBound_left i j) s)).comp
      (omegaTrans fR fS hsq j (upperBound i j) (le_upperBound_right i j)))

omit [Nonempty I] in
/-- The defining formula for `gComp`: push `s` and `x` up to `upperBound i j`, multiply there,
and include into the colimit. -/
theorem gComp_apply (i : I) (s : S i) (j : I) (x : Ω[S j⁄R j]) :
    gComp fR fS hsq i s j x
      = ofΩ fR fS hsq (upperBound i j)
          (fS (le_upperBound_left i j) s • omegaTrans fR fS hsq j (upperBound i j)
            (le_upperBound_right i j) x) := rfl

omit [IsDirectedOrder I] [Nonempty I] in
/-- Collapsing of `ofΩ` along the transition maps. -/
theorem ofΩ_omegaTrans {l k : I} (hlk : l ≤ k) (y : Ω[S l⁄R l]) :
    ofΩ fR fS hsq k (omegaTrans fR fS hsq l k hlk y) = ofΩ fR fS hsq l y :=
  Module.DirectLimit.of_f

omit [Nonempty I] in
/-- `gComp i s j x` in terms of the images of `s` and `x` at a level `m ≥ upperBound i j`. -/
theorem gComp_eq_at (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _)))
    (i : I) (s : S i) (j : I) (x : Ω[S j⁄R j]) {m : I}
    (him : i ≤ m) (hjm : j ≤ m) (hkm : upperBound i j ≤ m) :
    gComp fR fS hsq i s j x
      = ofΩ fR fS hsq m (fS him s • omegaTrans fR fS hsq j m hjm x) := by
  rw [gComp_apply]
  rw [← ofΩ_omegaTrans fR fS hsq hkm]
  congr 1
  rw [omegaTrans_smul]
  congr 1
  · rw [fS_trans fS hdirS (le_upperBound_left i j) hkm him]
  · rw [omegaTrans_trans fR fS hsq hdirS (le_upperBound_right i j) hkm hjm]

omit [Nonempty I] in
/-- Well-definedness for the `lift`: `gComp` is compatible with `omegaTrans`. -/
theorem gComp_compat (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _)))
    (i : I) (s : S i) (j j' : I) (hjj' : j ≤ j')
    (x : Ω[S j⁄R j]) :
    gComp fR fS hsq i s j' (omegaTrans fR fS hsq j j' hjj' x)
      = gComp fR fS hsq i s j x := by
  obtain ⟨m, hm1, hm2⟩ := IsDirected.directed (r := (· ≤ ·)) (upperBound i j) (upperBound i j')
  have him : i ≤ m := (le_upperBound_left i j).trans hm1
  have hjm : j ≤ m := (le_upperBound_right i j).trans hm1
  have hj'm : j' ≤ m := (le_upperBound_right i j').trans hm2
  rw [gComp_eq_at fR fS hsq hdirS i s j x him hjm hm1]
  rw [gComp_eq_at fR fS hsq hdirS i s j' _ him hj'm hm2]
  congr 1
  congr 1
  rw [omegaTrans_trans fR fS hsq hdirS hjj' hj'm hjm]

variable (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _)))

/-- The `ℤ`-linear endomorphism of `OmegaColim` given by acting by `s : S i`. -/
noncomputable def actLevel (i : I) (s : S i) :
    OmegaColim fR fS hsq →ₗ[ℤ] OmegaColim fR fS hsq :=
  Module.DirectLimit.lift ℤ I (fun j ↦ Ω[S j⁄R j]) (omegaTrans fR fS hsq)
    (gComp fR fS hsq i s)
    (fun j j' hjj' x ↦ gComp_compat fR fS hsq hdirS i s j j' hjj' x)

omit [Nonempty I] in
/-- `actLevel i s` computes on the level-`j` inclusion by `gComp`. -/
theorem actLevel_ofΩ (i : I) (s : S i) (j : I) (x : Ω[S j⁄R j]) :
    actLevel fR fS hsq hdirS i s (ofΩ fR fS hsq j x) = gComp fR fS hsq i s j x :=
  Module.DirectLimit.lift_of _ _ _

omit [Nonempty I] in
/-- General normal form: for any `m ≥ i, j`, acting by `s : S i` on `ofΩ j x` collapses to level
`m`. -/
theorem actLevel_ofΩ_eq (i : I) (s : S i) (j : I) (x : Ω[S j⁄R j]) {m : I}
    (him : i ≤ m) (hjm : j ≤ m) :
    actLevel fR fS hsq hdirS i s (ofΩ fR fS hsq j x)
      = ofΩ fR fS hsq m (fS him s • omegaTrans fR fS hsq j m hjm x) := by
  rw [actLevel_ofΩ]
  obtain ⟨n, hkn, hmn⟩ := IsDirected.directed (r := (· ≤ ·)) (upperBound i j) m
  have hin : i ≤ n := (le_upperBound_left i j).trans hkn
  have hjn : j ≤ n := (le_upperBound_right i j).trans hkn
  rw [gComp_eq_at fR fS hsq hdirS i s j x hin hjn hkn]
  rw [← ofΩ_omegaTrans fR fS hsq hmn (fS him s • omegaTrans fR fS hsq j m hjm x)]
  congr 1
  rw [omegaTrans_smul]
  congr 1
  · rw [fS_trans fS hdirS him hmn hin]
  · rw [omegaTrans_trans fR fS hsq hdirS hjm hmn hjn]

omit [Nonempty I] in
/-- Acting at the same level: `actLevel i s (ofΩ i x) = ofΩ i (s • x)`. -/
theorem actLevel_ofΩ_same (i : I) (s : S i) (x : Ω[S i⁄R i]) :
    actLevel fR fS hsq hdirS i s (ofΩ fR fS hsq i x) = ofΩ fR fS hsq i (s • x) := by
  rw [actLevel_ofΩ_eq fR fS hsq hdirS i s i x (le_refl i) (le_refl i)]
  rw [← omegaTrans_smul]
  rw [ofΩ_omegaTrans fR fS hsq (le_refl i)]

/-- Raising the acting level: acting by `s : S i` equals acting by `fS s : S i'`
when `i ≤ i'`. -/
theorem actLevel_map (i i' : I) (hii' : i ≤ i') (s : S i) :
    actLevel fR fS hsq hdirS i' (fS hii' s) = actLevel fR fS hsq hdirS i s := by
  refine LinearMap.ext fun ω ↦ ?_
  obtain ⟨j, x, rfl⟩ := exists_ofΩ_eq fR fS hsq ω
  rw [actLevel_ofΩ, actLevel_ofΩ]
  -- choose a common upper bound m of i', j, upperBound i j, upperBound i' j
  obtain ⟨m0, hm0a, hm0b⟩ := IsDirected.directed (r := (· ≤ ·)) (upperBound i j) (upperBound i' j)
  obtain ⟨m, hmm0, hmi'⟩ := IsDirected.directed (r := (· ≤ ·)) m0 i'
  have him : i ≤ m := hii'.trans hmi'
  have hjm : j ≤ m := (le_upperBound_right i j).trans (hm0a.trans hmm0)
  have hkm : upperBound i j ≤ m := hm0a.trans hmm0
  have hkm' : upperBound i' j ≤ m := hm0b.trans hmm0
  rw [gComp_eq_at fR fS hsq hdirS i s j x him hjm hkm]
  rw [gComp_eq_at fR fS hsq hdirS i' (fS hii' s) j x hmi' hjm hkm']
  congr 2
  exact (fS_trans fS hdirS hii' hmi' him s)

/-- Additivity in the acting scalar (same level). -/
theorem actLevel_add (i : I) (s t : S i) :
    actLevel fR fS hsq hdirS i (s + t)
      = actLevel fR fS hsq hdirS i s + actLevel fR fS hsq hdirS i t := by
  refine LinearMap.ext fun ω ↦ ?_
  obtain ⟨j, x, rfl⟩ := exists_ofΩ_eq fR fS hsq ω
  obtain ⟨m, him, hjm⟩ := IsDirected.directed (r := (· ≤ ·)) i j
  rw [← actLevel_map fR fS hsq hdirS i m him (s + t),
      ← actLevel_map fR fS hsq hdirS i m him s,
      ← actLevel_map fR fS hsq hdirS i m him t]
  rw [← ofΩ_omegaTrans fR fS hsq hjm x]
  simp only [LinearMap.add_apply]
  rw [actLevel_ofΩ_same, actLevel_ofΩ_same, actLevel_ofΩ_same, map_add, add_smul, map_add]

/-- Acting by `1` is the identity (same level). -/
theorem actLevel_one (i : I) :
    actLevel fR fS hsq hdirS i (1 : S i) = LinearMap.id := by
  refine LinearMap.ext fun ω ↦ ?_
  obtain ⟨j, x, rfl⟩ := exists_ofΩ_eq fR fS hsq ω
  obtain ⟨m, him, hjm⟩ := IsDirected.directed (r := (· ≤ ·)) i j
  rw [← actLevel_map fR fS hsq hdirS i m him (1 : S i)]
  rw [← ofΩ_omegaTrans fR fS hsq hjm x]
  simp only [LinearMap.id_coe, id_eq]
  rw [actLevel_ofΩ_same, map_one, one_smul]

/-- Multiplicativity in the acting scalar (same level). -/
theorem actLevel_mul (i : I) (s t : S i) :
    actLevel fR fS hsq hdirS i (s * t)
      = (actLevel fR fS hsq hdirS i s).comp (actLevel fR fS hsq hdirS i t) := by
  refine LinearMap.ext fun ω ↦ ?_
  obtain ⟨j, x, rfl⟩ := exists_ofΩ_eq fR fS hsq ω
  obtain ⟨m, him, hjm⟩ := IsDirected.directed (r := (· ≤ ·)) i j
  rw [← actLevel_map fR fS hsq hdirS i m him (s * t),
      ← actLevel_map fR fS hsq hdirS i m him s,
      ← actLevel_map fR fS hsq hdirS i m him t]
  rw [← ofΩ_omegaTrans fR fS hsq hjm x]
  rw [LinearMap.comp_apply]
  rw [actLevel_ofΩ_same, actLevel_ofΩ_same, actLevel_ofΩ_same, map_mul, mul_smul]

/-- The underlying function of the `Sinf`-action: choose a representative. -/
noncomputable def actFun (s : Sinf fS) : OmegaColim fR fS hsq →ₗ[ℤ] OmegaColim fR fS hsq :=
  actLevel fR fS hsq hdirS (Ring.DirectLimit.exists_of s).choose
    (Ring.DirectLimit.exists_of s).choose_spec.choose

/-- Computation rule: `actFun (of i s) = actLevel i s`. -/
theorem actFun_of (i : I) (s : S i) :
    actFun fR fS hsq hdirS (Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i s)
      = actLevel fR fS hsq hdirS i s :=
  eq_of_of_eq hdirS _ (actLevel_map fR fS hsq hdirS)
    (Ring.DirectLimit.exists_of _).choose_spec.choose_spec

/-- Acting by `1 : Sinf` is the identity. -/
theorem actFun_one : actFun fR fS hsq hdirS (1 : Sinf fS) = LinearMap.id := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  have : (1 : Sinf fS) = Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i 1 := by
    rw [map_one]
  rw [this, actFun_of, actLevel_one]

/-- The action of `Sinf` is multiplicative. -/
theorem actFun_mul (s t : Sinf fS) :
    actFun fR fS hsq hdirS (s * t)
      = (actFun fR fS hsq hdirS s).comp (actFun fR fS hsq hdirS t) := by
  obtain ⟨k, a, b, rfl, rfl⟩ := exists_of_common fS s t
  rw [← map_mul, actFun_of, actFun_of, actFun_of, actLevel_mul]

/-- The action of `Sinf` is additive in the acting scalar. -/
theorem actFun_add (s t : Sinf fS) :
    actFun fR fS hsq hdirS (s + t)
      = actFun fR fS hsq hdirS s + actFun fR fS hsq hdirS t := by
  obtain ⟨k, a, b, rfl, rfl⟩ := exists_of_common fS s t
  rw [← map_add, actFun_of, actFun_of, actFun_of, actLevel_add]

/-- The action ring homomorphism `Sinf →+* Module.End ℤ OmegaColim`. -/
noncomputable def act : Sinf fS →+* Module.End ℤ (OmegaColim fR fS hsq) where
  toFun := actFun fR fS hsq hdirS
  map_one' := actFun_one fR fS hsq hdirS
  map_mul' := actFun_mul fR fS hsq hdirS
  map_zero' := by
    classical
    obtain ⟨i⟩ := ‹Nonempty I›
    have h0 : (0 : Sinf fS) = Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i 0 := by
      rw [map_zero]
    rw [h0, actFun_of]
    refine LinearMap.ext fun ω ↦ ?_
    obtain ⟨j, x, rfl⟩ := exists_ofΩ_eq fR fS hsq ω
    obtain ⟨m, him, hjm⟩ := IsDirected.directed (r := (· ≤ ·)) i j
    rw [← actLevel_map fR fS hsq hdirS i m him (0 : S i)]
    rw [← ofΩ_omegaTrans fR fS hsq hjm x]
    rw [actLevel_ofΩ_same]
    simp
  map_add' := actFun_add fR fS hsq hdirS

/-- `act` computes at a single level: `act (of S i s) (ofΩ i x) = ofΩ i (s • x)`. -/
theorem act_apply_ofΩ (i : I) (s : S i) (x : Ω[S i⁄R i]) :
    act fR fS hsq hdirS (Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i s)
        (ofΩ fR fS hsq i x)
      = ofΩ fR fS hsq i (s • x) := by
  change actFun fR fS hsq hdirS _ _ = _
  rw [actFun_of, actLevel_ofΩ_same]

end Action

/-! ## The universal derivation `δ : Sinf → OmegaColim` and the left inverse. -/

section Deriv

variable (hsq : IsCompatible fR fS)
variable (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _)))

/-- The `Sinf`-module structure on `OmegaColim` from the action ring hom. -/
@[reducible] noncomputable def omegaColimModule :
    Module (Sinf fS) (OmegaColim fR fS hsq) :=
  Module.compHom _ (act fR fS hsq hdirS)

/-- The underlying function of the derivation `δ`. -/
noncomputable def δFun (s : Sinf fS) : OmegaColim fR fS hsq :=
  ofΩ fR fS hsq (Ring.DirectLimit.exists_of s).choose
    (KaehlerDifferential.D _ _ (Ring.DirectLimit.exists_of s).choose_spec.choose)

omit [IsDirectedOrder I] [Nonempty I] in
/-- Raising the level in `δ`. -/
theorem ofΩ_D_map (i i' : I) (hii' : i ≤ i') (s : S i) :
    ofΩ fR fS hsq i' (KaehlerDifferential.D (R i') (S i') (fS hii' s))
      = ofΩ fR fS hsq i (KaehlerDifferential.D (R i) (S i) s) := by
  rw [← omegaTrans_D fR fS hsq i i' hii' s]
  rw [ofΩ_omegaTrans fR fS hsq hii']

omit [Nonempty I] in
/-- Full well-definedness for `δ`. -/
theorem ofΩ_D_eq_of_of_eq
    (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _)))
    (i i' : I) (s : S i) (s' : S i')
    (heq : Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i s
         = Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i' s') :
    ofΩ fR fS hsq i (KaehlerDifferential.D (R i) (S i) s)
      = ofΩ fR fS hsq i' (KaehlerDifferential.D (R i') (S i') s') :=
  eq_of_of_eq hdirS (fun i s ↦ ofΩ fR fS hsq i (KaehlerDifferential.D (R i) (S i) s))
    (ofΩ_D_map fR fS hsq) heq

/-- Computation rule: `δ (of S i s) = ofΩ i (D s)`. -/
theorem δFun_of
    (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _)))
    (i : I) (s : S i) :
    δFun fR fS hsq (Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i s)
      = ofΩ fR fS hsq i (KaehlerDifferential.D (R i) (S i) s) :=
  ofΩ_D_eq_of_of_eq fR fS hsq hdirS _ i _ s (Ring.DirectLimit.exists_of _).choose_spec.choose_spec

/-- `δ` is additive. -/
theorem δFun_add
    (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _)))
    (s t : Sinf fS) :
    δFun fR fS hsq (s + t) = δFun fR fS hsq s + δFun fR fS hsq t := by
  obtain ⟨k, a, b, rfl, rfl⟩ := exists_of_common fS s t
  rw [← map_add, δFun_of fR fS hsq hdirS, δFun_of fR fS hsq hdirS,
      δFun_of fR fS hsq hdirS, ← map_add, map_add, map_add]

/-! ### The inverse map -/

/-- The map `δ : S → colim_i Ω_{S_i / R_i}` satisfies the Leibniz rule. -/
theorem δFun_mul (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _)))
    (s t : Sinf fS) :
    δFun fR fS hsq (s * t)
      = act fR fS hsq hdirS s (δFun fR fS hsq t)
        + act fR fS hsq hdirS t (δFun fR fS hsq s) := by
  obtain ⟨k, a, b, rfl, rfl⟩ := exists_of_common fS s t
  rw [← map_mul, δFun_of fR fS hsq hdirS, δFun_of fR fS hsq hdirS,
      δFun_of fR fS hsq hdirS, Derivation.leibniz, map_add,
      act_apply_ofΩ, act_apply_ofΩ]

/-- The map `δ` is zero on the image of `R`. -/
theorem δFun_algebraMap (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _)))
    (r : Rinf fR) :
    δFun fR fS hsq
        (letI := alginf fR fS hsq; algebraMap (Rinf fR) (Sinf fS) r) = 0 := by
  change δFun fR fS hsq (uinf fR fS hsq r) = 0
  refine r.induction_on fun i rᵢ ↦ ?_
  rw [uinf_of, δFun_of fR fS hsq hdirS, Derivation.map_algebraMap, map_zero]

end Deriv

/-! ## Bijectivity -/

omit [IsDirectedOrder I] [Nonempty I] in
/-- The comparison map restricted to level `i` is `omegaToColim i`. -/
private theorem colimitComparison_ofΩ (hsq : IsCompatible fR fS) (i : I) (y : Ω[S i⁄R i]) :
    colimitComparison fR fS hsq (ofΩ fR fS hsq i y) = omegaToColim fR fS hsq i y :=
  Module.DirectLimit.lift_of _ _ _

/-- The comparison map is linear over `S`. -/
private theorem colimitComparison_smul (hsq : IsCompatible fR fS)
    (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _))) (s : Sinf fS)
    (ξ : OmegaColim fR fS hsq) :
    letI := alginf fR fS hsq
    colimitComparison fR fS hsq (act fR fS hsq hdirS s ξ) = s • colimitComparison fR fS hsq ξ := by
  obtain ⟨i, c, rfl⟩ := Ring.DirectLimit.exists_of s
  obtain ⟨j, x, rfl⟩ := exists_ofΩ_eq fR fS hsq ξ
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  rw [← Ring.DirectLimit.of_f (f := fun _ _ h ↦ (fS h : S _ → S _)) hik,
    ← ofΩ_omegaTrans fR fS hsq hjk, act_apply_ofΩ, colimitComparison_ofΩ, colimitComparison_ofΩ,
    omegaToColim_smul]

/-- The map `colim_i Ω_{S_i / R_i} → Ω_{S / R}` is surjective. -/
theorem colimitComparison_surjective (hsq : IsCompatible fR fS)
    (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _))) :
    Function.Surjective (colimitComparison fR fS hsq) := by
  let := alginf fR fS hsq
  intro ω
  have hω : ω ∈ Submodule.span (Sinf fS)
      (Set.range (KaehlerDifferential.D (Rinf fR) (Sinf fS))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨b, rfl⟩ := hy
    obtain ⟨i, b, rfl⟩ := Ring.DirectLimit.exists_of b
    exact ⟨ofΩ fR fS hsq i (KaehlerDifferential.D (R i) (S i) b), by
      rw [colimitComparison_ofΩ, omegaToColim_D]⟩
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨⟨ξ, rfl⟩, ξ', rfl⟩ := And.intro hp hq
    exact ⟨ξ + ξ', map_add ..⟩
  | smul c _ _ hp =>
    obtain ⟨ξ, rfl⟩ := hp
    exact ⟨act fR fS hsq hdirS c ξ, colimitComparison_smul fR fS hsq hdirS c ξ⟩

/-- The `S`-linear map `Ω_{S / R} → colim_i Ω_{S_i / R_i}` with `d s ↦ δ s`. -/
private theorem exists_linearMap_D_eq_δFun (hsq : IsCompatible fR fS)
    (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _))) :
    letI := alginf fR fS hsq
    letI := omegaColimModule fR fS hsq hdirS
    ∃ g : Ω[Sinf fS⁄Rinf fR] →ₗ[Sinf fS] OmegaColim fR fS hsq,
      ∀ s, g (KaehlerDifferential.D (Rinf fR) (Sinf fS) s) = δFun fR fS hsq s := by
  let := alginf fR fS hsq
  let := omegaColimModule fR fS hsq hdirS
  let : Module (Rinf fR) (OmegaColim fR fS hsq) := Module.compHom _ (uinf fR fS hsq)
  have : IsScalarTower (Rinf fR) (Sinf fS) (OmegaColim fR fS hsq) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let δ : Derivation (Rinf fR) (Sinf fS) (OmegaColim fR fS hsq) :=
    .mk' { toFun := δFun fR fS hsq
           map_add' := δFun_add fR fS hsq hdirS
           map_smul' r s := by
            rw [Algebra.smul_def, δFun_mul fR fS hsq hdirS, δFun_algebraMap fR fS hsq hdirS,
              map_zero, add_zero]
            rfl } (δFun_mul fR fS hsq hdirS)
  exact ⟨δ.liftKaehlerDifferential, δ.liftKaehlerDifferential_comp_D⟩

/-- The map `colim_i Ω_{S_i / R_i} → Ω_{S / R}` is injective. -/
theorem colimitComparison_injective (hsq : IsCompatible fR fS)
    (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _))) :
    Function.Injective (colimitComparison fR fS hsq) := by
  let := alginf fR fS hsq
  let := omegaColimModule fR fS hsq hdirS
  obtain ⟨g, hg⟩ := exists_linearMap_D_eq_δFun fR fS hsq hdirS
  refine Function.LeftInverse.injective (g := g) fun ω ↦ ?_
  obtain ⟨i, x, rfl⟩ := exists_ofΩ_eq fR fS hsq ω
  rw [colimitComparison_ofΩ]
  refine eq_of_forall_D (Ring.DirectLimit.of S (fun _ _ h ↦ (fS h : S _ → S _)) i)
    (f := (g.toAddMonoidHom.toIntLinearMap).comp (omegaToColim fR fS hsq i))
    (fun c x ↦ ?_) (fun c x ↦ (act_apply_ofΩ fR fS hsq hdirS i c x).symm) (fun a ↦ ?_) x
  · exact (congrArg g (omegaToColim_smul fR fS hsq i c x)).trans (map_smul g _ _)
  · exact ((congrArg g (omegaToColim_D fR fS hsq i a)).trans (hg _)).trans
      (δFun_of fR fS hsq hdirS i a)

/-- For a system of ring maps over a directed set `I`, the canonical comparison map
`Θ : colim_i Ω[S_i⁄R_i] → Ω[S⁄R]` is bijective (an isomorphism of abelian groups, equivalently of
`S`-modules). -/
@[stacks 031G]
theorem colimitComparison_bijective (hsq : IsCompatible fR fS)
    (hdirS : DirectedSystem S (fun _ _ h ↦ (fS h : S _ → S _))) :
    Function.Bijective (colimitComparison fR fS hsq) :=
  ⟨colimitComparison_injective fR fS hsq hdirS, colimitComparison_surjective fR fS hsq hdirS⟩

end DCAG.KaehlerDifferential.Colimit
