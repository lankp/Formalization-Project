/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/Projective/StablyFreeLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Finiteness.Prod
public import Preliminaries.MoreOnAlgebra.StablyFree

/-!
# Lifting a finite stably free module through a quotient

Let `I` be an ideal of a commutative ring `R` every element of whose coset `1 + I` is a unit, so
that `I` lies in the Jacobson radical of `R`. Every finite stably free `R / I`-module is then the
reduction modulo `I` of a finite stably free `R`-module.

## Main results

* `Module.exists_isStablyFree_lift`: a finite stably free `R / I`-module `E` admits a finite stably
  free `R`-module `M` together with an `R / I`-linear isomorphism `M / IM ≃ E`.

## References

* [Stacks Project, Tag 0BC5](https://stacks.math.columbia.edu/tag/0BC5)
-/

@[expose] public section

universe u v

private theorem isUnit_of_mod_quotient_id {R : Type u} [CommRing R] (I : Ideal R)
    (hI : ∀ x : R, x ∈ I → IsUnit (1 + x)) {κ : Type v} [Finite κ]
    (f : (κ → R) →ₗ[R] (κ → R))
    (hf : ∀ x i, Ideal.Quotient.mk I (f x i) = Ideal.Quotient.mk I (x i)) :
    IsUnit f := by
  classical
  let := Fintype.ofFinite κ
  let b := Pi.basisFun R κ
  have hm : (LinearMap.toMatrix b b f).map (Ideal.Quotient.mk I) = 1 := by
    ext i j
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply, Matrix.one_apply]
    rw [Pi.basisFun_repr, hf, Pi.basisFun_apply]
    by_cases hij : i = j <;> simp [hij]
  have hd : Ideal.Quotient.mk I (LinearMap.det f) = 1 := by
    calc
      Ideal.Quotient.mk I (LinearMap.det f) =
          Matrix.det ((Ideal.Quotient.mk I).mapMatrix (LinearMap.toMatrix b b f)) := by
        rw [← LinearMap.det_toMatrix b f, RingHom.map_det]
      _ = 1 := by
        change ((LinearMap.toMatrix b b f).map (Ideal.Quotient.mk I)).det = 1
        rw [hm, Matrix.det_one]
  have hx : LinearMap.det f - 1 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp [map_sub, hd]
  have hdet : IsUnit (LinearMap.det f) := by
    simpa [sub_add_cancel] using hI (LinearMap.det f - 1) hx
  exact (LinearMap.isUnit_iff_isUnit_det f).2 hdet

/-- A finite free module over `R ⧸ I` is the reduction modulo `I` of a finite free `R`-module. -/
private theorem exists_pi_surjective_ker_eq {R : Type u} [CommRing R] (I : Ideal R) (F : Type v)
    [AddCommGroup F] [Module (R ⧸ I) F] [Module R F] [IsScalarTower R (R ⧸ I) F]
    [Module.Finite (R ⧸ I) F] [Module.Free (R ⧸ I) F] :
    ∃ (ι : Type v) (_ : Finite ι) (a : (ι → R) →ₗ[R] F),
      Function.Surjective a ∧ LinearMap.ker a = I • ⊤ := by
  let b := Module.Free.chooseBasis (R ⧸ I) F
  refine ⟨_, inferInstance, (b.equivFun.symm.restrictScalars R).toLinearMap ∘ₗ
    Module.quotientPiMap I,
    b.equivFun.symm.surjective.comp (Module.quotientPiMap_surjective I), ?_⟩
  rw [LinearEquiv.ker_comp, Module.ideal_smul_top_pi]
  ext x
  simp [Module.quotientPiMap, funext_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- A split surjection `p : F → N` lifts to a split surjection of the free modules that cover `F`
and `N`, if every `1 + x` with `x ∈ I` is a unit. -/
private theorem exists_lift_split {R : Type u} [CommRing R] (I : Ideal R)
    (hI : ∀ x : R, x ∈ I → IsUnit (1 + x)) {ι κ : Type*} [Finite ι] [Finite κ] {F N : Type*}
    [AddCommGroup F] [Module R F] [AddCommGroup N] [Module R N] {a : (ι → R) →ₗ[R] F}
    {b : (κ → R) →ₗ[R] N} (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hker : LinearMap.ker b = I • ⊤) (p : F →ₗ[R] N) (j : N →ₗ[R] F) (hpj : p ∘ₗ j = .id) :
    ∃ (φ : (ι → R) →ₗ[R] (κ → R)) (s : (κ → R) →ₗ[R] (ι → R)),
      b ∘ₗ φ = p ∘ₗ a ∧ a ∘ₗ s = j ∘ₗ b ∧ φ ∘ₗ s = .id := by
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property b (p ∘ₗ a) hb
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property a (j ∘ₗ b) ha
  have hb' : b ∘ₗ φ ∘ₗ ψ = b := by
    rw [← LinearMap.comp_assoc, hφ, LinearMap.comp_assoc, hψ, ← LinearMap.comp_assoc, hpj,
      LinearMap.id_comp]
  obtain ⟨u, hu⟩ := isUnit_of_mod_quotient_id I hI (φ ∘ₗ ψ) fun x i ↦ by
    have hx : (φ ∘ₗ ψ) x - x ∈ I • (⊤ : Submodule R (κ → R)) := by
      rw [← hker, LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hb' x
    rw [Module.ideal_smul_top_pi] at hx
    exact Ideal.Quotient.eq.2 (hx i trivial)
  have hinv : (φ ∘ₗ ψ) ∘ₗ (↑u⁻¹ : Module.End R (κ → R)) = .id := by
    rw [← hu]
    exact u.mul_inv
  have hb'' : b ∘ₗ (↑u⁻¹ : Module.End R (κ → R)) = b := by
    conv_lhs => rw [← hb', LinearMap.comp_assoc, hinv, LinearMap.comp_id]
  exact ⟨φ, ψ ∘ₗ ↑u⁻¹, hφ, by rw [← LinearMap.comp_assoc, hψ, LinearMap.comp_assoc, hb''],
    by rw [← LinearMap.comp_assoc, hinv]⟩

/-- The projection to the kernel of a split surjection. -/
private def kerProj {R P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup Q]
    [Module R Q] (φ : P →ₗ[R] Q) (s : Q →ₗ[R] P) (hs : φ ∘ₗ s = .id) : P →ₗ[R] LinearMap.ker φ :=
  (LinearMap.id - s ∘ₗ φ).codRestrict _ fun x ↦ by
    have h : φ (s (φ x)) = φ x := LinearMap.congr_fun hs _
    simp [h]

/-- The projection to the kernel is the identity on the kernel. -/
private theorem kerProj_apply_coe {R P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (φ : P →ₗ[R] Q) (s : Q →ₗ[R] P) (hs : φ ∘ₗ s = .id)
    (x : LinearMap.ker φ) : kerProj φ s hs x = x :=
  Subtype.ext (by simp [kerProj, LinearMap.mem_ker.1 x.2])

/-- The source of a split surjection is the direct sum of its kernel and its target. -/
private def kerProdEquiv {R P Q : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (φ : P →ₗ[R] Q) (s : Q →ₗ[R] P) (hs : φ ∘ₗ s = .id) :
    P ≃ₗ[R] LinearMap.ker φ × Q :=
  LinearEquiv.ofLinearMap ((kerProj φ s hs).prod φ) ((LinearMap.ker φ).subtype.coprod s)
    (LinearMap.ext fun ⟨x, y⟩ ↦ by
      have hx := LinearMap.mem_ker.1 x.2
      have hy : φ (s y) = y := LinearMap.congr_fun hs y
      ext <;> simp [kerProj, hx, hy])
    (LinearMap.ext fun x ↦ by simp [kerProj])

/-- If a split surjection of free modules lifts the projection `E × N → N` modulo `I`, then its
kernel lifts `E`. -/
private theorem surjective_and_ker_eq_of_split {R P Q E N : Type*} [CommRing R] (I : Ideal R)
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [AddCommGroup E] [Module R E]
    [AddCommGroup N] [Module R N] {a : P →ₗ[R] E × N} {b : Q →ₗ[R] N}
    (ha : Function.Surjective a) (hker : LinearMap.ker a = I • ⊤) {φ : P →ₗ[R] Q} {s : Q →ₗ[R] P}
    (hφ : b ∘ₗ φ = .snd R E N ∘ₗ a) (hs : a ∘ₗ s = .inr R E N ∘ₗ b) (hφs : φ ∘ₗ s = .id) :
    Function.Surjective (.fst R E N ∘ₗ a ∘ₗ (LinearMap.ker φ).subtype) ∧
      LinearMap.ker (.fst R E N ∘ₗ a ∘ₗ (LinearMap.ker φ).subtype) = I • ⊤ := by
  have hφ' (x : P) : b (φ x) = (a x).2 := LinearMap.congr_fun hφ x
  have hs' (y : Q) : a (s y) = (0, b y) := LinearMap.congr_fun hs y
  refine ⟨fun e ↦ ?_, le_antisymm (fun x hx ↦ ?_) (Submodule.smul_le.2 fun r hr x _ ↦ ?_)⟩
  · obtain ⟨x, hx⟩ := ha (e, 0)
    exact ⟨kerProj φ s hφs x, by simp [kerProj, hs', hφ', hx]⟩
  · have hxa : a x = 0 := Prod.ext hx (by rw [← hφ', LinearMap.mem_ker.1 x.2, map_zero]; rfl)
    rw [← kerProj_apply_coe φ s hφs x]
    have h := Submodule.mem_map_of_mem (f := kerProj φ s hφs) (hker ▸ LinearMap.mem_ker.2 hxa)
    rw [Submodule.map_smul''] at h
    exact Submodule.smul_mono le_rfl le_top h
  · have h : a (r • (x : P)) = 0 :=
      LinearMap.mem_ker.1 (hker ▸ Submodule.smul_mem_smul hr Submodule.mem_top)
    exact congrArg Prod.fst h

/-- A finite stably free module over `R ⧸ I` lifts to a finite stably free `R`-module when every
`1 + x` with `x ∈ I` is a unit: there is a finite stably free `M` with `M / IM ≅ E`. -/
theorem Module.exists_isStablyFree_lift
    {R : Type u} [CommRing R] (I : Ideal R)
    (hI : ∀ x : R, x ∈ I → IsUnit (1 + x))
    {E : Type v} [AddCommGroup E] [Module (R ⧸ I) E]
    [Module.Finite (R ⧸ I) E] [Module.IsStablyFree (R ⧸ I) E] :
    ∃ M : ModuleCat.{max u v} R,
      Module.Finite R M ∧ Module.IsStablyFree R M ∧
        Nonempty ((M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R ⧸ I] E) := by
  obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod (R ⧸ I) E
  let : Module R E := Module.compHom E (Ideal.Quotient.mk I)
  let : Module R N := Module.compHom N (Ideal.Quotient.mk I)
  have : IsScalarTower R (R ⧸ I) E := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R (R ⧸ I) N := .of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨ι, _, a, ha, hka⟩ := exists_pi_surjective_ker_eq I (E × N)
  obtain ⟨κ, _, b, hb, hkb⟩ := exists_pi_surjective_ker_eq I N
  obtain ⟨φ, s, hφ, hs, hφs⟩ := exists_lift_split I hI ha hb hkb (.snd R E N) (.inr R E N)
    (LinearMap.snd_comp_inr ..)
  obtain ⟨hsurj, hker⟩ := surjective_and_ker_eq_of_split I ha hka hφ hs hφs
  have : Module.Free R (LinearMap.ker φ × (κ → R)) := .of_equiv (kerProdEquiv φ s hφs)
  exact ⟨.of R (LinearMap.ker φ), .of_surjective (kerProj φ s hφs) fun x ↦
      ⟨x, kerProj_apply_coe φ s hφs x⟩, Module.IsStablyFree.of_free_prod R _ (κ → R),
    ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective _ hsurj)).extendScalarsOfSurjective
        Ideal.Quotient.mk_surjective⟩⟩
