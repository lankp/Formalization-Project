/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/SpreadingOut/FlatModel/Packaged.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.DirectedModel
import Preliminaries.Tags.StacksAttribute

/-!
# Models of flat modules

## Main results

* `Module.Flat.exists_flat_models_and_eventually_flat`: a flat finitely presented module over a
  finitely presented algebra comes from a flat module of finite type over `ℤ`, and over a directed
  colimit from some stage.

## References

* [Stacks Project, Tag 02JO](https://stacks.math.columbia.edu/tag/02JO)
-/

@[expose] public section

universe uR uS uM uI uA uB uN uR₀ uS₀ uM₀

open scoped TensorProduct

open Module.Flat.DirectedModel in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- **Stacks 02JO.** Let `R → S` be of finite presentation and `M` a finitely presented `S`-module
that is flat over `R`.

1. There are a ring `R₀` of finite type over `ℤ`, an `R₀`-algebra `S₀` of finite type and a finite
   `S₀`-module `M₀`, flat over `R₀`, with `S = R ⊗_{R₀} S₀` and `M = S ⊗_{S₀} M₀`.
2. If `R = colim_λ R_λ` is a directed colimit, there is such a model over some `R_λ`, with `S_λ` and
   `M_λ` of finite presentation.
3. If `(R → S, M) = colim_λ (R_λ → S_λ, M_λ)` is a directed colimit of finitely presented pairs with
   cartesian transition squares, then `M_λ` is flat over `R_λ` for all large `λ`. -/
@[stacks 02JO]
theorem Module.Flat.exists_flat_models_and_eventually_flat
    {R : Type uR} {S : Type uS} {M : Type uM}
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.FinitePresentation R S]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [Module.FinitePresentation S M] [Module.Flat R M] :
    (∃ (R₀ : Type uR₀) (S₀ : Type uS₀) (M₀ : Type uM₀)
        (_ : CommRing R₀) (_ : CommRing S₀) (_ : Algebra R₀ S₀)
        (_ : Algebra R₀ R) (_ : Algebra S₀ S) (_ : Algebra R₀ S)
        (_ : IsScalarTower R₀ R S) (_ : IsScalarTower R₀ S₀ S)
        (_ : AddCommGroup M₀) (_ : Module S₀ M₀) (_ : Module R₀ M₀)
        (_ : IsScalarTower R₀ S₀ M₀) (_ : Module S₀ M) (_ : IsScalarTower S₀ S M)
        (f : M₀ →ₗ[S₀] M),
      Algebra.FiniteType ℤ R₀ ∧ Algebra.FiniteType R₀ S₀ ∧ Module.Finite S₀ M₀ ∧
        Module.Flat R₀ M₀ ∧ Algebra.IsPushout R₀ R S₀ S ∧ IsBaseChange S f) ∧
    (∀ (I : Type uI) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
        (A : I → Type uA) (_ : ∀ i, CommRing (A i))
        (a : ∀ i j, i ≤ j → A i →+* A j)
        (_ : DirectedSystem A (fun i j h ↦ a i j h))
        (ρ : ∀ i, A i →+* R),
      (∀ i j (h : i ≤ j), ρ j ∘ a i j h = ρ i) →
      (∀ x : R, ∃ i y, ρ i y = x) →
      (∀ i y, ρ i y = 0 → ∃ (j : I) (h : i ≤ j), a i j h y = 0) →
      ∃ i : I,
        letI : Algebra (A i) R := (ρ i).toAlgebra
        ∃ (T : Type (max uA uS)) (P : Type (max (max uA uS) uM))
            (_ : CommRing T) (_ : Algebra (A i) T)
            (_ : Algebra T S) (_ : Algebra (A i) S)
            (_ : IsScalarTower (A i) R S) (_ : IsScalarTower (A i) T S)
            (_ : AddCommGroup P) (_ : Module T P) (_ : Module (A i) P)
            (_ : IsScalarTower (A i) T P) (_ : Module T M) (_ : IsScalarTower T S M)
            (f : P →ₗ[T] M),
          algebraMap (A i) R = ρ i ∧
            Algebra.FinitePresentation (A i) T ∧ Module.FinitePresentation T P ∧
            Module.Flat (A i) P ∧ Algebra.IsPushout (A i) R T S ∧ IsBaseChange S f) ∧
    (∀ (I : Type uI) (_ : Preorder I) (_ : Nonempty I) (_ : IsDirected I (· ≤ ·))
        (A : I → Type uA) (B : I → Type uB) (N : I → Type uN)
        (_ : ∀ i, CommRing (A i)) (_ : ∀ i, CommRing (B i))
        (_ : ∀ i, AddCommGroup (N i)) (_ : ∀ i, Module (B i) (N i))
        (a : ∀ i j, i ≤ j → A i →+* A j)
        (b : ∀ i j, i ≤ j → B i →+* B j)
        (_ : DirectedSystem A (fun i j h ↦ a i j h))
        (_ : DirectedSystem B (fun i j h ↦ b i j h))
        (g : ∀ i, A i →+* B i)
        (n : ∀ i j, (h : i ≤ j) → N i →ₛₗ[b i j h] N j)
        (ρ : ∀ i, A i →+* R) (σ : ∀ i, B i →+* S)
        (ν : ∀ i, N i →+ M)
        (hg : ∀ i j (h : i ≤ j), (g j).comp (a i j h) = (b i j h).comp (g i)),
      (∀ i x, n i i le_rfl x = x) →
      (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) x,
        n j k hjk (n i j hij x) = n i k (hij.trans hjk) x) →
      (∀ i j (h : i ≤ j), ρ j ∘ a i j h = ρ i) →
      (∀ i j (h : i ≤ j), σ j ∘ b i j h = σ i) →
      (∀ i j (h : i ≤ j) x, ν j (n i j h x) = ν i x) →
      (∀ i, (algebraMap R S).comp (ρ i) = (σ i).comp (g i)) →
      (∀ i x m, ν i (g i x • m) = ρ i x • ν i m) →
      (∀ i y m, ν i (y • m) = σ i y • ν i m) →
      (∀ x : R, ∃ i y, ρ i y = x) →
      (∀ i y, ρ i y = 0 → ∃ (j : I) (h : i ≤ j), a i j h y = 0) →
      (∀ x : S, ∃ i y, σ i y = x) →
      (∀ i y, σ i y = 0 → ∃ (j : I) (h : i ≤ j), b i j h y = 0) →
      (∀ x : M, ∃ i y, ν i y = x) →
      (∀ i y, ν i y = 0 → ∃ (j : I) (h : i ≤ j), n i j h y = 0) →
      (∀ i,
        letI : Algebra (A i) (B i) := (g i).toAlgebra
        Algebra.FinitePresentation (A i) (B i)) →
      (∀ i, Module.FinitePresentation (B i) (N i)) →
      (∀ i j (h : i ≤ j),
        letI : Algebra (A i) (B i) := (g i).toAlgebra
        letI : Algebra (A i) (A j) := (a i j h).toAlgebra
        letI : Algebra (B i) (B j) := (b i j h).toAlgebra
        letI : Algebra (A j) (B j) := (g j).toAlgebra
        letI : Algebra (A i) (B j) := ((g j).comp (a i j h)).toAlgebra
        letI : IsScalarTower (A i) (A j) (B j) :=
          IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
        letI : IsScalarTower (A i) (B i) (B j) :=
          IsScalarTower.of_algebraMap_smul fun x y ↦ by
            change b i j h (g i x) * y = g j (a i j h x) * y
            exact congrArg (fun z : B j ↦ z * y)
              (by simpa using (RingHom.congr_fun (hg i j h) x).symm)
        Algebra.IsPushout (A i) (A j) (B i) (B j)) →
      (∀ i j (h : i ≤ j),
        letI : Algebra (B i) (B j) := (b i j h).toAlgebra
        letI : Module (B i) (N j) := Module.compHom (N j) (b i j h)
        letI : IsScalarTower (B i) (B j) (N j) :=
          IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
        IsBaseChange (B j)
          (⟨(n i j h).toAddHom, fun x y ↦ (n i j h).map_smul' x y⟩ :
            N i →ₗ[B i] N j)) →
      ∃ i, ∀ j, i ≤ j →
        letI : Module (A j) (N j) := Module.compHom (N j) (g j)
        Module.Flat (A j) (N j)) := by
  refine ⟨Module.Flat.exists_finiteType_model M, ?_, ?_⟩
  · intro I _ _ _ A _ a _ ρ hρ hs hz
    obtain ⟨i, T, P, _, _, _, _, _, _, _, _, _, _, _, _, f, h⟩ :=
      Module.Flat.exists_finitePresentation_model_of_directed.{uS, uS, uM} (R := R) (S := S) M a
        ρ (fun i j h ↦ congrFun (hρ i j h)) hs hz
    exact ⟨i, T, P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, f, rfl, h⟩
  · intro I _ _ _ A B N _ _ _ _ a b _ _ g n ρ σ ν hg hn₀ hn₁ hρ hσ hν hρσ _ hνσ
      hRs hRz hSs hSz hMs hMz hBfp hNfp hp hb
    let (i : I) : Algebra (A i) (B i) := (g i).toAlgebra
    have : DirectedSystem N fun i j h ↦ n i j h :=
      ⟨fun i x ↦ hn₀ i x, fun _ _ _ hij hjk x ↦ hn₁ _ _ _ hij hjk x⟩
    exact Module.Flat.eventually_flat_of_isStageModel M a b n (fun i j h ↦ (hg i j h).symm) ρ σ
      (fun i ↦ { ν i with map_smul' := hνσ i }) (fun i j h ↦ congrFun (hρ i j h))
      (fun i j h ↦ congrFun (hσ i j h)) hν (fun i ↦ (hρσ i).symm) hRs hRz hSs hSz hMs hMz
      (fun i j h ↦ by unfold IsStageModel; intro _ _; exact hp i j h) hb hBfp hNfp
