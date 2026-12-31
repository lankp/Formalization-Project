/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/ChainPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.ChainColimit
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.StageUnion

/-!
# Sequences of set-variable extensions

Let $B_0 \to B_1 \to \dots$ be a sequence in which every step adjoins a set of variables. The
colimit is the union of the finite stages of all variables, and homomorphisms out of $B_0$ extend to
it with prescribed images of the variables.

## Main results

* `DividedPowers.TateResolution.chainColimit_finite_support`: every element of the colimit lies in a
  finite stage.
* `DividedPowers.TateResolution.chainColimit_exists_gradedDPHom`: the mapping property.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
* [Stacks Project, Tag 09PS](https://stacks.math.columbia.edu/tag/09PS)
* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w y z

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

variable {R : Type u} [CommRing R] (B : ℕ → GradedDPAlgebra.{u, v} R)
  (step : ∀ n : ℕ, GradedDPHom (B n) (B (n + 1))) (Jdx : ℕ → Type w)
  (gen : (n : ℕ) → Jdx n → (B (n + 1)).carrier) (deg : ℕ → ℕ) (hdeg : ∀ n : ℕ, 0 < deg n)
  (hext : ∀ n : ℕ, IsSetVariableExtension (B n).grade (B n).gamma (B (n + 1)).grade
    (B (n + 1)).gamma (step n).hom (gen n) (deg n) (hdeg n))

include hext in
/-- For homomorphisms from the $B_n$ to $D$ compatible with the sequence, the image of every $B_n$
lies in the union of the finite stages of the variables. -/
theorem setVariableChain_mem_variableStageUnion (D : GradedDPAlgebra.{u, y} R)
    (incl : (n : ℕ) → GradedDPHom (B n) D) {K : ℕ → Type z}
    (TT : (Σ n : ℕ, K n) → D.carrier)
    (hTT : ∀ (n : ℕ) (j : Jdx n), ∃ k : Σ m : ℕ, K m,
      TT k = (incl (n + 1)).hom (gen n j))
    (hstep : ∀ (n : ℕ) (x : (B n).carrier),
      (incl (n + 1)).hom ((step n).hom x) = (incl n).hom x) :
    ∀ (n : ℕ) (b : (B n).carrier),
      (incl n).hom b ∈ variableStageUnion D.gamma (incl 0).hom TT := by
  intro n
  induction n with
  | zero =>
      intro b
      exact coefficient_mem_variableStageUnion D.gamma (incl 0).hom TT b
  | succ n ih =>
      choose k hk using hTT n
      exact setVariableExtension_map_mem_subring (B (n + 1)).gamma (gen n) (hext n)
        D.grade D.gamma (variableStageUnion D.gamma (incl 0).hom TT) (incl (n + 1)).hom
        (incl (n + 1)).map_dpow (fun a ↦ by rw [hstep n a]; exact ih a)
        (fun j ↦ hk j ▸ generator_mem_variableStageUnion D.gamma (incl 0).hom TT (k j))
        (fun j m ↦ hk j ▸ dpow_generator_mem_variableStageUnion D.gamma (incl 0).hom TT (k j) m)

include hext in
/-- If $D$ is the union of the images of the $B_n$, then every element of $D$ lies in a finite stage
of the variables. -/
theorem setVariableChain_finite_support (D : GradedDPAlgebra.{u, y} R)
    (incl : (n : ℕ) → GradedDPHom (B n) D) {K : ℕ → Type z}
    (TT : (Σ n : ℕ, K n) → D.carrier)
    (hTT : ∀ (n : ℕ) (j : Jdx n), ∃ k : Σ m : ℕ, K m,
      TT k = (incl (n + 1)).hom (gen n j))
    (hstep : ∀ (n : ℕ) (x : (B n).carrier),
      (incl (n + 1)).hom ((step n).hom x) = (incl n).hom x)
    (hcover : ∀ x : D.carrier, ∃ (n : ℕ) (b : (B n).carrier), (incl n).hom b = x)
    (x : D.carrier) :
    ∃ S : Finset (Σ n : ℕ, K n), x ∈ finiteVariableStage D.gamma (incl 0).hom TT S := by
  obtain ⟨n, b, hb⟩ := hcover x
  rw [← hb]
  exact setVariableChain_mem_variableStageUnion B step Jdx gen deg hdeg hext D incl TT hTT
    hstep n b

include hext in
/-- Every element of the colimit lies in a finite stage of the variables. -/
theorem chainColimit_finite_support {K : ℕ → Type z}
    (TT : (Σ n : ℕ, K n) → (chainColimit B step).carrier)
    (hTT : ∀ (n : ℕ) (j : Jdx n), ∃ k : Σ m : ℕ, K m,
      TT k = (chainColimitInclusion B step (n + 1)).hom (gen n j))
    (x : (chainColimit B step).carrier) :
    ∃ S : Finset (Σ n : ℕ, K n),
      x ∈ finiteVariableStage (chainColimit B step).gamma
        (chainColimitInclusion B step 0).hom TT S :=
  setVariableChain_finite_support B step Jdx gen deg hdeg hext (chainColimit B step)
    (chainColimitInclusion B step) TT hTT (chainColimitInclusion_step B step)
    (chainColimit_exists_stage B step) x

include hext in
/-- A homomorphism $g : B_0 \to E$ and elements of $E$ of the degrees of the variables give
compatible homomorphisms $B_n \to E$ that extend $g$ and have the given values at the variables. -/
theorem exists_gradedDPHom_family (E : GradedDPAlgebra.{u, y} R)
    (g : GradedDPHom (B 0) E) (t : (n : ℕ) → Jdx n → E.carrier)
    (ht : ∀ (n : ℕ) (j : Jdx n), t n j ∈ E.grade (deg n)) :
    ∃ G : (n : ℕ) → GradedDPHom (B n) E, G 0 = g ∧
      (∀ (n : ℕ) (x : (B n).carrier), (G (n + 1)).hom ((step n).hom x) = (G n).hom x) ∧
      ∀ (n : ℕ) (j : Jdx n), (G (n + 1)).hom (gen n j) = t n j := by
  have h (k : ℕ) (G : GradedDPHom (B k) E) : ∃ G' : GradedDPHom (B (k + 1)) E,
      (∀ x : (B k).carrier, G'.hom ((step k).hom x) = G.hom x) ∧
        ∀ j : Jdx k, G'.hom (gen k j) = t k j := by
    obtain ⟨g', hg', -⟩ := (hext k).existsUnique_ringHom E.grade E.gamma G.hom.toRingHom
      (t k) G.map_grade G.map_dpow (ht k)
    refine ⟨⟨{ toRingHom := g', commutes' := fun r ↦ ?_ }, hg'.2.2.1, hg'.2.2.2⟩, hg'.1, hg'.2.1⟩
    exact (congrArg g' ((step k).hom.commutes r)).symm.trans ((hg'.1 _).trans (G.hom.commutes r))
  choose next hnext hgen using h
  let G (n : ℕ) : GradedDPHom (B n) E := Nat.rec g (fun k G ↦ next k G) n
  exact ⟨G, rfl, fun n ↦ hnext n (G n), fun n ↦ hgen n (G n)⟩

include hext in
/-- A homomorphism $g : B_0 \to E$ and elements of $E$ of the degrees of the variables give a
homomorphism from the colimit to $E$ that extends $g$ and has the given values at the variables. -/
theorem chainColimit_exists_gradedDPHom (E : GradedDPAlgebra.{u, y} R)
    (g : GradedDPHom (B 0) E) (t : (n : ℕ) → Jdx n → E.carrier)
    (ht : ∀ (n : ℕ) (j : Jdx n), t n j ∈ E.grade (deg n)) :
    ∃ F : GradedDPHom (chainColimit B step) E,
      (∀ a : (B 0).carrier,
        F.hom ((chainColimitInclusion B step 0).hom a) = g.hom a) ∧
      (∀ (n : ℕ) (j : Jdx n),
        F.hom ((chainColimitInclusion B step (n + 1)).hom (gen n j)) = t n j) := by
  obtain ⟨G, rfl, hG, hgen⟩ := exists_gradedDPHom_family B step Jdx gen deg hdeg hext E g t ht
  obtain ⟨F, hF, -⟩ := chainColimit_existsUnique_lift B step E G hG
  exact ⟨F, hF 0, fun n j ↦ (hF (n + 1) _).trans (hgen n j)⟩

end DividedPowers.TateResolution
