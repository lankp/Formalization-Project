/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/ChainColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.DirectLimit

/-!
# The colimit of a sequence of graded algebras with divided powers

For a sequence $B_0 \to B_1 \to \dots$ of graded algebras with divided powers, the diagram
$S \mapsto B_{\max S}$ over the finite subsets $S$ of $\mathbf{N}$ has the same colimit. This
gives the colimit of the sequence, with its universal property.

## Main definitions

* `DividedPowers.TateResolution.chainMap`: the homomorphism $B_m \to B_k$ for $m \le k$.
* `DividedPowers.TateResolution.chainColimit`,
  `DividedPowers.TateResolution.chainColimitInclusion`: the colimit and the homomorphisms to it.

## Main results

* `DividedPowers.TateResolution.chainColimit_existsUnique_lift`: the universal property.
* `DividedPowers.TateResolution.chainColimit_mem_grade_iff`: every homogeneous element of the
  colimit comes from a homogeneous element of some $B_n$.
* `DividedPowers.TateResolution.chainColimitInclusion_injective`: if the maps of the sequence are
  injective, then so are the maps to the colimit.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
* [Stacks Project, Tag 09PS](https://stacks.math.columbia.edu/tag/09PS)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v z

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

variable {R : Type u} [CommRing R]

/-- Composition of homomorphisms is associative. -/
theorem GradedDPHom.comp_assoc {A : GradedDPAlgebra.{u, v} R}
    {B C D : GradedDPAlgebra.{u, v} R}
    (h : GradedDPHom C D) (g : GradedDPHom B C) (f : GradedDPHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  GradedDPHom.ext rfl

/-- The identity is a left unit for composition. -/
theorem GradedDPHom.id_comp {A B : GradedDPAlgebra.{u, v} R} (f : GradedDPHom A B) :
    (GradedDPHom.id B).comp f = f :=
  GradedDPHom.ext (AlgHom.id_comp f.hom)

variable (B : ℕ → GradedDPAlgebra.{u, v} R)
  (step : ∀ n : ℕ, GradedDPHom (B n) (B (n + 1)))

/-- The homomorphism $B_m \to B_k$ of the sequence for $m \le k$. -/
noncomputable def chainMap {m : ℕ} : ∀ {k : ℕ}, m ≤ k → GradedDPHom (B m) (B k) :=
  Nat.leRec (GradedDPHom.id (B m)) fun {k} _ ih ↦ (step k).comp ih

/-- The homomorphism $B_m \to B_m$ is the identity. -/
theorem chainMap_self (m : ℕ) :
    chainMap B step (Nat.le_refl m) = GradedDPHom.id (B m) :=
  Nat.leRec_self _ _

/-- The homomorphism $B_m \to B_{k + 1}$ is the composite $B_m \to B_k \to B_{k + 1}$. -/
theorem chainMap_succ {m k : ℕ} (h : m ≤ k) (h' : m ≤ k + 1) :
    chainMap B step h' = (step k).comp (chainMap B step h) :=
  Nat.leRec_succ _ _ h

/-- The composite $B_m \to B_k \to B_l$ is the homomorphism $B_m \to B_l$. -/
theorem chainMap_trans {m k l : ℕ} (h₁ : m ≤ k) (h₂ : k ≤ l) :
    (chainMap B step h₂).comp (chainMap B step h₁) = chainMap B step (h₁.trans h₂) := by
  induction h₂ with
  | refl => rw [chainMap_self, GradedDPHom.id_comp]
  | step h ih =>
      rw [chainMap_succ B step h, chainMap_succ B step (h₁.trans h),
        GradedDPHom.comp_assoc, ih]

/-- The homomorphism $B_m \to B_m$ fixes every element. -/
theorem chainMap_hom_self (m : ℕ) (x : (B m).carrier) :
    (chainMap B step (Nat.le_refl m)).hom x = x :=
  congrArg (fun g : GradedDPHom (B m) (B m) ↦ g.hom x) (chainMap_self B step m)

/-- The homomorphism $B_m \to B_{k + 1}$ is the composite $B_m \to B_k \to B_{k + 1}$, on elements.
-/
theorem chainMap_hom_succ {m k : ℕ} (h : m ≤ k) (h' : m ≤ k + 1) (x : (B m).carrier) :
    (chainMap B step h').hom x = (step k).hom ((chainMap B step h).hom x) :=
  congrArg (fun g : GradedDPHom (B m) (B (k + 1)) ↦ g.hom x) (chainMap_succ B step h h')

/-- The homomorphism $B_n \to B_{n + 1}$ is the one of the sequence. -/
theorem chainMap_hom_le_succ (n : ℕ) (x : (B n).carrier) :
    (chainMap B step (Nat.le_succ n)).hom x = (step n).hom x :=
  (chainMap_hom_succ B step (Nat.le_refl n) _ x).trans (congrArg (step n).hom
    (chainMap_hom_self B step n x))

/-- The composite $B_m \to B_k \to B_l$ is the homomorphism $B_m \to B_l$, on elements. -/
theorem chainMap_hom_trans {m k l : ℕ} (h₁ : m ≤ k) (h₂ : k ≤ l) (x : (B m).carrier) :
    (chainMap B step h₂).hom ((chainMap B step h₁).hom x) =
      (chainMap B step (h₁.trans h₂)).hom x :=
  congrArg (fun g : GradedDPHom (B m) (B l) ↦ g.hom x) (chainMap_trans B step h₁ h₂)

/-- The algebra $B_{\max S}$ for a finite set $S$. It is an abbreviation so that the instances of
$B_{\max S}$ are found. -/
noncomputable abbrev chainStage (S : Finset ℕ) : GradedDPAlgebra.{u, v} R :=
  B (S.sup id)

/-- The homomorphism $B_{\max S} \to B_{\max S'}$ for $S \subseteq S'$. -/
noncomputable def chainStageMap (S T : Finset ℕ) (h : S ⊆ T) :
    GradedDPHom (chainStage B S) (chainStage B T) :=
  chainMap B step (Finset.sup_mono h)

/-- The algebras $B_{\max S}$ form a directed system. -/
instance chainDirectedSystem :
    DirectedSystem (fun S : Finset ℕ ↦ (chainStage B S).carrier)
      (fun S T h ↦ (chainStageMap B step S T h).hom) where
  map_self := fun {_} x ↦ chainMap_hom_self B step _ x
  map_map := fun {_ _ _} _ _ x ↦ chainMap_hom_trans B step _ _ x

/-- The colimit of the sequence. It is an abbreviation so that the description of the direct limit
applies to it. -/
noncomputable abbrev chainColimit : GradedDPAlgebra.{u, v} R :=
  gradedDirectLimit (chainStage B) (chainStageMap B step)

/-- The homomorphism from $B_{\max S}$ to the colimit, an abbreviation for the one of the directed
system. -/
noncomputable abbrev chainStageInclusion (S : Finset ℕ) :
    GradedDPHom (chainStage B S) (chainColimit B step) :=
  gradedDirectLimitInclusion (chainStage B) (chainStageMap B step) S

/-- The homomorphism from $B_n$ to the colimit. -/
noncomputable def chainColimitInclusion (n : ℕ) :
    GradedDPHom (B n) (chainColimit B step) :=
  (chainStageInclusion B step {n}).comp
    (chainMap B step (show n ≤ ({n} : Finset ℕ).sup id from
      Finset.le_sup (f := id) (Finset.mem_singleton_self n)))

/-- For $n \le \max S$ the composite $B_n \to B_{\max S} \to \operatorname{colim} B$ is the
homomorphism from $B_n$ to the colimit. -/
theorem chainStageInclusion_chainMap (n : ℕ) (S : Finset ℕ) (h : n ≤ S.sup id)
    (x : (B n).carrier) :
    (chainStageInclusion B step S).hom ((chainMap B step h).hom x) =
      (chainColimitInclusion B step n).hom x := by
  classical
  have hsing : n ≤ ({n} : Finset ℕ).sup id :=
    Finset.le_sup (f := id) (Finset.mem_singleton_self n)
  have hS : S ⊆ S ∪ {n} := Finset.subset_union_left
  have hT : ({n} : Finset ℕ) ⊆ S ∪ {n} := Finset.subset_union_right
  have key : ∀ (U : Finset ℕ) (hU : U ⊆ S ∪ {n}) (hm : n ≤ U.sup id),
      (chainStageInclusion B step U).hom ((chainMap B step hm).hom x) =
        (chainStageInclusion B step (S ∪ {n})).hom
          ((chainMap B step (hm.trans (Finset.sup_mono hU))).hom x) := by
    intro U hU hm
    rw [← chainMap_hom_trans B step hm (Finset.sup_mono hU)]
    exact (gradedLimitInclusion_map (chainStage B) (chainStageMap B step) hU _).symm
  change (chainStageInclusion B step S).hom ((chainMap B step h).hom x) =
    (chainStageInclusion B step {n}).hom ((chainMap B step hsing).hom x)
  rw [key S hS h, key {n} hT hsing]

/-- The composite $B_n \to B_m \to \operatorname{colim} B$ is the homomorphism from $B_n$ to the
colimit. -/
theorem chainColimitInclusion_chainMap {n m : ℕ} (h : n ≤ m) (x : (B n).carrier) :
    (chainColimitInclusion B step m).hom ((chainMap B step h).hom x) =
      (chainColimitInclusion B step n).hom x := by
  have hsing : m ≤ ({m} : Finset ℕ).sup id :=
    Finset.le_sup (f := id) (Finset.mem_singleton_self m)
  rw [chainColimitInclusion]
  change (chainStageInclusion B step {m}).hom
      ((chainMap B step hsing).hom ((chainMap B step h).hom x)) = _
  rw [chainMap_hom_trans B step h hsing]
  exact chainStageInclusion_chainMap B step n {m} (h.trans hsing) x

/-- The composite $B_n \to B_{n + 1} \to \operatorname{colim} B$ is the homomorphism from $B_n$ to
the colimit. -/
theorem chainColimitInclusion_step (n : ℕ) (x : (B n).carrier) :
    (chainColimitInclusion B step (n + 1)).hom ((step n).hom x) =
      (chainColimitInclusion B step n).hom x := by
  rw [← chainMap_hom_le_succ, chainColimitInclusion_chainMap B step (Nat.le_succ n)]

/-- Compatible maps $g_n : B_n \to M$ satisfy $g_k \circ (B_m \to B_k) = g_m$. -/
theorem comp_chainMap_eq {M : Type*} (g : ∀ n : ℕ, (B n).carrier → M)
    (hg : ∀ (n : ℕ) (x : (B n).carrier), g (n + 1) ((step n).hom x) = g n x)
    {m k : ℕ} (h : m ≤ k) (x : (B m).carrier) : g k ((chainMap B step h).hom x) = g m x := by
  induction h with
  | refl => rw [chainMap_hom_self]
  | step h ih => exact (congrArg (g _) (chainMap_hom_succ B step h _ x)).trans ((hg _ _).trans ih)

private theorem chainStageInclusion_eq_chainColimitInclusion (S : Finset ℕ)
    (y : (chainStage B S).carrier) :
    (chainStageInclusion B step S).hom y =
      (chainColimitInclusion B step (S.sup id)).hom y := by
  rw [← chainStageInclusion_chainMap B step (S.sup id) S (Nat.le_refl _) y, chainMap_hom_self]

/-- Every element of the colimit comes from some $B_n$. -/
theorem chainColimit_exists_stage (x : (chainColimit B step).carrier) :
    ∃ (n : ℕ) (y : (B n).carrier), (chainColimitInclusion B step n).hom y = x := by
  induction x using DirectLimit.induction (fun S T h ↦ (chainStageMap B step S T h).hom) with
  | ih S y =>
      refine ⟨S.sup id, y, ?_⟩
      exact (chainStageInclusion_eq_chainColimitInclusion B step S y).symm

/-- An element of the colimit is homogeneous of degree $m$ if and only if it comes from an element
of degree $m$ of some $B_n$. -/
theorem chainColimit_mem_grade_iff (m : ℕ) (x : (chainColimit B step).carrier) :
    x ∈ (chainColimit B step).grade m ↔
      ∃ (n : ℕ) (y : (B n).carrier), y ∈ (B n).grade m ∧
        (chainColimitInclusion B step n).hom y = x := by
  refine ⟨?_, fun ⟨n, y, hy, hx⟩ ↦ hx ▸ (chainColimitInclusion B step n).map_grade m y hy⟩
  rintro ⟨S, y, hy, rfl⟩
  refine ⟨S.sup id, y, hy, ?_⟩
  exact (chainStageInclusion_eq_chainColimitInclusion B step S y).symm

/-- If the maps $B_n \to B_{n + 1}$ are injective, then so are the maps $B_m \to B_k$. -/
theorem chainMap_injective (hstep : ∀ n, Function.Injective (step n).hom)
    {m k : ℕ} (h : m ≤ k) : Function.Injective (chainMap B step h).hom := by
  induction h with
  | refl => intro x y hxy; rwa [chainMap_hom_self, chainMap_hom_self] at hxy
  | step h ih =>
      intro x y hxy
      rw [chainMap_hom_succ B step h, chainMap_hom_succ B step h] at hxy
      exact ih (hstep _ hxy)

/-- If the maps $B_n \to B_{n + 1}$ are injective, then so are the maps to the colimit. -/
theorem chainColimitInclusion_injective (hstep : ∀ n, Function.Injective (step n).hom)
    (n : ℕ) : Function.Injective (chainColimitInclusion B step n).hom := by
  have hsing : n ≤ ({n} : Finset ℕ).sup id :=
    Finset.le_sup (f := id) (Finset.mem_singleton_self n)
  have hstage : Function.Injective (chainStageInclusion B step ({n} : Finset ℕ)).hom :=
    DirectLimit.mk_injective (fun S T h ↦ (chainStageMap B step S T h).hom)
      (fun _ _ h ↦ chainMap_injective B step hstep (Finset.sup_mono h)) {n}
  intro x y hxy
  refine chainMap_injective B step hstep hsing (hstage ?_)
  exact hxy

/-- Compatible homomorphisms $B_n \to D$ of graded algebras with divided powers extend uniquely to
the colimit. -/
theorem chainColimit_existsUnique_lift (D : GradedDPAlgebra.{u, z} R)
    (g : ∀ n : ℕ, GradedDPHom (B n) D)
    (hg : ∀ (n : ℕ) (x : (B n).carrier), (g (n + 1)).hom ((step n).hom x) = (g n).hom x) :
    ∃! F : GradedDPHom (chainColimit B step) D,
      ∀ (n : ℕ) (x : (B n).carrier),
        F.hom ((chainColimitInclusion B step n).hom x) = (g n).hom x := by
  have hchain := fun {m k : ℕ} (h : m ≤ k) (x : (B m).carrier) ↦
    comp_chainMap_eq B step (fun n ↦ (g n).hom) hg h x
  obtain ⟨F, hF, hFuniq⟩ := gradedDirectLimit_existsUnique_lift (chainStage B)
    (chainStageMap B step) D (fun S ↦ g (S.sup id))
    (fun _ _ h x ↦ hchain (Finset.sup_mono h) x)
  refine ⟨F, ?_, ?_⟩
  · intro n x
    rw [chainColimitInclusion]
    change F.hom ((chainStageInclusion B step {n}).hom ((chainMap B step _).hom x)) = _
    rw [hF {n}, hchain]
  · intro F' hF'
    refine hFuniq F' ?_
    intro S y
    rw [chainStageInclusion_eq_chainColimitInclusion]
    exact hF' (S.sup id) y

/-- Compatible additive maps $B_n \to M$ extend uniquely to the colimit. -/
theorem chainColimit_existsUnique_addHom {M : Type z} [AddCommGroup M]
    (g : ∀ n : ℕ, (B n).carrier →+ M)
    (hg : ∀ (n : ℕ) (x : (B n).carrier), g (n + 1) ((step n).hom x) = g n x) :
    ∃! G : (chainColimit B step).carrier →+ M,
      ∀ (n : ℕ) (x : (B n).carrier),
        G ((chainColimitInclusion B step n).hom x) = g n x := by
  have hchain := fun {m k : ℕ} (h : m ≤ k) (x : (B m).carrier) ↦
    comp_chainMap_eq B step (fun n ↦ g n) hg h x
  let G : (chainColimit B step).carrier →+ M :=
    { toFun := DirectLimit.lift (fun S T h ↦ (chainStageMap B step S T h).hom)
        (fun S y ↦ g (S.sup id) y) (fun _ _ h y ↦ (hchain (Finset.sup_mono h) y).symm)
      map_zero' := DirectLimit.lift_zero _ _
      map_add' := DirectLimit.lift_add _ _ }
  have hG : ∀ (n : ℕ) (x : (B n).carrier),
      G ((chainColimitInclusion B step n).hom x) = g n x := fun _ x ↦ hchain _ x
  refine ⟨G, hG, ?_⟩
  intro G' hG'
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨n, y, rfl⟩ := chainColimit_exists_stage B step x
  rw [hG' n y, hG n y]

end DividedPowers.TateResolution
