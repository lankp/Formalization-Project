/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.TateDatum
import StacksFrontier.RingTheory.DividedPowers.TateResolution.TateColimitDifferential

/-!
# Adjoining variables killing a sequence of cycles of arbitrary degrees

Let $B$ be a divided power differential graded algebra over $R$ and $z_0, z_1, \dots$ cycles of
degrees $d_0, d_1, \dots \ge 0$ of $B$.  The algebra
$B\langle x_0, \dots, x_{n-1} \mid \partial x_j = z_j\rangle$ is built by adjoining one variable at
a time: $x_j$ has degree $d_j + 1$ and is an exterior variable if $d_j$ is even and a divided power
variable if $d_j$ is odd.  The algebra $B\langle x_0, x_1, \dots \mid \partial x_j = z_j\rangle$ is
the colimit.  Both are divided power differential graded algebras over $B$.

## Main definitions

* `DividedPowers.TateResolution.TateDatum.Under`: a divided power differential graded algebra with
  a morphism from $B$; `TateDatum.Under.adjoin` adjoins to it a variable killing a cycle of $B$.
* `DividedPowers.TateResolution.TateDatum.singleCycleStage`: $B$ with one cycle to be killed.
* `DividedPowers.TateResolution.TateDatum.adjoinCycles`:
  $B\langle x_0, \dots, x_{n-1} \mid \partial x_j = z_j\rangle$, with the variables
  `TateDatum.adjoinCyclesVariable` and the inclusions `TateDatum.adjoinCyclesStep`.
* `DividedPowers.TateResolution.TateDatum.adjoinAllCycles`:
  $B\langle x_0, x_1, \dots \mid \partial x_j = z_j\rangle$, with the maps
  `TateDatum.adjoinAllCyclesInclusion` from the finite stages.

## Main results

* `DividedPowers.TateResolution.TateDatum.differential_adjoinCyclesVariable`: $\partial x_n = z_n$.
* `DividedPowers.TateResolution.TateDatum.exists_adjoinAllCyclesInclusion_eq`: every element of
  $B\langle x_0, x_1, \dots\rangle$ comes from a finite stage.
* `DividedPowers.TateResolution.TateDatum.adjoinAllCycles_hom_mem_range_iff_exists`: an element of
  $B$ is a boundary of $B\langle x_0, x_1, \dots\rangle$ if and only if it is one of a finite stage.

## Implementation notes

The adjunction of one variable is AxiomMath's `tateStepDatum` (Stacks, Tag 09PN) for a family of
one cycle, and the colimit is AxiomMath's `chainColimit` with the differential of
`exists_chainColimitDifferential`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.1.1.
* [Stacks] The Stacks Project, Tag 09PN.

## Tags

Tate resolution, divided power variable, exterior variable, semi-free extension
-/

namespace DividedPowers.TateResolution

universe u v

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

attribute [local instance] TateDatum.dga TateDatum.compatible

variable {R : Type u} [CommRing R]

namespace TateDatum

/-! ### Algebras over a divided power differential graded algebra -/

/-- An algebra over $B$: a divided power differential graded algebra with a morphism from $B$. -/
structure Under (B : TateDatum.{u, v} R) where
  /-- The algebra. -/
  datum : TateDatum.{u, v} R
  /-- The structure morphism. -/
  hom : GradedDPHom B.algebra datum.algebra
  /-- The structure morphism commutes with the differentials. -/
  comm (a : B.algebra.carrier) : datum.differential (hom.hom a) = hom.hom (B.differential a)

namespace Under

variable {B : TateDatum.{u, v} R}

/-- The algebra $B$ over itself. -/
def refl (B : TateDatum.{u, v} R) : B.Under where
  datum := B
  hom := GradedDPHom.id B.algebra
  comm _ := rfl

/-- The structure morphism of $B$ over itself is the identity. -/
@[simp]
theorem refl_hom_apply (B : TateDatum.{u, v} R) (a : B.algebra.carrier) :
    (refl B).hom.hom a = a :=
  rfl

/-- The boundaries of $B$ over itself are those of $B$. -/
theorem refl_hom_mem_range_iff (B : TateDatum.{u, v} R) {a : B.algebra.carrier} :
    (refl B).hom.hom a ∈ LinearMap.range (refl B).datum.differential ↔
      a ∈ LinearMap.range B.differential :=
  Iff.rfl

/-- Every cycle of $B$ over itself is the image of a cycle of $B$, up to a boundary. -/
theorem exists_sub_refl_hom_mem_range (B : TateDatum.{u, v} R)
    {y : (refl B).datum.algebra.carrier} (hy : y ∈ LinearMap.ker (refl B).datum.differential) :
    ∃ a ∈ LinearMap.ker B.differential,
      y - (refl B).hom.hom a ∈ LinearMap.range (refl B).datum.differential :=
  ⟨y, hy, 0, (map_zero _).trans (sub_self y).symm⟩

/-- The image in an algebra over $B$ of a cycle of $B$. -/
def mapCycle (C : B.Under) {m : ℕ} (z : B.cycles m) : C.datum.cycles m :=
  ⟨C.hom.hom z, mem_cycles_iff.2 ⟨C.hom.map_grade m _ (mem_cycles_iff.1 z.2).1, by
    rw [C.comm, (mem_cycles_iff.1 z.2).2, map_zero]⟩⟩

/-- The image of a cycle $z$ is the image of the element $z$. -/
@[simp]
theorem coe_mapCycle (C : B.Under) {m : ℕ} (z : B.cycles m) :
    (C.mapCycle z : C.datum.algebra.carrier) = C.hom.hom z :=
  rfl

/-- The structure morphism sends cycles to cycles. -/
theorem hom_mem_ker (C : B.Under) {a : B.algebra.carrier}
    (ha : a ∈ LinearMap.ker B.differential) :
    C.hom.hom a ∈ LinearMap.ker C.datum.differential := by
  rw [LinearMap.mem_ker, C.comm, LinearMap.mem_ker.1 ha, map_zero]

/-- The structure morphism sends boundaries to boundaries. -/
theorem hom_mem_range (C : B.Under) {a : B.algebra.carrier}
    (ha : a ∈ LinearMap.range B.differential) :
    C.hom.hom a ∈ LinearMap.range C.datum.differential := by
  obtain ⟨b, rfl⟩ := ha
  exact ⟨C.hom.hom b, C.comm b⟩

/-- Let $D$ be an algebra over $C$.  If $y - c$ is a boundary of $D$ and $c - c'$ a boundary of $C$,
for $y$ in $D$ and $c$, $c'$ in $C$, then $y - c'$ is a boundary of $D$. -/
theorem sub_hom_mem_range_of_sub_mem_range {C : TateDatum.{u, v} R} (D : C.Under)
    {y : D.datum.algebra.carrier} {c c' : C.algebra.carrier}
    (hyc : y - D.hom.hom c ∈ LinearMap.range D.datum.differential)
    (hcc' : c - c' ∈ LinearMap.range C.differential) :
    y - D.hom.hom c' ∈ LinearMap.range D.datum.differential := by
  have hsum := add_mem hyc (D.hom_mem_range hcc')
  rwa [map_sub, sub_add_sub_cancel] at hsum

end Under

variable (B : TateDatum.{u, v} R)

/-! ### One variable -/

/-- The stage of a tower with algebra $B$ and one cycle $z$ of degree $m$, to be killed by the
following step. -/
@[simps]
def singleCycleStage {m : ℕ} (z : B.cycles m) : TateStageData.{u, v} R m where
  datum := B
  kill := PUnit
  value _ := z
  value_mem _ := (mem_cycles_iff.1 z.2).1
  value_cycle _ := (mem_cycles_iff.1 z.2).2

/-- The algebra $B\langle x \mid \partial x = z\rangle$ over $B$, for a cycle $z$
([Avr98, Construction 6.1.1]). -/
noncomputable def adjoinCycle {m : ℕ} (z : B.cycles m) : B.Under where
  datum := tateStepDatum (B.singleCycleStage z)
  hom := tateStepHom (B.singleCycleStage z)
  comm := tateStepHom_differential (B.singleCycleStage z)

/-- The variable $x$ of $B\langle x \mid \partial x = z\rangle$. -/
noncomputable def adjoinCycleVariable {m : ℕ} (z : B.cycles m) :
    (B.adjoinCycle z).datum.algebra.carrier :=
  tateStepGenerator (B.singleCycleStage z) PUnit.unit

/-- The algebra $B\langle x \mid \partial x = z\rangle$ is the extension of $B$ by the variable $x$,
of degree one more than $z$, in the sense of Stacks, Tag 0F4I. -/
theorem isSetVariableExtension_adjoinCycle {m : ℕ} (z : B.cycles m) :
    IsSetVariableExtension B.algebra.grade B.algebra.gamma
      (B.adjoinCycle z).datum.algebra.grade (B.adjoinCycle z).datum.algebra.gamma
      (B.adjoinCycle z).hom.hom (fun _ : PUnit.{max u v + 1} ↦ B.adjoinCycleVariable z) (m + 1)
      m.succ_pos :=
  tateStepHom_isSetVariableExtension (B.singleCycleStage z)

/-- In $B\langle x \mid \partial x = z\rangle$, the differential of $x$ is $z$. -/
theorem differential_adjoinCycleVariable {m : ℕ} (z : B.cycles m) :
    (B.adjoinCycle z).datum.differential (B.adjoinCycleVariable z) = (B.adjoinCycle z).hom.hom z :=
  tateStepGenerator_differential (B.singleCycleStage z) PUnit.unit

/-- The map $B \to B\langle x \mid \partial x = z\rangle$ is injective. -/
theorem adjoinCycle_hom_injective {m : ℕ} (z : B.cycles m) :
    Function.Injective (B.adjoinCycle z).hom.hom :=
  (B.isSetVariableExtension_adjoinCycle z).coefficient_injective

/-- The algebra $C\langle x \mid \partial x = z\rangle$ over $B$, for an algebra $C$ over $B$ and a
cycle $z$ of $B$ ([Avr98, Construction 6.1.1]). -/
noncomputable def Under.adjoin {B : TateDatum.{u, v} R} (C : B.Under) {m : ℕ} (z : B.cycles m) :
    B.Under where
  datum := (C.datum.adjoinCycle (C.mapCycle z)).datum
  hom := (C.datum.adjoinCycle (C.mapCycle z)).hom.comp C.hom
  comm a := ((C.datum.adjoinCycle (C.mapCycle z)).comm _).trans (congrArg _ (C.comm a))

/-- An element of $B$ is a boundary of $C\langle x \mid \partial x = z\rangle$ over $B$ if and only
if its image in $C$ is a boundary of $C\langle x \mid \partial x = z\rangle$ over $C$. -/
theorem Under.adjoin_hom_mem_range_iff {B : TateDatum.{u, v} R} (C : B.Under) {m : ℕ}
    (z : B.cycles m) {a : B.algebra.carrier} :
    (C.adjoin z).hom.hom a ∈ LinearMap.range (C.adjoin z).datum.differential ↔
      (C.datum.adjoinCycle (C.mapCycle z)).hom.hom (C.hom.hom a) ∈
        LinearMap.range (C.datum.adjoinCycle (C.mapCycle z)).datum.differential :=
  Iff.rfl

/-- If $H(B) \to H(C)$ and $H(C) \to H(C\langle x \mid \partial x = z\rangle)$ are surjective, so is
$H(B) \to H(C\langle x \mid \partial x = z\rangle)$. -/
theorem Under.exists_sub_adjoin_hom_mem_range {B : TateDatum.{u, v} R} (C : B.Under) {m : ℕ}
    (z : B.cycles m)
    (hC : ∀ y ∈ LinearMap.ker C.datum.differential, ∃ a ∈ LinearMap.ker B.differential,
      y - C.hom.hom a ∈ LinearMap.range C.datum.differential)
    (hz : ∀ y ∈ LinearMap.ker (C.datum.adjoinCycle (C.mapCycle z)).datum.differential,
      ∃ c ∈ LinearMap.ker C.datum.differential,
        y - (C.datum.adjoinCycle (C.mapCycle z)).hom.hom c ∈
          LinearMap.range (C.datum.adjoinCycle (C.mapCycle z)).datum.differential)
    {y : (C.adjoin z).datum.algebra.carrier}
    (hy : y ∈ LinearMap.ker (C.adjoin z).datum.differential) :
    ∃ a ∈ LinearMap.ker B.differential,
      y - (C.adjoin z).hom.hom a ∈ LinearMap.range (C.adjoin z).datum.differential := by
  obtain ⟨c, hc, hyc⟩ := hz y hy
  obtain ⟨a, ha, hca⟩ := hC c hc
  exact ⟨a, ha,
    (C.datum.adjoinCycle (C.mapCycle z)).sub_hom_mem_range_of_sub_mem_range hyc hca⟩

/-! ### Finitely many variables -/

variable (d : ℕ → ℕ) (z : ∀ j, B.cycles (d j))

/-- The algebra $B\langle x_0, \dots, x_{n-1} \mid \partial x_j = z_j\rangle$ over $B$, for cycles
$z_j$ of degrees $d_j$, obtained by adjoining one variable at a time
([Avr98, Construction 6.1.1]). -/
noncomputable def adjoinCycles : ℕ → B.Under
  | 0 => Under.refl B
  | n + 1 => (adjoinCycles n).adjoin (z n)

/-- Without variables, the algebra is $B$. -/
@[simp]
theorem adjoinCycles_zero : B.adjoinCycles d z 0 = Under.refl B :=
  rfl

/-- The algebra of the stage $n + 1$ is obtained from that of the stage $n$ by adjoining a variable
killing the image of $z_n$. -/
theorem adjoinCycles_succ (n : ℕ) :
    B.adjoinCycles d z (n + 1) = (B.adjoinCycles d z n).adjoin (z n) :=
  rfl

/-- The inclusion $B\langle x_0, \dots, x_{n-1}\rangle \to B\langle x_0, \dots, x_n\rangle$. -/
noncomputable def adjoinCyclesStep (n : ℕ) :
    GradedDPHom (B.adjoinCycles d z n).datum.algebra (B.adjoinCycles d z (n + 1)).datum.algebra :=
  ((B.adjoinCycles d z n).datum.adjoinCycle ((B.adjoinCycles d z n).mapCycle (z n))).hom

/-- The structure morphism of the stage $n + 1$ is that of the stage $n$ followed by the
inclusion. -/
theorem adjoinCycles_succ_hom_apply (n : ℕ) (a : B.algebra.carrier) :
    (B.adjoinCycles d z (n + 1)).hom.hom a =
      (B.adjoinCyclesStep d z n).hom ((B.adjoinCycles d z n).hom.hom a) :=
  rfl

/-- The inclusion of the stage $n$ in the stage $n + 1$ commutes with the differentials. -/
theorem differential_adjoinCyclesStep (n : ℕ)
    (a : (B.adjoinCycles d z n).datum.algebra.carrier) :
    (B.adjoinCycles d z (n + 1)).datum.differential ((B.adjoinCyclesStep d z n).hom a) =
      (B.adjoinCyclesStep d z n).hom ((B.adjoinCycles d z n).datum.differential a) :=
  Under.comm _ a

/-- The inclusion of the stage $n$ in the stage $n + 1$ is injective. -/
theorem adjoinCyclesStep_injective (n : ℕ) :
    Function.Injective (B.adjoinCyclesStep d z n).hom :=
  adjoinCycle_hom_injective _ _

/-- The variable $x_n$ of $B\langle x_0, \dots, x_n \mid \partial x_j = z_j\rangle$. -/
noncomputable def adjoinCyclesVariable (n : ℕ) :
    (B.adjoinCycles d z (n + 1)).datum.algebra.carrier :=
  adjoinCycleVariable _ ((B.adjoinCycles d z n).mapCycle (z n))

/-- The variable $x_n$ has degree $d_n + 1$. -/
theorem adjoinCyclesVariable_mem_grade (n : ℕ) :
    B.adjoinCyclesVariable d z n ∈
      (B.adjoinCycles d z (n + 1)).datum.algebra.grade (d n + 1) :=
  (isSetVariableExtension_adjoinCycle _ ((B.adjoinCycles d z n).mapCycle (z n))).generator_mem
    PUnit.unit

/-- The differential of the variable $x_n$ is $z_n$. -/
theorem differential_adjoinCyclesVariable (n : ℕ) :
    (B.adjoinCycles d z (n + 1)).datum.differential (B.adjoinCyclesVariable d z n) =
      (B.adjoinCycles d z (n + 1)).hom.hom (z n) :=
  differential_adjoinCycleVariable _ ((B.adjoinCycles d z n).mapCycle (z n))

/-! ### Infinitely many variables -/

/-- The colimit $B\langle x_0, x_1, \dots\rangle$ has a differential which restricts to that of
every finite stage and is compatible with the degrees and the divided powers. -/
private theorem exists_adjoinAllCyclesDifferential :
    ∃ D : (chainColimit (fun n ↦ (B.adjoinCycles d z n).datum.algebra)
        (B.adjoinCyclesStep d z)).carrier →ₗ[R]
        (chainColimit (fun n ↦ (B.adjoinCycles d z n).datum.algebra)
          (B.adjoinCyclesStep d z)).carrier,
      (∀ (n : ℕ) (x : (B.adjoinCycles d z n).datum.algebra.carrier),
        D ((chainColimitInclusion _ (B.adjoinCyclesStep d z) n).hom x) =
          (chainColimitInclusion _ (B.adjoinCyclesStep d z) n).hom
            ((B.adjoinCycles d z n).datum.differential x)) ∧
      IsDifferentialGradedAlgebra (chainColimit _ (B.adjoinCyclesStep d z)).grade D ∧
        IsCompatibleWithDifferential (chainColimit _ (B.adjoinCyclesStep d z)).gamma D :=
  exists_chainColimitDifferential (fun n ↦ (B.adjoinCycles d z n).datum.algebra)
    (B.adjoinCyclesStep d z) (fun n ↦ (B.adjoinCycles d z n).datum.differential)
    (fun n ↦ (B.adjoinCycles d z n).datum.dga) (fun n ↦ (B.adjoinCycles d z n).datum.compatible)
    (B.differential_adjoinCyclesStep d z) (B.adjoinCyclesStep_injective d z)

/-- The algebra $B\langle x_0, x_1, \dots \mid \partial x_j = z_j\rangle$ over $B$, for a sequence
of cycles $z_j$ of degrees $d_j$: the colimit of the algebras
$B\langle x_0, \dots, x_{n-1}\rangle$. -/
noncomputable def adjoinAllCycles : B.Under where
  datum :=
    { algebra := chainColimit (fun n ↦ (B.adjoinCycles d z n).datum.algebra)
        (B.adjoinCyclesStep d z)
      differential := (B.exists_adjoinAllCyclesDifferential d z).choose
      dga := (B.exists_adjoinAllCyclesDifferential d z).choose_spec.2.1
      compatible := (B.exists_adjoinAllCyclesDifferential d z).choose_spec.2.2 }
  hom := chainColimitInclusion (fun n ↦ (B.adjoinCycles d z n).datum.algebra)
    (B.adjoinCyclesStep d z) 0
  comm := (B.exists_adjoinAllCyclesDifferential d z).choose_spec.1 0

/-- The map $B\langle x_0, \dots, x_{n-1}\rangle \to B\langle x_0, x_1, \dots\rangle$. -/
noncomputable def adjoinAllCyclesInclusion (n : ℕ) :
    GradedDPHom (B.adjoinCycles d z n).datum.algebra (B.adjoinAllCycles d z).datum.algebra :=
  chainColimitInclusion (fun n ↦ (B.adjoinCycles d z n).datum.algebra) (B.adjoinCyclesStep d z) n

/-- The maps from the finite stages commute with the differentials. -/
theorem differential_adjoinAllCyclesInclusion (n : ℕ)
    (x : (B.adjoinCycles d z n).datum.algebra.carrier) :
    (B.adjoinAllCycles d z).datum.differential ((B.adjoinAllCyclesInclusion d z n).hom x) =
      (B.adjoinAllCyclesInclusion d z n).hom ((B.adjoinCycles d z n).datum.differential x) :=
  (B.exists_adjoinAllCyclesDifferential d z).choose_spec.1 n x

/-- The maps from the finite stages are injective. -/
theorem adjoinAllCyclesInclusion_injective (n : ℕ) :
    Function.Injective (B.adjoinAllCyclesInclusion d z n).hom :=
  chainColimitInclusion_injective _ _ (B.adjoinCyclesStep_injective d z) n

/-- Every element of $B\langle x_0, x_1, \dots\rangle$ comes from a finite stage. -/
theorem exists_adjoinAllCyclesInclusion_eq (x : (B.adjoinAllCycles d z).datum.algebra.carrier) :
    ∃ (n : ℕ) (y : (B.adjoinCycles d z n).datum.algebra.carrier),
      (B.adjoinAllCyclesInclusion d z n).hom y = x :=
  chainColimit_exists_stage _ (B.adjoinCyclesStep d z) x

/-- The map from the stage $n$ is the inclusion in the stage $n + 1$ followed by the map from the
stage $n + 1$. -/
theorem adjoinAllCyclesInclusion_step (n : ℕ)
    (x : (B.adjoinCycles d z n).datum.algebra.carrier) :
    (B.adjoinAllCyclesInclusion d z (n + 1)).hom ((B.adjoinCyclesStep d z n).hom x) =
      (B.adjoinAllCyclesInclusion d z n).hom x :=
  chainColimitInclusion_step _ (B.adjoinCyclesStep d z) n x

/-- The structure morphism of the colimit is that of any finite stage followed by the map from the
stage. -/
theorem adjoinAllCyclesInclusion_hom_apply (n : ℕ) (a : B.algebra.carrier) :
    (B.adjoinAllCyclesInclusion d z n).hom ((B.adjoinCycles d z n).hom.hom a) =
      (B.adjoinAllCycles d z).hom.hom a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [adjoinCycles_succ_hom_apply, adjoinAllCyclesInclusion_step, ih]

/-- In $B\langle x_0, x_1, \dots \mid \partial x_j = z_j\rangle$, the differential of the variable
$x_n$ is $z_n$. -/
theorem differential_adjoinAllCyclesInclusion_variable (n : ℕ) :
    (B.adjoinAllCycles d z).datum.differential
        ((B.adjoinAllCyclesInclusion d z (n + 1)).hom (B.adjoinCyclesVariable d z n)) =
      (B.adjoinAllCycles d z).hom.hom (z n) := by
  rw [differential_adjoinAllCyclesInclusion, differential_adjoinCyclesVariable,
    adjoinAllCyclesInclusion_hom_apply]

/-- An element of the finite stage $n$ is a cycle if its image in
$B\langle x_0, x_1, \dots\rangle$ is a cycle. -/
theorem mem_ker_of_adjoinAllCyclesInclusion_mem_ker {n : ℕ}
    {y : (B.adjoinCycles d z n).datum.algebra.carrier}
    (hy : (B.adjoinAllCyclesInclusion d z n).hom y ∈
      LinearMap.ker (B.adjoinAllCycles d z).datum.differential) :
    y ∈ LinearMap.ker (B.adjoinCycles d z n).datum.differential := by
  refine LinearMap.mem_ker.2 (B.adjoinAllCyclesInclusion_injective d z n ?_)
  rw [← differential_adjoinAllCyclesInclusion, LinearMap.mem_ker.1 hy, map_zero]

/-- The image in $B\langle x_0, x_1, \dots\rangle$ of a boundary of a finite stage is a boundary. -/
theorem adjoinAllCyclesInclusion_mem_range {n : ℕ}
    {y : (B.adjoinCycles d z n).datum.algebra.carrier}
    (hy : y ∈ LinearMap.range (B.adjoinCycles d z n).datum.differential) :
    (B.adjoinAllCyclesInclusion d z n).hom y ∈
      LinearMap.range (B.adjoinAllCycles d z).datum.differential := by
  obtain ⟨b, rfl⟩ := hy
  exact ⟨_, B.differential_adjoinAllCyclesInclusion d z n b⟩

/-- An element of $B$ is a boundary of $B\langle x_0, x_1, \dots\rangle$ if and only if it is a
boundary of a finite stage. -/
theorem adjoinAllCycles_hom_mem_range_iff_exists {a : B.algebra.carrier} :
    (B.adjoinAllCycles d z).hom.hom a ∈
        LinearMap.range (B.adjoinAllCycles d z).datum.differential ↔
      ∃ n, (B.adjoinCycles d z n).hom.hom a ∈
        LinearMap.range (B.adjoinCycles d z n).datum.differential := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨n, y, rfl⟩ := B.exists_adjoinAllCyclesInclusion_eq d z x
    refine ⟨n, y, B.adjoinAllCyclesInclusion_injective d z n ?_⟩
    rw [← differential_adjoinAllCyclesInclusion, hx, adjoinAllCyclesInclusion_hom_apply]
  · rintro ⟨n, hn⟩
    rw [← B.adjoinAllCyclesInclusion_hom_apply d z n]
    exact B.adjoinAllCyclesInclusion_mem_range d z hn

end TateDatum

end DividedPowers.TateResolution
