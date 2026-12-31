/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/TateTower.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.ChainPresentation
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZeroGrading
public import Preliminaries.DividedPowerAlgebra.TateResolution.DividedPowerTower
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableDifferential
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableLowDegree

/-!
# Tate's sequence of extensions

The $(n + 1)$-st step of Tate's construction adjoins to an algebra $B_n$ a variable of degree
$n + 1$ for every cycle of degree $n$, with this cycle as its boundary; in degree $0$ the cycles
are the elements of an ideal $I$ of the base $P$. The colimit is acyclic in positive degrees, and
its homology in degree $0$ is $P/I$.

## Main definitions

* `DividedPowers.TateResolution.TateDatum`: a graded algebra with divided powers and a compatible
  differential.
* `DividedPowers.TateResolution.tateStage`: the sequence, with `tateAlgebra`, `tateDifferential`,
  `tateStep`, `tateIndex`, `tateCycle` and `tateGenerator`.
* `DividedPowers.TateResolution.tateBase`: the base given by $P$ and $I$.
* `DividedPowers.TateResolution.tateColimit`: the colimit.

## Main results

* `DividedPowers.TateResolution.exists_tateStep`: one step of the construction.
* `DividedPowers.TateResolution.exists_tateColimit_boundary_of_cycle`: the colimit is acyclic in
  positive degrees.
* `DividedPowers.TateResolution.mem_tateColimit_grade_zero_iff`: its part of degree $0$ is $P$.

## References

* [Stacks Project, Tag 09PM](https://stacks.math.columbia.edu/tag/09PM)
* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v y

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

/-- A graded algebra with divided powers and a differential that is compatible with them. -/
structure TateDatum (R : Type u) [CommRing R] where
  /-- The graded algebra with divided powers. -/
  algebra : GradedDPAlgebra.{u, max u v} R
  /-- The differential. -/
  differential : algebra.carrier →ₗ[R] algebra.carrier
  /-- It makes the algebra a differential graded algebra. -/
  dga : IsDifferentialGradedAlgebra algebra.grade differential
  /-- It is compatible with the divided powers. -/
  compatible : IsCompatibleWithDifferential algebra.gamma differential

attribute [local instance] TateDatum.dga TateDatum.compatible

section Zero

variable {R : Type u} [CommRing R]

/-- A graded algebra with divided powers and the differential zero. -/
def tateDatumOfZeroDifferential (A : GradedDPAlgebra.{u, max u v} R) :
    TateDatum.{u, v} R where
  algebra := A
  differential := 0
  dga :=
    { d_grade_zero := fun _ ↦ rfl
      d_mem := fun _ ↦ Submodule.zero_mem _
      d_sq_zero := fun _ ↦ rfl
      leibniz := fun _ _ ↦ by simp }
  compatible := { d_dpow := fun _ _ ↦ by simp }

end Zero

section Step

variable {R : Type u} [CommRing R]

/-- Let $B$ have a compatible differential and let $c_j$, $j \in J$, be cycles of degree $e$. Then
there is an extension $C$ of $B$ by variables $T_j$ of degree $e + 1$ with a compatible differential
that extends the one of $B$ and satisfies $d(T_j) = c_j$. -/
theorem exists_tateStep (B : TateDatum.{u, v} R) (J : Type (max u v)) (e : ℕ)
    (ev : J → B.algebra.carrier) (hev : ∀ j : J, ev j ∈ B.algebra.grade e)
    (hcycle : ∀ j : J, B.differential (ev j) = 0) :
    ∃ (C : TateDatum.{u, v} R) (ι : GradedDPHom B.algebra C.algebra)
      (T : J → C.algebra.carrier),
      IsSetVariableExtension B.algebra.grade B.algebra.gamma C.algebra.grade C.algebra.gamma
          ι.hom T (e + 1) e.succ_pos ∧
        (∀ a : B.algebra.carrier, C.differential (ι.hom a) = ι.hom (B.differential a)) ∧
        (∀ j : J, C.differential (T j) = ι.hom (ev j)) := by
  obtain ⟨C, ι, T, hC, -⟩ :=
    exists_setVariableExtension_bundled.{u, max u v, max u v} B.algebra J (e + 1) e.succ_pos
  obtain ⟨D, hD, -⟩ := existsUnique_differential_setVariableExtension B.algebra.grade
    B.algebra.gamma C.grade C.gamma ι.hom T (e + 1) e.succ_pos hC B.differential ev hev hcycle
  exact ⟨⟨C, D, hD.1, hD.2.2.2⟩, ι, T, hC, hD.2.1, hD.2.2.1⟩

end Step

section Tower

variable {R : Type u} [CommRing R]

/-- A graded algebra with divided powers and compatible differential, and a family of cycles of
degree $n$ to be killed. -/
structure TateStageData (R : Type u) [CommRing R] (n : ℕ) where
  /-- The algebra with its divided powers and differential. -/
  datum : TateDatum.{u, v} R
  /-- The index set of the cycles. -/
  kill : Type (max u v)
  /-- The cycles as elements of the algebra. -/
  value : kill → datum.algebra.carrier
  /-- They have degree $n$. -/
  value_mem : ∀ j : kill, value j ∈ datum.algebra.grade n
  /-- They are cycles. -/
  value_cycle : ∀ j : kill, datum.differential (value j) = 0

/-- The extension that kills the given cycles. -/
noncomputable def tateStepDatum {n : ℕ} (B : TateStageData.{u, v} R n) :
    TateDatum.{u, v} R :=
  (exists_tateStep B.datum B.kill n B.value B.value_mem B.value_cycle).choose

/-- The inclusion into this extension. -/
noncomputable def tateStepHom {n : ℕ} (B : TateStageData.{u, v} R n) :
    GradedDPHom B.datum.algebra (tateStepDatum B).algebra :=
  (exists_tateStep B.datum B.kill n B.value B.value_mem B.value_cycle).choose_spec.choose

/-- The variables of this extension. -/
noncomputable def tateStepGenerator {n : ℕ} (B : TateStageData.{u, v} R n) :
    B.kill → (tateStepDatum B).algebra.carrier :=
  (exists_tateStep B.datum B.kill n B.value
    B.value_mem B.value_cycle).choose_spec.choose_spec.choose

/-- The step is an extension by variables of degree $n + 1$. -/
theorem tateStepHom_isSetVariableExtension {n : ℕ} (B : TateStageData.{u, v} R n) :
    IsSetVariableExtension B.datum.algebra.grade B.datum.algebra.gamma
      (tateStepDatum B).algebra.grade (tateStepDatum B).algebra.gamma
      (tateStepHom B).hom (tateStepGenerator B) (n + 1) n.succ_pos :=
  (exists_tateStep B.datum B.kill n B.value
    B.value_mem B.value_cycle).choose_spec.choose_spec.choose_spec.1

/-- The inclusion commutes with the differentials. -/
theorem tateStepHom_differential {n : ℕ} (B : TateStageData.{u, v} R n)
    (a : B.datum.algebra.carrier) :
    (tateStepDatum B).differential ((tateStepHom B).hom a) =
      (tateStepHom B).hom (B.datum.differential a) :=
  (exists_tateStep B.datum B.kill n B.value
    B.value_mem B.value_cycle).choose_spec.choose_spec.choose_spec.2.1 a

/-- The boundary of a variable is the cycle that it kills. -/
theorem tateStepGenerator_differential {n : ℕ} (B : TateStageData.{u, v} R n)
    (j : B.kill) :
    (tateStepDatum B).differential (tateStepGenerator B j) = (tateStepHom B).hom (B.value j) :=
  (exists_tateStep B.datum B.kill n B.value
    B.value_mem B.value_cycle).choose_spec.choose_spec.choose_spec.2.2 j

/-- The extension with the family of all cycles of degree $n + 1$. -/
noncomputable def tateNext {n : ℕ} (B : TateStageData.{u, v} R n) :
    TateStageData.{u, v} R (n + 1) where
  datum := tateStepDatum B
  kill := {a : (tateStepDatum B).algebra.carrier //
    a ∈ (tateStepDatum B).algebra.grade (n + 1) ∧ (tateStepDatum B).differential a = 0}
  value := Subtype.val
  value_mem := fun j ↦ j.2.1
  value_cycle := fun j ↦ j.2.2

/-- The $n$-th algebra of the sequence, with the cycles of degree $n$ to be killed. -/
noncomputable def tateStage (A₀ : TateStageData.{u, v} R 0) :
    (n : ℕ) → TateStageData.{u, v} R n
  | 0 => A₀
  | n + 1 => tateNext (tateStage A₀ n)

variable (A₀ : TateStageData.{u, v} R 0)

/-- The $n$-th algebra of the sequence. This and the next three are abbreviations so that the fields
of `tateStage` are found. -/
noncomputable abbrev tateAlgebra (n : ℕ) : GradedDPAlgebra.{u, max u v} R :=
  (tateStage A₀ n).datum.algebra

/-- The differential of the $n$-th algebra. -/
noncomputable abbrev tateDifferential (n : ℕ) :
    (tateAlgebra A₀ n).carrier →ₗ[R] (tateAlgebra A₀ n).carrier :=
  (tateStage A₀ n).datum.differential

/-- The index set of the variables of degree $n + 1$. -/
abbrev tateIndex (n : ℕ) : Type (max u v) := (tateStage A₀ n).kill

/-- The cycle of degree $n$ that a variable kills. -/
noncomputable abbrev tateCycle (n : ℕ) (j : tateIndex A₀ n) :
    (tateAlgebra A₀ n).carrier := (tateStage A₀ n).value j

/-- The inclusion of the $n$-th algebra into the next one. -/
noncomputable def tateStep (n : ℕ) :
    GradedDPHom (tateAlgebra A₀ n) (tateAlgebra A₀ (n + 1)) :=
  tateStepHom (tateStage A₀ n)

/-- The variables of degree $n + 1$ in the $(n + 1)$-st algebra. -/
noncomputable def tateGenerator (n : ℕ) (j : tateIndex A₀ n) :
    (tateAlgebra A₀ (n + 1)).carrier :=
  tateStepGenerator (tateStage A₀ n) j

/-- The $n$-th step is an extension by variables of degree $n + 1$. -/
theorem tateStage_isSetVariableExtension (n : ℕ) :
    IsSetVariableExtension (tateAlgebra A₀ n).grade (tateAlgebra A₀ n).gamma
      (tateAlgebra A₀ (n + 1)).grade (tateAlgebra A₀ (n + 1)).gamma
      (tateStep A₀ n).hom (tateGenerator A₀ n) (n + 1) n.succ_pos :=
  tateStepHom_isSetVariableExtension (tateStage A₀ n)

/-- The steps commute with the differentials. -/
theorem tateStep_differential (n : ℕ) (a : (tateAlgebra A₀ n).carrier) :
    tateDifferential A₀ (n + 1) ((tateStep A₀ n).hom a) =
      (tateStep A₀ n).hom (tateDifferential A₀ n a) :=
  tateStepHom_differential (tateStage A₀ n) a

/-- The boundary of a variable is the cycle that it kills. -/
theorem tateGenerator_differential (n : ℕ) (j : tateIndex A₀ n) :
    tateDifferential A₀ (n + 1) (tateGenerator A₀ n j) =
      (tateStep A₀ n).hom (tateCycle A₀ n j) :=
  tateStepGenerator_differential (tateStage A₀ n) j

/-- The cycles of the $n$-th algebra to be killed have degree $n$. -/
theorem tateCycle_mem (n : ℕ) (j : tateIndex A₀ n) :
    tateCycle A₀ n j ∈ (tateAlgebra A₀ n).grade n :=
  (tateStage A₀ n).value_mem j

/-- Every cycle of degree $n + 1$ of the $(n + 1)$-st algebra is among those to be killed. -/
theorem exists_tateCycle_eq (n : ℕ) {a : (tateAlgebra A₀ (n + 1)).carrier}
    (ha : a ∈ (tateAlgebra A₀ (n + 1)).grade (n + 1))
    (hda : tateDifferential A₀ (n + 1) a = 0) :
    ∃ j : tateIndex A₀ (n + 1), tateCycle A₀ (n + 1) j = a :=
  ⟨⟨a, ha, hda⟩, rfl⟩

/-- The $n$-th algebra is a differential graded algebra. -/
theorem tateDga (n : ℕ) :
    IsDifferentialGradedAlgebra (tateAlgebra A₀ n).grade (tateDifferential A₀ n) :=
  (tateStage A₀ n).datum.dga

/-- The divided powers of the $n$-th algebra are compatible with its differential. -/
theorem tateCompatible (n : ℕ) :
    IsCompatibleWithDifferential (tateAlgebra A₀ n).gamma (tateDifferential A₀ n) :=
  (tateStage A₀ n).datum.compatible

/-- The steps are injective. -/
theorem tateStep_injective (n : ℕ) : Function.Injective (tateStep A₀ n).hom :=
  (tateStage_isSetVariableExtension A₀ n).coefficient_injective

/-- The variables of the $n$-th step have degree $n + 1$. -/
theorem tateGenerator_mem (n : ℕ) (j : tateIndex A₀ n) :
    tateGenerator A₀ n j ∈ (tateAlgebra A₀ (n + 1)).grade (n + 1) :=
  (tateStage_isSetVariableExtension A₀ n).generator_mem j

end Tower

section Base

variable {R : Type u} [CommRing R] (P : Type (max u v)) [CommRing P] [Algebra R P]

/-- The base of the sequence: a commutative algebra $P$ in degree $0$, with the elements of an ideal
$I$ to be killed. -/
noncomputable def tateBase (I : Ideal P) : TateStageData.{u, v} R 0 where
  datum := tateDatumOfZeroDifferential (degreeZeroDPAlgebra R P)
  kill := {p : P // p ∈ I}
  value := Subtype.val
  value_mem := fun _ ↦ mem_degreeZeroGrade_zero R P _
  value_cycle := fun _ ↦ rfl

/-- The cycles of the base to be killed are the elements of $I$. -/
theorem exists_tateBase_cycle_eq (I : Ideal P) {p : P} (hp : p ∈ I) :
    ∃ j : tateIndex (tateBase (R := R) P I) 0, tateCycle (tateBase (R := R) P I) 0 j = p :=
  ⟨⟨p, hp⟩, rfl⟩

end Base

section Colimit

variable {R : Type u} [CommRing R] (A₀ : TateStageData.{u, v} R 0)

/-- The colimit of the sequence. This and the next two are abbreviations so that the lemmas on
colimits of sequences apply. -/
noncomputable abbrev tateColimit : GradedDPAlgebra.{u, max u v} R :=
  chainColimit (tateAlgebra A₀) (tateStep A₀)

/-- The homomorphism from the $n$-th algebra to the colimit. -/
noncomputable abbrev tateInclusion (n : ℕ) :
    GradedDPHom (tateAlgebra A₀ n) (tateColimit A₀) :=
  chainColimitInclusion (tateAlgebra A₀) (tateStep A₀) n

/-- The homomorphism from the base to the colimit. -/
noncomputable abbrev tateCoefficient :
    GradedDPHom (tateAlgebra A₀ 0) (tateColimit A₀) :=
  tateInclusion A₀ 0

/-- The variables of degree $n + 1$ in the colimit. -/
noncomputable def tateVariable (n : ℕ) (j : tateIndex A₀ n) : (tateColimit A₀).carrier :=
  (tateInclusion A₀ (n + 1)).hom (tateGenerator A₀ n j)

/-- The variables have their degrees. -/
theorem tateVariable_mem (n : ℕ) (j : tateIndex A₀ n) :
    tateVariable A₀ n j ∈ (tateColimit A₀).grade (n + 1) :=
  (tateInclusion A₀ (n + 1)).map_grade (n + 1) _ (tateGenerator_mem A₀ n j)

/-- The homomorphisms to the colimit are injective. -/
theorem tateInclusion_injective (n : ℕ) :
    Function.Injective (tateInclusion A₀ n).hom :=
  chainColimitInclusion_injective (tateAlgebra A₀) (tateStep A₀) (tateStep_injective A₀) n

/-- Every element of degree $m$ of the colimit comes from an element of degree $m$ of the $m$-th
algebra. -/
theorem exists_tateInclusion_eq_of_mem_grade (m : ℕ)
    {x : (tateColimit A₀).carrier} (hx : x ∈ (tateColimit A₀).grade m) :
    ∃ y : (tateAlgebra A₀ m).carrier, y ∈ (tateAlgebra A₀ m).grade m ∧
      (tateInclusion A₀ m).hom y = x :=
  exists_chainColimitInclusion_eq_of_mem_grade (tateAlgebra A₀) (tateStep A₀)
    (tateGenerator A₀) (tateStage_isSetVariableExtension A₀) m hx

private theorem exists_tateColimit_boundary_of_index
    (D : (tateColimit A₀).carrier →ₗ[R] (tateColimit A₀).carrier)
    (hD : ∀ (n : ℕ) (x : (tateAlgebra A₀ n).carrier),
      D ((tateInclusion A₀ n).hom x) = (tateInclusion A₀ n).hom (tateDifferential A₀ n x))
    (n : ℕ) (j : tateIndex A₀ n) :
    ∃ b : (tateColimit A₀).carrier, b ∈ (tateColimit A₀).grade (n + 1) ∧
      D b = (tateInclusion A₀ n).hom (tateCycle A₀ n j) :=
  ⟨tateVariable A₀ n j, tateVariable_mem A₀ n j, by
    rw [tateVariable, hD, tateGenerator_differential,
      chainColimitInclusion_step (tateAlgebra A₀) (tateStep A₀) n]⟩

/-- If $D$ extends the differentials to the colimit, then every cycle of degree $n + 1$ is the
boundary of an element of degree $n + 2$. -/
theorem exists_tateColimit_boundary_of_cycle
    (D : (tateColimit A₀).carrier →ₗ[R] (tateColimit A₀).carrier)
    (hD : ∀ (n : ℕ) (x : (tateAlgebra A₀ n).carrier),
      D ((tateInclusion A₀ n).hom x) = (tateInclusion A₀ n).hom (tateDifferential A₀ n x))
    (n : ℕ) {a : (tateColimit A₀).carrier} (ha : a ∈ (tateColimit A₀).grade (n + 1))
    (hda : D a = 0) :
    ∃ b : (tateColimit A₀).carrier, b ∈ (tateColimit A₀).grade (n + 2) ∧ D b = a := by
  obtain ⟨y, hy, hya⟩ := exists_tateInclusion_eq_of_mem_grade A₀ (n + 1) ha
  have hdy : tateDifferential A₀ (n + 1) y = 0 := by
    refine tateInclusion_injective A₀ (n + 1) ?_
    rw [← hD (n + 1) y, hya, hda, map_zero]
  obtain ⟨j, hj⟩ := exists_tateCycle_eq A₀ n hy hdy
  rw [← hya, ← hj]
  exact exists_tateColimit_boundary_of_index A₀ D hD (n + 1) j

/-- If $D$ extends the differentials to the colimit, then the cycles of the base to be killed are
boundaries of elements of degree $1$. -/
theorem exists_tateColimit_boundary_of_base
    (D : (tateColimit A₀).carrier →ₗ[R] (tateColimit A₀).carrier)
    (hD : ∀ (n : ℕ) (x : (tateAlgebra A₀ n).carrier),
      D ((tateInclusion A₀ n).hom x) = (tateInclusion A₀ n).hom (tateDifferential A₀ n x))
    (j : tateIndex A₀ 0) :
    ∃ b : (tateColimit A₀).carrier, b ∈ (tateColimit A₀).grade 1 ∧
      D b = (tateCoefficient A₀).hom (tateCycle A₀ 0 j) :=
  exists_tateColimit_boundary_of_index A₀ D hD 0 j

/-- A homomorphism from the base to $E$ and elements of $E$ of the degrees of the variables give a
homomorphism from the colimit to $E$ that extends it and has the given values at the variables. -/
theorem tateColimit_exists_gradedDPHom (E : GradedDPAlgebra.{u, y} R)
    (g : GradedDPHom (tateAlgebra A₀ 0) E) (t : (n : ℕ) → tateIndex A₀ n → E.carrier)
    (ht : ∀ (n : ℕ) (j : tateIndex A₀ n), t n j ∈ E.grade (n + 1)) :
    ∃ F : GradedDPHom (tateColimit A₀) E,
      (∀ a : (tateAlgebra A₀ 0).carrier, F.hom ((tateCoefficient A₀).hom a) = g.hom a) ∧
        (∀ (n : ℕ) (j : tateIndex A₀ n), F.hom (tateVariable A₀ n j) = t n j) :=
  chainColimit_exists_gradedDPHom (tateAlgebra A₀) (tateStep A₀) (tateIndex A₀)
    (tateGenerator A₀) (fun n ↦ n + 1) (fun n ↦ n.succ_pos)
    (tateStage_isSetVariableExtension A₀) E g t ht

end Colimit

section BaseColimit

variable {R : Type u} [CommRing R] (P : Type (max u v)) [CommRing P] [Algebra R P]
  (I : Ideal P)

/-- The part of degree $0$ of the colimit is $P$. -/
theorem mem_tateColimit_grade_zero_iff
    (x : (tateColimit (tateBase (R := R) P I)).carrier) :
    x ∈ (tateColimit (tateBase (R := R) P I)).grade 0 ↔
      ∃ p : P, (tateCoefficient (tateBase (R := R) P I)).hom p = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
  · obtain ⟨y, -, hyx⟩ := exists_tateInclusion_eq_of_mem_grade (tateBase (R := R) P I) 0 hx
    exact ⟨y, hyx⟩
  · exact hp ▸ (tateCoefficient (tateBase (R := R) P I)).map_grade 0 p
      (mem_degreeZeroGrade_zero R P p)

end BaseColimit

end DividedPowers.TateResolution
