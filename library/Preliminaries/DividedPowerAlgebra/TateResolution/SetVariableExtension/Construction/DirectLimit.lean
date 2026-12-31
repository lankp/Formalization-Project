/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableExtension/Construction/
DirectLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable
import all Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable

/-!
# Direct limits of graded algebras with divided powers

The direct limit of graded algebras with divided powers over a nonempty directed preorder is a
graded algebra with divided powers. The algebra on a set $J$ of variables of prescribed positive
degrees is the direct limit of the algebras on the finite subsets of $J$.

## Main definitions

* `DividedPowers.TateResolution.gradedDirectLimit`: the direct limit.
* `DividedPowers.TateResolution.gradedDirectLimitInclusion`: its structure maps.

## Main results

* `DividedPowers.TateResolution.gradedDirectLimit_existsUnique_lift`: the universal property.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w z

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

section GradedDirectLimit

open scoped DirectSum

variable {R : Type u} [CommRing R] {I : Type w} [Preorder I] [IsDirectedOrder I] [Nonempty I]
  (B : I → GradedDPAlgebra.{u, v} R) (f : ∀ S T : I, S ≤ T → GradedDPHom (B S) (B T))
  [DirectedSystem (fun S ↦ (B S).carrier) (fun S T h ↦ (f S T h).hom)]

/-- The direct limit of the underlying algebras. It is an `abbrev` so that Mathlib's algebra
structure applies. -/
abbrev gradedLimitCarrier :=
  DirectLimit (fun S ↦ (B S).carrier) (fun S T h ↦ (f S T h).hom)

/-- The structure map of a stage. It is an `abbrev` so that the lemmas on direct limits apply. -/
noncomputable abbrev gradedLimitInclusion (S : I) :
    (B S).carrier →ₐ[R] gradedLimitCarrier B f :=
  DirectLimit.Algebra.of _ (fun S T h ↦ (f S T h).hom) S

/-- The structure maps commute with the transition maps. -/
theorem gradedLimitInclusion_map
    {S T : I} (h : S ≤ T) (x : (B S).carrier) :
    gradedLimitInclusion B f T ((f S T h).hom x) = gradedLimitInclusion B f S x :=
  DirectLimit.Algebra.of_f (f := fun S T h ↦ (f S T h).hom) h x

/-- An element of the direct limit is homogeneous of degree $m$ if it comes from a homogeneous
element of degree $m$ of a stage. -/
noncomputable def gradedLimitGrade (m : ℕ) :
    Submodule R (gradedLimitCarrier B f) where
  carrier := {x | ∃ S y, y ∈ (B S).grade m ∧ gradedLimitInclusion B f S y = x}
  zero_mem' := ⟨Classical.arbitrary I, 0, Submodule.zero_mem _, map_zero _⟩
  add_mem' := by
    rintro x y ⟨S, a, ha, rfl⟩ ⟨T, b, hb, rfl⟩
    classical
    obtain ⟨U, hSU, hTU⟩ := exists_ge_ge S T
    refine ⟨U, (f S U hSU).hom a + (f T U hTU).hom b,
      Submodule.add_mem _ ((f ..).map_grade m a ha) ((f ..).map_grade m b hb), ?_⟩
    rw [map_add, gradedLimitInclusion_map, gradedLimitInclusion_map]
  smul_mem' := by
    rintro r x ⟨S, a, ha, rfl⟩
    exact ⟨S, r • a, Submodule.smul_mem _ r ha, map_smul _ r a⟩

/-- The structure maps preserve degrees. -/
theorem gradedLimitInclusion_mem
    (S : I) (m : ℕ) (x : (B S).carrier)
    (hx : x ∈ (B S).grade m) : gradedLimitInclusion B f S x ∈ gradedLimitGrade B f m :=
  ⟨S, x, hx, rfl⟩

private noncomputable def stageDecompose (S : I) :
    (B S).carrier →+ ⨁ m, gradedLimitGrade B f m :=
  (DirectSum.map fun m ↦ (((gradedLimitInclusion B f S).toLinearMap.restrict
    (gradedLimitInclusion_mem B f S m)).toAddMonoidHom :
      (B S).grade m →+ gradedLimitGrade B f m)).comp
    (DirectSum.decomposeAddEquiv (B S).grade).toAddMonoidHom

private theorem stageDecompose_of_mem {S : I} {m : ℕ} {x : (B S).carrier}
    (hx : x ∈ (B S).grade m) :
    stageDecompose B f S x = DirectSum.of (fun m ↦ gradedLimitGrade B f m) m
      ⟨gradedLimitInclusion B f S x, gradedLimitInclusion_mem B f S m x hx⟩ := by
  change DirectSum.map _ (DirectSum.decompose (B S).grade x) = _
  rw [DirectSum.decompose_of_mem _ hx]
  exact DirectSum.map_of _ m _

private theorem stageDecompose_map (S T : I) (h : S ≤ T) (x : (B S).carrier) :
    stageDecompose B f S x = stageDecompose B f T ((f S T h).hom x) := by
  induction x using DirectSum.Decomposition.inductionOn (B S).grade with
  | zero => simp only [map_zero]
  | @homogeneous m x =>
    rw [stageDecompose_of_mem B f x.property,
      stageDecompose_of_mem B f ((f S T h).map_grade m x x.property)]
    exact congrArg _ (Subtype.ext (gradedLimitInclusion_map B f h x).symm)
  | add x y hx hy => simp only [map_add, hx, hy]

private noncomputable def limitDecompose :
    gradedLimitCarrier B f →+ ⨁ m, gradedLimitGrade B f m where
  toFun := DirectLimit.lift (fun S T h ↦ (f S T h).hom) (fun S x ↦ stageDecompose B f S x)
    (stageDecompose_map B f)
  map_zero' := DirectLimit.lift_zero (stageDecompose B f) (stageDecompose_map B f)
  map_add' := DirectLimit.lift_add (stageDecompose B f) (stageDecompose_map B f)

private theorem coe_stageDecompose (S : I) (x : (B S).carrier) :
    DirectSum.coeAddMonoidHom (gradedLimitGrade B f) (stageDecompose B f S x) =
      gradedLimitInclusion B f S x := by
  induction x using DirectSum.Decomposition.inductionOn (B S).grade with
  | zero => simp only [map_zero]
  | homogeneous x =>
    rw [stageDecompose_of_mem B f x.property]
    exact DirectSum.coeAddMonoidHom_of _ _ _
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem gradedLimitGrade_isInternal : DirectSum.IsInternal (gradedLimitGrade B f) := by
  let := DirectSum.Decomposition.ofAddHom (gradedLimitGrade B f) (limitDecompose B f)
    (AddMonoidHom.ext fun x ↦ by
      induction x using DirectLimit.induction (fun S T h ↦ (f S T h).hom) with
      | ih S x => exact coe_stageDecompose B f S x)
    (DirectSum.addHom_ext fun m x ↦ by
      obtain ⟨_, S, a, ha, rfl⟩ := x
      rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
      exact stageDecompose_of_mem B f ha)
  exact DirectSum.Decomposition.isInternal _

/-- The direct limit of graded algebras with divided powers is a graded algebra. -/
@[instance_reducible] noncomputable def gradedLimitGradedAlgebra :
    GradedAlgebra (gradedLimitGrade B f) where
  __ := (show DirectSum.IsInternal (gradedLimitGrade B f) by
    exact gradedLimitGrade_isInternal B f).chooseDecomposition
  one_mem := ⟨Classical.arbitrary I, 1, SetLike.GradedOne.one_mem, map_one _⟩
  mul_mem := by
    rintro m n x y ⟨S, a, ha, rfl⟩ ⟨T, b, hb, rfl⟩
    obtain ⟨U, hSU, hTU⟩ := exists_ge_ge S T
    refine ⟨U, (f S U hSU).hom a * (f T U hTU).hom b,
      SetLike.mul_mem_graded ((f ..).map_grade m a ha) ((f ..).map_grade n b hb), ?_⟩
    rw [map_mul, gradedLimitInclusion_map, gradedLimitInclusion_map]

attribute [local instance] gradedLimitGradedAlgebra

/-- The direct limit is strictly graded-commutative. -/
theorem gradedLimitStrictlyGradedComm :
    IsStrictlyGradedComm (gradedLimitGrade B f) := by
  classical
  constructor
  · rintro m n x y ⟨S, a,ha,rfl⟩ ⟨T, b,hb,rfl⟩
    obtain ⟨U, hSU, hTU⟩ := exists_ge_ge S T
    rw [← gradedLimitInclusion_map B f hSU a, ← gradedLimitInclusion_map B f hTU b,
      ← map_mul]
    rw [IsStrictlyGradedComm.graded_comm ((f S U hSU).map_grade m a ha)
      ((f T U hTU).map_grade n b hb), map_smul, map_mul]
  · rintro d x ⟨S, a,ha,rfl⟩
    rw [← map_pow, IsStrictlyGradedComm.odd_sq_zero ha, map_zero]

attribute [local instance] gradedLimitStrictlyGradedComm

/-- The direct limit has unique divided powers that all structure maps preserve. -/
theorem gradedLimit_existsUnique_dividedPowers :
    ∃! δ : DividedPowerStructure (gradedLimitGrade B f),
      ∀ S n x, x ∈ positiveEvenPart (B S).grade →
        δ.dpow n (gradedLimitInclusion B f S x) =
          gradedLimitInclusion B f S ((B S).gamma.dpow n x) :=
  existsUnique_dividedPowerStructure_of_finiteStages (fun S ↦ (B S).carrier)
    (fun S ↦ (B S).grade) (fun S ↦ (B S).gamma) (gradedLimitGrade B f)
    (fun {S T} h ↦ (f S T h).hom) (gradedLimitInclusion B f)
    (fun h x ↦ gradedLimitInclusion_map B f h x) (gradedLimitInclusion_mem B f)
    (fun _ _ hx ↦ hx) (fun _ _ _ _ heq ↦ Quotient.exact heq)
    (fun {S T} h ↦ (f S T h).map_grade)
    (fun {S T} h n x hx ↦ ((f S T h).map_dpow n x hx).symm)

/-- The direct limit of graded algebras with divided powers. -/
@[reducible] noncomputable def gradedDirectLimit :
    GradedDPAlgebra.{u, max v w} R where
  carrier := gradedLimitCarrier B f
  ring := inferInstance
  algebra := inferInstance
  grade := gradedLimitGrade B f
  graded := inferInstance
  strict := inferInstance
  gamma := (gradedLimit_existsUnique_dividedPowers B f).choose

/-- The structure map of a stage as a homomorphism of graded algebras with divided powers. -/
noncomputable def gradedDirectLimitInclusion (S : I) :
    GradedDPHom (B S) (gradedDirectLimit B f) where
  hom := gradedLimitInclusion B f S
  map_grade := gradedLimitInclusion_mem B f S
  map_dpow := (gradedLimit_existsUnique_dividedPowers B f).choose_spec.1 S

/-- Compatible homomorphisms on the stages extend uniquely to the direct limit. -/
theorem gradedDirectLimit_existsUnique_lift
    (D : GradedDPAlgebra.{u, z} R) (g : ∀ S, GradedDPHom (B S) D)
    (hg : ∀ S T h x, (g T).hom ((f S T h).hom x) = (g S).hom x) :
    ∃! F : GradedDPHom (gradedDirectLimit B f) D,
      ∀ S x, F.hom ((gradedDirectLimitInclusion B f S).hom x) = (g S).hom x := by
  let l : (gradedDirectLimit B f).carrier →ₐ[R] D.carrier :=
    DirectLimit.Algebra.lift _ (fun S T h ↦ (f S T h).hom) D.carrier (fun S ↦ (g S).hom) hg
  have hl (S : I) (x : (B S).carrier) :
      l (gradedLimitInclusion B f S x) = (g S).hom x := rfl
  let F : GradedDPHom (gradedDirectLimit B f) D :=
    { hom := l
      map_grade := by
        rintro m x ⟨S, y, hy,rfl⟩
        rw [hl]
        exact (g S).map_grade m y hy
      map_dpow := by
        intro n x hx
        obtain ⟨S, y, hy,heq⟩ := exists_lift_positiveEvenPart (fun S ↦ (B S).carrier)
          (fun S ↦ (B S).grade) (gradedLimitGrade B f)
          (fun {S T} h ↦ (f S T h).hom) (gradedLimitInclusion B f)
          (fun h x ↦ gradedLimitInclusion_map B f h x)
          (fun {S T} h ↦ (f S T h).map_grade) (fun m x hx ↦ hx) hx
        rw [← heq, hl, (gradedLimit_existsUnique_dividedPowers B f).choose_spec.1 S n y hy, hl]
        exact (g S).map_dpow n y hy }
  refine ⟨F, hl, ?_⟩
  intro k hk
  apply GradedDPHom.ext
  apply DirectLimit.Algebra.hom_ext
  intro S
  ext x
  exact hk S x

end GradedDirectLimit

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

private theorem finiteVariable_directedSystem {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j) :
    DirectedSystem (fun S : Finset J ↦ (finiteVariableAlgebra A deg hdeg S).carrier)
      (fun _ _ h ↦ (finiteVariableMap A deg hdeg h).hom) where
  map_self := fun {S} x ↦ GradedDPHom.congr_hom (finiteVariableMap_self A deg hdeg S) x
  map_map := fun {_ _ _} h k x ↦
    GradedDPHom.congr_hom (finiteVariableMap_comp A deg hdeg h k) x

attribute [local instance] finiteVariable_directedSystem

@[reducible] private noncomputable def setVariableAlgebra {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j) :
    GradedDPAlgebra.{u, max v w} R :=
  gradedDirectLimit (fun S : Finset J ↦ finiteVariableAlgebra A deg hdeg S)
    (fun _ _ h ↦ finiteVariableMap A deg hdeg h)

private noncomputable abbrev setVariableStageInclusion {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (S : Finset J) :
    GradedDPHom (finiteVariableAlgebra A deg hdeg S) (setVariableAlgebra A deg hdeg) :=
  gradedDirectLimitInclusion (fun S : Finset J ↦ finiteVariableAlgebra A deg hdeg S)
    (fun _ _ h ↦ finiteVariableMap A deg hdeg h) S

private theorem setVariableStageInclusion_map {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    {S T : Finset J} (h : S ⊆ T) (x : (finiteVariableAlgebra A deg hdeg S).carrier) :
    (setVariableStageInclusion A deg hdeg T).hom ((finiteVariableMap A deg hdeg h).hom x) =
      (setVariableStageInclusion A deg hdeg S).hom x :=
  gradedLimitInclusion_map (fun S : Finset J ↦ finiteVariableAlgebra A deg hdeg S)
    (fun _ _ h ↦ finiteVariableMap A deg hdeg h) h x

private theorem setVariableStageInclusion_injective {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (S : Finset J) :
    Function.Injective (setVariableStageInclusion A deg hdeg S).hom :=
  DirectLimit.mk_injective (fun _ _ h ↦ (finiteVariableMap A deg hdeg h).hom)
    (fun _ _ h ↦ finiteVariableMap_injective A deg hdeg h) S

private noncomputable def setVariableCoefficient {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j) :
    GradedDPHom A (setVariableAlgebra A deg hdeg) :=
  (setVariableStageInclusion A deg hdeg (∅ : Finset J)).comp
    (finiteVariableCoefficient A deg hdeg ∅)

private theorem setVariableStageInclusion_coefficient {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j) (S : Finset J)
    (a : A.carrier) :
    (setVariableStageInclusion A deg hdeg S).hom ((finiteVariableCoefficient A deg hdeg S).hom a) =
      (setVariableCoefficient A deg hdeg).hom a := by
  rw [← finiteVariableMap_coefficient A deg hdeg (Finset.empty_subset S) a]
  exact setVariableStageInclusion_map A deg hdeg _ _

private noncomputable def setVariableGenerator {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j) (j : J) :
    (setVariableAlgebra A deg hdeg).carrier :=
  (setVariableStageInclusion A deg hdeg {j}).hom
    (finiteVariableGenerator A deg hdeg {j} ⟨j, by simp⟩)

private theorem setVariableStageInclusion_generator {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (S : Finset J) (j : S) :
    (setVariableStageInclusion A deg hdeg S).hom (finiteVariableGenerator A deg hdeg S j) =
      setVariableGenerator A deg hdeg j.val := by
  have h : {j.val} ⊆ S := Finset.singleton_subset_iff.mpr j.property
  change (setVariableStageInclusion A deg hdeg S).hom (finiteVariableGenerator A deg hdeg S j) =
    (setVariableStageInclusion A deg hdeg {j.val}).hom
      (finiteVariableGenerator A deg hdeg {j.val} ⟨j.val, by simp⟩)
  rw [← setVariableStageInclusion_map A deg hdeg h, finiteVariableMap_generator]

private theorem setVariableCoefficient_injective {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j) :
    Function.Injective (setVariableCoefficient A deg hdeg).hom :=
  setVariableStageInclusion_injective A deg hdeg (∅ : Finset J)

private theorem setVariableGenerator_mem {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j) (j : J) :
    setVariableGenerator A deg hdeg j ∈ (setVariableAlgebra A deg hdeg).grade (deg j) :=
  (setVariableStageInclusion A deg hdeg {j}).map_grade (deg j) _
    (finiteVariableGenerator_mem A deg hdeg {j} ⟨j, Finset.mem_singleton_self j⟩)

private theorem finiteVariableMap_comp_eq {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    {S T : Finset J} (h : S ⊆ T) {D : GradedDPAlgebra.{u, z} R}
    (p : GradedDPHom (finiteVariableAlgebra A deg hdeg T) D)
    (q : GradedDPHom (finiteVariableAlgebra A deg hdeg S) D)
    (hc : ∀ a, p.hom ((finiteVariableCoefficient A deg hdeg T).hom a) =
      q.hom ((finiteVariableCoefficient A deg hdeg S).hom a))
    (hg : ∀ j : S, p.hom (finiteVariableGenerator A deg hdeg T ⟨j, h j.property⟩) =
      q.hom (finiteVariableGenerator A deg hdeg S j)) :
    p.comp (finiteVariableMap A deg hdeg h) = q := by
  apply finiteVariableAlgebra_hom_ext A deg hdeg S
  · intro a
    change p.hom ((finiteVariableMap A deg hdeg h).hom _) = _
    rw [finiteVariableMap_coefficient, hc]
  · intro j
    change p.hom ((finiteVariableMap A deg hdeg h).hom _) = _
    rw [finiteVariableMap_generator, hg]

private theorem setVariableStageInclusion_comp_eq {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (S : Finset J) {D : GradedDPAlgebra.{u, z} R}
    (k : GradedDPHom (setVariableAlgebra A deg hdeg) D)
    (g : GradedDPHom (finiteVariableAlgebra A deg hdeg S) D)
    (hc : ∀ a, k.hom ((setVariableCoefficient A deg hdeg).hom a) =
      g.hom ((finiteVariableCoefficient A deg hdeg S).hom a))
    (hg : ∀ j : S, k.hom (setVariableGenerator A deg hdeg j) =
      g.hom (finiteVariableGenerator A deg hdeg S j)) :
    k.comp (setVariableStageInclusion A deg hdeg S) = g := by
  apply finiteVariableAlgebra_hom_ext A deg hdeg S
  · intro a
    change k.hom ((setVariableStageInclusion A deg hdeg S).hom _) = _
    rw [setVariableStageInclusion_coefficient, hc]
  · intro j
    change k.hom ((setVariableStageInclusion A deg hdeg S).hom _) = _
    rw [setVariableStageInclusion_generator, hg]

private theorem setVariableAlgebra_existsUnique_lift {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (D : GradedDPAlgebra.{u, z} R) (f : GradedDPHom A D)
    (t : J → D.carrier) (ht : ∀ j, t j ∈ D.grade (deg j)) :
    ∃! g : GradedDPHom (setVariableAlgebra A deg hdeg) D,
      (∀ a, g.hom ((setVariableCoefficient A deg hdeg).hom a) = f.hom a) ∧
      (∀ j, g.hom (setVariableGenerator A deg hdeg j) = t j) := by
  choose g hg _ using fun S : Finset J ↦ finiteVariableAlgebra_existsUnique_lift A deg hdeg S D f
    (fun j : S ↦ t j.val) (fun j : S ↦ ht j.val)
  have hc (S T : Finset J) (h : S ⊆ T) :
      (g T).comp (finiteVariableMap A deg hdeg h) = g S :=
    finiteVariableMap_comp_eq A deg hdeg h (g T) (g S)
      (fun a ↦ ((hg T).1 a).trans ((hg S).1 a).symm)
      fun j ↦ ((hg T).2 _).trans ((hg S).2 j).symm
  obtain ⟨F, hF, hu⟩ := gradedDirectLimit_existsUnique_lift
    (fun S : Finset J ↦ finiteVariableAlgebra A deg hdeg S)
    (fun S T h ↦ finiteVariableMap A deg hdeg h) D g
    fun S T h ↦ GradedDPHom.congr_hom (hc S T h)
  refine ⟨F, ⟨fun a ↦ (hF ∅ _).trans ((hg ∅).1 a), fun j ↦ (hF {j} _).trans ((hg {j}).2 _)⟩,
    fun k hk ↦ hu k fun S x ↦ ?_⟩
  have h : k.comp (setVariableStageInclusion A deg hdeg S) = g S :=
    setVariableStageInclusion_comp_eq A deg hdeg S k (g S)
      (fun a ↦ (hk.1 a).trans ((hg S).1 a).symm) fun j ↦ (hk.2 j).trans ((hg S).2 j).symm
  exact GradedDPHom.congr_hom h x

private theorem finiteVariableAlgebra_generated {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j) (S : Finset J)
    (x : (finiteVariableAlgebra A deg hdeg S).carrier) :
    x ∈ finiteVariableStage (finiteVariableAlgebra A deg hdeg S).gamma
      (finiteVariableCoefficient A deg hdeg S).hom (finiteVariableGenerator A deg hdeg S)
      Finset.univ := by
  refine map_mem_of_mem_finiteVariableStage (GradedDPHom.id (finiteVariableAlgebra A deg hdeg S))
    (f := finiteVariableCoefficient A deg hdeg S) (t := iteratedVariableGenerator A _ _ _)
    (fun _ ↦ rfl) (fun i _ ↦ ⟨(Fintype.equivFin S).symm i, by simp, ?_⟩)
    (iteratedVariableAlgebra_generated A (Fintype.card S) (stageDeg deg S)
      (stageDeg_pos deg hdeg S) x)
  exact (congrArg (iteratedVariableGenerator A _ _ _) (Equiv.apply_symm_apply _ i)).symm

private theorem setVariableStageInclusion_mem_finiteStage {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j) (S : Finset J)
    (x : (finiteVariableAlgebra A deg hdeg S).carrier) :
    (setVariableStageInclusion A deg hdeg S).hom x ∈
      finiteVariableStage (setVariableAlgebra A deg hdeg).gamma
        (setVariableCoefficient A deg hdeg).hom (setVariableGenerator A deg hdeg) S :=
  map_mem_of_mem_finiteVariableStage (setVariableStageInclusion A deg hdeg S)
    (f := finiteVariableCoefficient A deg hdeg S) (f' := setVariableCoefficient A deg hdeg)
    (t := finiteVariableGenerator A deg hdeg S) (t' := setVariableGenerator A deg hdeg)
    (setVariableStageInclusion_coefficient A deg hdeg S)
    (fun j _ ↦ ⟨j, j.property, setVariableStageInclusion_generator A deg hdeg S j⟩)
    (finiteVariableAlgebra_generated A deg hdeg S x)

private theorem setVariableAlgebra_finite_support {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (x : (setVariableAlgebra A deg hdeg).carrier) :
    ∃ S : Finset J, x ∈ finiteVariableStage (setVariableAlgebra A deg hdeg).gamma
      (setVariableCoefficient A deg hdeg).hom (setVariableGenerator A deg hdeg) S := by
  obtain ⟨S, y,rfl⟩ := DirectLimit.exists_eq_mk
    (fun S T h ↦ (finiteVariableMap A deg hdeg h).hom) x
  exact ⟨S, setVariableStageInclusion_mem_finiteStage A deg hdeg S y⟩

private theorem setVariableStageInclusion_exists_retraction {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (S : Finset J) :
    ∃ r : GradedDPHom (setVariableAlgebra A deg hdeg) (finiteVariableAlgebra A deg hdeg S),
      ∀ x, r.hom ((setVariableStageInclusion A deg hdeg S).hom x) = x := by
  classical
  let t (j : J) := if hj : j ∈ S then finiteVariableGenerator A deg hdeg S ⟨j, hj⟩ else 0
  obtain ⟨r, hr,_⟩ := setVariableAlgebra_existsUnique_lift A deg hdeg
    (finiteVariableAlgebra A deg hdeg S) (finiteVariableCoefficient A deg hdeg S) t
    (fun j ↦ by
      dsimp only [t]
      split_ifs with hj
      · exact finiteVariableGenerator_mem A deg hdeg S ⟨j, hj⟩
      · exact Submodule.zero_mem _)
  have heq : r.comp (setVariableStageInclusion A deg hdeg S) =
      GradedDPHom.id (finiteVariableAlgebra A deg hdeg S) := by
    apply setVariableStageInclusion_comp_eq
    · exact hr.1
    · exact fun j ↦ (hr.2 j).trans (dite_eq_left j.property)
  exact ⟨r, GradedDPHom.congr_hom heq⟩

private theorem exists_retraction_insert {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    [DecidableEq J] (S : Finset J) (j : J) (hj : j ∉ S) :
    let E := oneVariableExtension (finiteVariableAlgebra A deg hdeg S) (deg j) (hdeg j)
    ∃ r : GradedDPHom (finiteVariableAlgebra A deg hdeg (insert j S)) E.algebra,
      (∀ x, r.hom ((finiteVariableMap A deg hdeg (Finset.subset_insert j S)).hom x) =
        E.coefficient.hom x) ∧
      r.hom (finiteVariableGenerator A deg hdeg (insert j S) ⟨j, by simp⟩) = E.generator := by
  intro E
  have hmem (x : ↥(insert j S)) (h : x.val ≠ j) : x.val ∈ S :=
    (Finset.mem_insert.mp x.property).resolve_left h
  let t (x : ↥(insert j S)) := if h : x.val = j then E.generator else
    E.coefficient.hom (finiteVariableGenerator A deg hdeg S ⟨x.val, hmem x h⟩)
  obtain ⟨r, hr, _⟩ := finiteVariableAlgebra_existsUnique_lift A deg hdeg (insert j S) E.algebra
    (E.coefficient.comp (finiteVariableCoefficient A deg hdeg S)) t
    (fun x : ↥(insert j S) ↦ by
      dsimp only [t]
      split_ifs with hx
      · rw [hx]
        exact E.generator_mem
      · exact E.coefficient.map_grade (deg x.val) _
          (finiteVariableGenerator_mem A deg hdeg S ⟨x.val, hmem x hx⟩))
  refine ⟨r, GradedDPHom.congr_hom (finiteVariableMap_comp_eq A deg hdeg
    (Finset.subset_insert j S) r E.coefficient hr.1 fun x ↦ ?_), (hr.2 _).trans (dite_eq_left rfl)⟩
  exact (hr.2 _).trans (dite_eq_right fun h : x.val = j ↦ hj (h ▸ x.property))

private theorem finiteVariable_insert_inverse_lifts {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    [DecidableEq J] (S : Finset J) (j : J) (hj : j ∉ S) :
    let E := oneVariableExtension (finiteVariableAlgebra A deg hdeg S) (deg j) (hdeg j)
    ∃ g : GradedDPHom E.algebra (finiteVariableAlgebra A deg hdeg (insert j S)),
    ∃ r : GradedDPHom (finiteVariableAlgebra A deg hdeg (insert j S)) E.algebra,
      (∀ x, g.hom (E.coefficient.hom x) =
        (finiteVariableMap A deg hdeg (Finset.subset_insert j S)).hom x) ∧
      g.hom E.generator = finiteVariableGenerator A deg hdeg (insert j S) ⟨j, by simp⟩ ∧
      r.comp g = GradedDPHom.id E.algebra ∧
      g.comp r = GradedDPHom.id (finiteVariableAlgebra A deg hdeg (insert j S)) := by
  intro E
  obtain ⟨r, hr₁, hr₂⟩ := exists_retraction_insert A deg hdeg S j hj
  obtain ⟨g, ⟨hg₁, hg₂⟩, _⟩ := oneVariableExtension_existsUnique_lift
    (finiteVariableAlgebra A deg hdeg S) (deg j) (hdeg j) _
    (finiteVariableMap A deg hdeg (Finset.subset_insert j S)) _
    (finiteVariableGenerator_mem A deg hdeg (insert j S) ⟨j, by simp⟩)
  have hgr (x) : g.hom (r.hom ((finiteVariableMap A deg hdeg (Finset.subset_insert j S)).hom x)) =
      (finiteVariableMap A deg hdeg (Finset.subset_insert j S)).hom x :=
    (congrArg g.hom (hr₁ x)).trans (hg₁ x)
  refine ⟨g, r, hg₁, hg₂, oneVariableExtension_hom_ext
    (fun x ↦ (congrArg r.hom (hg₁ x)).trans (hr₁ x)) ((congrArg r.hom hg₂).trans hr₂),
    finiteVariableAlgebra_hom_ext A deg hdeg (insert j S) _ (fun a ↦ ?_) fun x ↦ ?_⟩
  · rw [← finiteVariableMap_coefficient A deg hdeg (Finset.subset_insert j S)]
    exact hgr _
  · obtain ⟨x, hx⟩ := x
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact (congrArg g.hom hr₂).trans hg₂
    · rw [← finiteVariableMap_generator A deg hdeg (Finset.subset_insert j S) ⟨x, hxS⟩]
      exact hgr _

end DividedPowers.TateResolution
