/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableExtension/Construction/DirectLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.OneVariableLift
import all Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.OneVariableLift
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable
import all Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DividedPowerAlgebra.TateResolution.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariable
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.EvenPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.Transport
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.Structure
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Extension
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Uniqueness
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.FiniteStage.DirectedColimit
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.FiniteStage.DividedPowerStructure

/-!
# Direct limits of graded divided power algebras

This file constructs the colimit `gradedDirectLimit` of a diagram of graded divided power
algebras indexed by a nonempty directed preorder, with its structure maps and universal
property, and applies it to the finite-variable stages: the set-variable algebra is their direct
limit, each of its elements lies in a finite stage, and each stage is identified with the
corresponding finite-variable subring of the limit.
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w z

attribute [local instance] prodGradedAlgebra prodStrictlyGradedComm

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

section GradedDirectLimit
open scoped DirectSum
/-- The carrier of the colimit of a directed diagram of graded divided power algebras. -/
public abbrev gradedLimitCarrier
    {R : Type u} [CommRing R] {I : Type w}
    [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (B : I → GradedDPAlgebra.{u, v} R)
    (f : ∀ S T : I, S ≤ T → GradedDPHom (B S) (B T))
    [DirectedSystem (fun S => (B S).carrier) (fun S T h => (f S T h).hom)] :=
  DirectLimit (fun S => (B S).carrier) (fun S T h => (f S T h).hom)

/-- The structure map of a stage into the colimit. -/
public noncomputable abbrev gradedLimitInclusion
    {R : Type u} [CommRing R] {I : Type w}
    [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (B : I → GradedDPAlgebra.{u, v} R)
    (f : ∀ S T : I, S ≤ T → GradedDPHom (B S) (B T))
    [DirectedSystem (fun S => (B S).carrier) (fun S T h => (f S T h).hom)] (S : I) :
    (B S).carrier →ₐ[R] gradedLimitCarrier B f :=
  DirectLimit.Algebra.of _ (fun S T h => (f S T h).hom) S

/-- The structure maps into the colimit are compatible with the transition maps. -/
public theorem gradedLimitInclusion_map
    {R : Type u} [CommRing R] {I : Type w}
    [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (B : I → GradedDPAlgebra.{u, v} R)
    (f : ∀ S T : I, S ≤ T → GradedDPHom (B S) (B T))
    [DirectedSystem (fun S => (B S).carrier) (fun S T h => (f S T h).hom)]
    {S T : I} (h : S ≤ T) (x : (B S).carrier) :
    gradedLimitInclusion B f T ((f S T h).hom x) = gradedLimitInclusion B f S x :=
  DirectLimit.Algebra.of_f (f := fun S T h => (f S T h).hom) h x

/-- The grading of the colimit: an element is homogeneous of degree `m` when it comes from a
homogeneous element of that degree at some stage. -/
public noncomputable def gradedLimitGrade
    {R : Type u} [CommRing R] {I : Type w}
    [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (B : I → GradedDPAlgebra.{u, v} R)
    (f : ∀ S T : I, S ≤ T → GradedDPHom (B S) (B T))
    [DirectedSystem (fun S => (B S).carrier) (fun S T h => (f S T h).hom)] (m : ℕ) :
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

/-- The structure maps into the colimit preserve homogeneous degrees. -/
public theorem gradedLimitInclusion_mem
    {R : Type u} [CommRing R] {I : Type w}
    [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (B : I → GradedDPAlgebra.{u, v} R)
    (f : ∀ S T : I, S ≤ T → GradedDPHom (B S) (B T))
    [DirectedSystem (fun S => (B S).carrier) (fun S T h => (f S T h).hom)]
    (S : I) (m : ℕ) (x : (B S).carrier)
    (hx : x ∈ (B S).grade m) : gradedLimitInclusion B f S x ∈ gradedLimitGrade B f m :=
  ⟨S, x, hx, rfl⟩

/-- The colimit of a directed diagram of graded divided power algebras is a graded algebra. -/
@[instance_reducible] public noncomputable def gradedLimitGradedAlgebra
    {R : Type u} [CommRing R] {I : Type w}
    [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (B : I → GradedDPAlgebra.{u, v} R)
    (f : ∀ S T : I, S ≤ T → GradedDPHom (B S) (B T))
    [DirectedSystem (fun S => (B S).carrier) (fun S T h => (f S T h).hom)] :
    GradedAlgebra (gradedLimitGrade B f) := by
  classical
  let Cᵢ := gradedLimitGrade B f
  let l (S : I) (m : ℕ) : (B S).grade m →+ Cᵢ m :=
    { toFun := fun x =>
        ⟨gradedLimitInclusion B f S x, gradedLimitInclusion_mem B f S m x x.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  let ds (S : I) : (B S).carrier →+ ⨁ m, Cᵢ m :=
    (DirectSum.toAddMonoid fun m => (DirectSum.of _ m).comp (l S m)).comp
      (DirectSum.decomposeAddEquiv (B S).grade).toAddMonoidHom
  have hs (S : I) {m : ℕ} {x : (B S).carrier} (hx : x ∈ (B S).grade m) :
      ds S x = DirectSum.of _ m (l S m ⟨x,hx⟩) := by
    change DirectSum.toAddMonoid _ (DirectSum.decompose (B S).grade x) = _
    rw [DirectSum.decompose_of_mem _ hx, DirectSum.toAddMonoid_of]; rfl
  have hc (S T : I) (h : S ≤ T) (x : (B S).carrier) :
      ds S x = ds T ((f S T h).hom x) := by
    induction x using DirectSum.Decomposition.inductionOn (B S).grade with
    | zero => simp only [map_zero]
    | @homogeneous m x =>
      rw [hs S x.property, hs T ((f S T h).map_grade m x x.property)]
      congr 1
      exact Subtype.ext (gradedLimitInclusion_map B f h x).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  let dc : gradedLimitCarrier B f →+ ⨁ m, Cᵢ m :=
    { toFun := DirectLimit.lift (fun S T h => (f S T h).hom) (fun S x => ds S x) hc
      map_zero' := DirectLimit.lift_zero ds hc
      map_add' := DirectLimit.lift_add ds hc }
  have hdc (S : I) (x : (B S).carrier) : dc (gradedLimitInclusion B f S x) = ds S x := rfl
  let dec : DirectSum.Decomposition Cᵢ := DirectSum.Decomposition.ofAddHom Cᵢ dc
    (by
      apply AddMonoidHom.ext
      intro x
      induction x using DirectLimit.induction (fun S T h => (f S T h).hom) with
      | ih S x =>
        change DirectSum.coeAddMonoidHom Cᵢ (dc (gradedLimitInclusion B f S x)) =
          gradedLimitInclusion B f S x
        rw [hdc]
        induction x using DirectSum.Decomposition.inductionOn (B S).grade with
        | zero =>
          simp only [map_zero]
        | homogeneous x => rw [hs S x.property, DirectSum.coeAddMonoidHom_of]; rfl
        | add x y hx hy => simp only [map_add, hx, hy])
    (by
      apply DirectSum.addHom_ext
      intro m x
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
      obtain ⟨S, a, ha, heq⟩ := x.property
      have he : x = l S m ⟨a,ha⟩ := Subtype.ext heq.symm
      rw [he]
      exact hs S ha)
  exact
    { dec with
      one_mem := ⟨Classical.arbitrary I, 1, SetLike.GradedOne.one_mem, map_one _⟩
      mul_mem := by
        rintro m n x y ⟨S,a,ha,rfl⟩ ⟨T,b,hb,rfl⟩
        obtain ⟨U, hSU, hTU⟩ := exists_ge_ge S T
        refine ⟨U, (f S U hSU).hom a * (f T U hTU).hom b,
          SetLike.mul_mem_graded ((f ..).map_grade m a ha) ((f ..).map_grade n b hb), ?_⟩
        rw [map_mul, gradedLimitInclusion_map, gradedLimitInclusion_map] }

attribute [local instance] gradedLimitGradedAlgebra

/-- The colimit of a directed diagram of graded divided power algebras is strictly graded
commutative. -/
public theorem gradedLimitStrictlyGradedComm
    {R : Type u} [CommRing R] {I : Type w}
    [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (B : I → GradedDPAlgebra.{u, v} R)
    (f : ∀ S T : I, S ≤ T → GradedDPHom (B S) (B T))
    [DirectedSystem (fun S => (B S).carrier) (fun S T h => (f S T h).hom)] :
    IsStrictlyGradedComm (gradedLimitGrade B f) := by
  classical
  constructor
  · rintro m n x y ⟨S,a,ha,rfl⟩ ⟨T,b,hb,rfl⟩
    obtain ⟨U, hSU, hTU⟩ := exists_ge_ge S T
    rw [← gradedLimitInclusion_map B f hSU a, ← gradedLimitInclusion_map B f hTU b,
      ← map_mul]
    rw [IsStrictlyGradedComm.graded_comm ((f S U hSU).map_grade m a ha)
      ((f T U hTU).map_grade n b hb), map_smul, map_mul]
  · rintro d x ⟨S,a,ha,rfl⟩
    rw [← map_pow, IsStrictlyGradedComm.odd_sq_zero ha, map_zero]

attribute [local instance] gradedLimitStrictlyGradedComm

/-- The colimit carries a unique divided power structure compatible with those of the stages. -/
public theorem gradedLimit_existsUnique_dividedPowers
    {R : Type u} [CommRing R] {I : Type w}
    [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (B : I → GradedDPAlgebra.{u, v} R)
    (f : ∀ S T : I, S ≤ T → GradedDPHom (B S) (B T))
    [DirectedSystem (fun S => (B S).carrier) (fun S T h => (f S T h).hom)] :
    ∃! δ : DividedPowerStructure (gradedLimitGrade B f),
      ∀ S n x, x ∈ positiveEvenPart (B S).grade →
        δ.dpow n (gradedLimitInclusion B f S x) =
          gradedLimitInclusion B f S ((B S).gamma.dpow n x) :=
  existsUnique_dividedPowerStructure_of_finiteStages (fun S => (B S).carrier)
    (fun S => (B S).grade) (fun S => (B S).gamma) (gradedLimitGrade B f)
    (fun {S T} h => (f S T h).hom) (gradedLimitInclusion B f)
    (fun h x => gradedLimitInclusion_map B f h x) (gradedLimitInclusion_mem B f)
    (fun _ _ hx => hx) (fun _ _ _ _ heq => Quotient.exact heq)
    (fun {S T} h => (f S T h).map_grade)
    (fun {S T} h n x hx => ((f S T h).map_dpow n x hx).symm)

/-- The colimit of a directed diagram of graded divided power algebras, as a graded divided power
algebra. -/
@[reducible] public noncomputable def gradedDirectLimit
    {R : Type u} [CommRing R] {I : Type w}
    [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (B : I → GradedDPAlgebra.{u, v} R)
    (f : ∀ S T : I, S ≤ T → GradedDPHom (B S) (B T))
    [DirectedSystem (fun S => (B S).carrier) (fun S T h => (f S T h).hom)] :
    GradedDPAlgebra.{u, max v w} R where
  carrier := gradedLimitCarrier B f
  ring := inferInstance
  algebra := inferInstance
  grade := gradedLimitGrade B f
  graded := inferInstance
  strict := inferInstance
  gamma := (gradedLimit_existsUnique_dividedPowers B f).choose

/-- The structure map of a stage into the colimit, as a morphism of graded divided power
algebras. -/
public noncomputable def gradedDirectLimitInclusion
    {R : Type u} [CommRing R] {I : Type w}
    [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (B : I → GradedDPAlgebra.{u, v} R)
    (f : ∀ S T : I, S ≤ T → GradedDPHom (B S) (B T))
    [DirectedSystem (fun S => (B S).carrier) (fun S T h => (f S T h).hom)] (S : I) :
    GradedDPHom (B S) (gradedDirectLimit B f) where
  hom := gradedLimitInclusion B f S
  map_grade := gradedLimitInclusion_mem B f S
  map_dpow := (gradedLimit_existsUnique_dividedPowers B f).choose_spec.1 S

/-- The universal property of the colimit: a compatible family of morphisms out of the stages
extends uniquely to a morphism out of the colimit. -/
public theorem gradedDirectLimit_existsUnique_lift
    {R : Type u} [CommRing R] {I : Type w}
    [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (B : I → GradedDPAlgebra.{u, v} R)
    (f : ∀ S T : I, S ≤ T → GradedDPHom (B S) (B T))
    [DirectedSystem (fun S => (B S).carrier) (fun S T h => (f S T h).hom)]
    (D : GradedDPAlgebra.{u,z} R) (g : ∀ S, GradedDPHom (B S) D)
    (hg : ∀ S T h x, (g T).hom ((f S T h).hom x) = (g S).hom x) :
    ∃! F : GradedDPHom (gradedDirectLimit B f) D,
      ∀ S x, F.hom ((gradedDirectLimitInclusion B f S).hom x) = (g S).hom x := by
  let l : (gradedDirectLimit B f).carrier →ₐ[R] D.carrier :=
    DirectLimit.Algebra.lift _ (fun S T h => (f S T h).hom) D.carrier (fun S => (g S).hom) hg
  have hl (S : I) (x : (B S).carrier) :
      l (gradedLimitInclusion B f S x) = (g S).hom x := rfl
  let F : GradedDPHom (gradedDirectLimit B f) D :=
    { hom := l
      map_grade := by
        rintro m x ⟨S,y,hy,rfl⟩
        rw [hl]
        exact (g S).map_grade m y hy
      map_dpow := by
        intro n x hx
        obtain ⟨S,y,hy,heq⟩ := exists_lift_positiveEvenPart (fun S => (B S).carrier)
          (fun S => (B S).grade) (gradedLimitGrade B f)
          (fun {S T} h => (f S T h).hom) (gradedLimitInclusion B f)
          (fun h x => gradedLimitInclusion_map B f h x)
          (fun {S T} h => (f S T h).map_grade) (fun m x hx => hx) hx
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
    DirectedSystem (fun S : Finset J => (finiteVariableAlgebra A deg hdeg S).carrier)
      (fun _ _ h => (finiteVariableMap A deg hdeg h).hom) where
  map_self := fun {S} x => congrArg (fun k => k.hom x) (finiteVariableMap_self A deg hdeg S)
  map_map := fun {_ _ _} h k x =>
    congrArg (fun l => l.hom x) (finiteVariableMap_comp A deg hdeg h k)

attribute [local instance] finiteVariable_directedSystem

@[reducible] private noncomputable def setVariableAlgebra {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j) :
    GradedDPAlgebra.{u,max v w} R :=
  gradedDirectLimit (fun S : Finset J => finiteVariableAlgebra A deg hdeg S)
    (fun _ _ h => finiteVariableMap A deg hdeg h)

private noncomputable abbrev setVariableStageInclusion {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (S : Finset J) :
    GradedDPHom (finiteVariableAlgebra A deg hdeg S) (setVariableAlgebra A deg hdeg) :=
  gradedDirectLimitInclusion (fun S : Finset J => finiteVariableAlgebra A deg hdeg S)
    (fun _ _ h => finiteVariableMap A deg hdeg h) S

private theorem setVariableStageInclusion_map {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    {S T : Finset J} (h : S ⊆ T) (x : (finiteVariableAlgebra A deg hdeg S).carrier) :
    (setVariableStageInclusion A deg hdeg T).hom ((finiteVariableMap A deg hdeg h).hom x) =
      (setVariableStageInclusion A deg hdeg S).hom x :=
  gradedLimitInclusion_map (fun S : Finset J => finiteVariableAlgebra A deg hdeg S)
    (fun _ _ h => finiteVariableMap A deg hdeg h) h x

private theorem setVariableStageInclusion_injective {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (S : Finset J) :
    Function.Injective (setVariableStageInclusion A deg hdeg S).hom :=
  DirectLimit.mk_injective (fun _ _ h => (finiteVariableMap A deg hdeg h).hom)
    (fun _ _ h => finiteVariableMap_injective A deg hdeg h) S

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
  rw [← finiteVariableMap_coefficient A deg hdeg (Finset.empty_subset S) a,
    setVariableStageInclusion_map]
  rfl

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

/-- Two maps out of a finite stage agree after precomposing with a stage map when they agree on the
coefficients and the generators. -/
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

/-- Two maps out of the set-variable algebra agree after precomposing with a stage inclusion when
they agree on the coefficients and the generators of that stage. -/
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
  classical
  let g (S : Finset J) := (finiteVariableAlgebra_existsUnique_lift A deg hdeg S D f
    (fun j : S => t j.val) (fun j : S => ht j.val)).choose
  have hg (S : Finset J) := (finiteVariableAlgebra_existsUnique_lift A deg hdeg S D f
    (fun j : S => t j.val) (fun j : S => ht j.val)).choose_spec
  have hc (S T : Finset J) (h : S ⊆ T) :
      (g T).comp (finiteVariableMap A deg hdeg h) = g S := by
    apply finiteVariableMap_comp_eq
    · exact fun a => ((hg T).1.1 a).trans ((hg S).1.1 a).symm
    · exact fun j => ((hg T).1.2 _).trans ((hg S).1.2 j).symm
  obtain ⟨F,hF,hu⟩ := gradedDirectLimit_existsUnique_lift
    (fun S : Finset J => finiteVariableAlgebra A deg hdeg S)
    (fun S T h => finiteVariableMap A deg hdeg h) D g
    (fun S T h x => congrArg (fun k => k.hom x) (hc S T h))
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro a
    change F.hom ((setVariableStageInclusion A deg hdeg ∅).hom
      ((finiteVariableCoefficient A deg hdeg (∅ : Finset J)).hom a)) = _
    rw [hF, (hg ∅).1.1]
  · intro j
    change F.hom ((setVariableStageInclusion A deg hdeg {j}).hom
      (finiteVariableGenerator A deg hdeg {j} ⟨j, by simp⟩)) = _
    rw [hF, (hg {j}).1.2]
  · intro k hk
    apply hu k
    intro S x
    have heq : k.comp (setVariableStageInclusion A deg hdeg S) = g S := by
      apply setVariableStageInclusion_comp_eq
      · exact fun a => (hk.1 a).trans ((hg S).1.1 a).symm
      · exact fun j => (hk.2 j).trans ((hg S).1.2 j).symm
    exact congrArg (fun l => l.hom x) heq

private theorem finiteVariableAlgebra_generated {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j) (S : Finset J)
    (x : (finiteVariableAlgebra A deg hdeg S).carrier) :
    x ∈ finiteVariableStage (finiteVariableAlgebra A deg hdeg S).gamma
      (finiteVariableCoefficient A deg hdeg S).hom (finiteVariableGenerator A deg hdeg S)
      Finset.univ := by
  classical
  apply Subring.closure_mono (t := Set.range (finiteVariableCoefficient A deg hdeg S).hom ∪
    {x | ∃ j : S, j ∈ (Finset.univ : Finset S) ∧
      (x = finiteVariableGenerator A deg hdeg S j ∨
        ∃ n, x = (finiteVariableAlgebra A deg hdeg S).gamma.dpow n
          (finiteVariableGenerator A deg hdeg S j))})
    (s := Set.range (finiteVariableCoefficient A deg hdeg S).hom ∪
      {x | ∃ j : Fin (Fintype.card S), j ∈ (Finset.univ : Finset (Fin (Fintype.card S))) ∧
        (x = iteratedVariableGenerator A (Fintype.card S) (stageDeg deg S)
            (stageDeg_pos deg hdeg S) j ∨
          ∃ n, x = (finiteVariableAlgebra A deg hdeg S).gamma.dpow n
            (iteratedVariableGenerator A (Fintype.card S) (stageDeg deg S)
              (stageDeg_pos deg hdeg S) j))}) ?_
    (iteratedVariableAlgebra_generated A (Fintype.card S) (stageDeg deg S)
      (stageDeg_pos deg hdeg S) x)
  rintro y (hy | ⟨j,hj,hy⟩)
  · exact Or.inl hy
  · refine Or.inr ⟨(Fintype.equivFin S).symm j, by simp, ?_⟩
    simpa only [finiteVariableGenerator, Equiv.apply_symm_apply] using hy

private theorem setVariableStageInclusion_mem_finiteStage {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j) (S : Finset J)
    (x : (finiteVariableAlgebra A deg hdeg S).carrier) :
    (setVariableStageInclusion A deg hdeg S).hom x ∈
      finiteVariableStage (setVariableAlgebra A deg hdeg).gamma
        (setVariableCoefficient A deg hdeg).hom (setVariableGenerator A deg hdeg) S := by
  classical
  let Q := finiteVariableStage (setVariableAlgebra A deg hdeg).gamma
    (setVariableCoefficient A deg hdeg).hom (setVariableGenerator A deg hdeg) S
  have hx := finiteVariableAlgebra_generated A deg hdeg S x
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a,rfl⟩ | ⟨j,hj,rfl | ⟨n,rfl⟩⟩
    · rw [setVariableStageInclusion_coefficient]
      exact Subring.subset_closure (Or.inl ⟨a,rfl⟩)
    · rw [setVariableStageInclusion_generator]
      exact Subring.subset_closure (Or.inr ⟨j.val,j.property,Or.inl rfl⟩)
    · by_cases hp : finiteVariableGenerator A deg hdeg S j ∈
          positiveEvenPart (finiteVariableAlgebra A deg hdeg S).grade
      · rw [← (setVariableStageInclusion A deg hdeg S).map_dpow n _ hp,
          setVariableStageInclusion_generator]
        exact Subring.subset_closure (Or.inr ⟨j.val,j.property,Or.inr ⟨n,rfl⟩⟩)
      · rw [(finiteVariableAlgebra A deg hdeg S).gamma.dpow_null hp, map_zero]
        exact Q.zero_mem
  | zero => rw [map_zero]; exact Q.zero_mem
  | one => rw [map_one]; exact Q.one_mem
  | add a b ha hb ha' hb' => rw [map_add]; exact Q.add_mem ha' hb'
  | neg a ha ha' => rw [map_neg]; exact Q.neg_mem ha'
  | mul a b ha hb ha' hb' => rw [map_mul]; exact Q.mul_mem ha' hb'

private theorem setVariableAlgebra_finite_support {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (x : (setVariableAlgebra A deg hdeg).carrier) :
    ∃ S : Finset J, x ∈ finiteVariableStage (setVariableAlgebra A deg hdeg).gamma
      (setVariableCoefficient A deg hdeg).hom (setVariableGenerator A deg hdeg) S := by
  obtain ⟨S,y,rfl⟩ := DirectLimit.exists_eq_mk
    (fun S T h => (finiteVariableMap A deg hdeg h).hom) x
  exact ⟨S, setVariableStageInclusion_mem_finiteStage A deg hdeg S y⟩

private theorem setVariableStageInclusion_exists_retraction {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (S : Finset J) :
    ∃ r : GradedDPHom (setVariableAlgebra A deg hdeg) (finiteVariableAlgebra A deg hdeg S),
      ∀ x, r.hom ((setVariableStageInclusion A deg hdeg S).hom x) = x := by
  classical
  let t (j : J) := if hj : j ∈ S then finiteVariableGenerator A deg hdeg S ⟨j,hj⟩ else 0
  obtain ⟨r,hr,_⟩ := setVariableAlgebra_existsUnique_lift A deg hdeg
    (finiteVariableAlgebra A deg hdeg S) (finiteVariableCoefficient A deg hdeg S) t
    (fun j => by
      dsimp only [t]
      split_ifs with hj
      · exact finiteVariableGenerator_mem A deg hdeg S ⟨j, hj⟩
      · exact Submodule.zero_mem _)
  have heq : r.comp (setVariableStageInclusion A deg hdeg S) =
      GradedDPHom.id (finiteVariableAlgebra A deg hdeg S) := by
    apply setVariableStageInclusion_comp_eq
    · exact hr.1
    · intro j
      rw [hr.2]
      simp only [t, dite_eq_left j.property]
      rfl
  exact ⟨r, fun x => congrArg (fun k => k.hom x) heq⟩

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
  classical
  dsimp only
  let E := oneVariableExtension (finiteVariableAlgebra A deg hdeg S) (deg j) (hdeg j)
  let F := finiteVariableAlgebra A deg hdeg (insert j S)
  let i := finiteVariableMap A deg hdeg (Finset.subset_insert j S)
  obtain ⟨g,hg,_⟩ := oneVariableExtension_existsUnique_lift
    (finiteVariableAlgebra A deg hdeg S) (deg j) (hdeg j) F i
    (finiteVariableGenerator A deg hdeg (insert j S) ⟨j,by simp⟩)
    (finiteVariableGenerator_mem A deg hdeg (insert j S) ⟨j, by simp⟩)
  have hmem (x : ↥(insert j S)) (h : x.val ≠ j) : x.val ∈ S :=
    (Finset.mem_insert.mp x.property).resolve_left h
  let t (x : ↥(insert j S)) := if h : x.val = j then E.generator else
    E.coefficient.hom (finiteVariableGenerator A deg hdeg S ⟨x.val,hmem x h⟩)
  obtain ⟨r,hr,_⟩ := finiteVariableAlgebra_existsUnique_lift A deg hdeg (insert j S) E.algebra
    (E.coefficient.comp (finiteVariableCoefficient A deg hdeg S)) t
    (fun x : ↥(insert j S) => by
      dsimp only [t]
      split_ifs with hx
      · rw [hx]
        exact E.generator_mem
      · exact E.coefficient.map_grade (deg x.val) _
          (finiteVariableGenerator_mem A deg hdeg S ⟨x.val, hmem x hx⟩))
  have hri : r.comp i = E.coefficient := by
    apply finiteVariableMap_comp_eq
    · exact hr.1
    · intro x
      rw [hr.2]
      have hxj : x.val ≠ j := fun h => hj (h ▸ x.property)
      simp only [t, dite_eq_right hxj]
  have hrg : r.comp g = GradedDPHom.id E.algebra := by
    obtain ⟨k,hk,hu⟩ := oneVariableExtension_existsUnique_lift
      (finiteVariableAlgebra A deg hdeg S) (deg j) (hdeg j) E.algebra E.coefficient E.generator
      E.generator_mem
    apply (hu (r.comp g) ?_).trans (hu (GradedDPHom.id E.algebra) ⟨fun _ => rfl,rfl⟩).symm
    constructor
    · intro x
      change r.hom (g.hom (E.coefficient.hom x)) = E.coefficient.hom x
      rw [hg.1]
      exact congrArg (fun f => f.hom x) hri
    · change r.hom (g.hom E.generator) = E.generator
      rw [hg.2, hr.2]
      simp only [t, dite_eq_left rfl]
  have hgr : g.comp r = GradedDPHom.id F := by
    apply finiteVariableAlgebra_hom_ext A deg hdeg (insert j S)
    · intro a
      change g.hom (r.hom ((finiteVariableCoefficient A deg hdeg (insert j S)).hom a)) = _
      rw [hr.1]
      change g.hom (E.coefficient.hom ((finiteVariableCoefficient A deg hdeg S).hom a)) = _
      rw [hg.1, finiteVariableMap_coefficient]
      rfl
    · intro x
      change g.hom (r.hom (finiteVariableGenerator A deg hdeg (insert j S) x)) = _
      rw [hr.2]
      dsimp only [t]
      split_ifs with hx
      · rw [hg.2]
        congr 1
        exact Subtype.ext hx.symm
      · rw [hg.1, finiteVariableMap_generator]
        rfl
  exact ⟨g,r,hg.1,hg.2,hrg,hgr⟩

end DividedPowers.TateResolution
