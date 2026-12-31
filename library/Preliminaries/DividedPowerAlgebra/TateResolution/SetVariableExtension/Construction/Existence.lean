/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableExtension/Construction/
Existence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.DirectLimit
import all Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.DirectLimit
import all Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable

/-!
# Algebras with divided powers on a set of variables

A graded algebra with divided powers has an extension by any set of variables of prescribed
positive degrees that is free among the graded algebras with divided powers.

## Main results

* `DividedPowers.TateResolution.exists_setVariableDividedPowerExtension`: the extension exists; it
  is the union of its finite stages, each of which arises from a smaller one by adjoining one
  variable.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w y z

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] gradedLimitGradedAlgebra gradedLimitStrictlyGradedComm

attribute [local instance] finiteVariable_directedSystem

private abbrev ringEquivAlgebra {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {C : Type w} [Ring C]
    (e : A.carrier ≃+* C) : Algebra R C :=
  (e.toRingHom.comp (algebraMap R A.carrier)).toAlgebra' (by
    intro r x
    obtain ⟨a, rfl⟩ := e.surjective x
    change e ((algebraMap R A.carrier) r) * e a = e a * e ((algebraMap R A.carrier) r)
    simpa only [map_mul] using congrArg e (Algebra.commutes r a))

private def ringEquivAlgEquiv {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {C : Type w} [Ring C]
    (e : A.carrier ≃+* C) :
    letI := ringEquivAlgebra A e
    A.carrier ≃ₐ[R] C := by
  let := ringEquivAlgebra A e
  exact { e with commutes' := fun _ ↦ rfl }

section Transport
open scoped DirectSum
variable {R : Type u} [CommRing R] (A : GradedDPAlgebra.{u, v} R)
variable {C : Type w} [Ring C] [Algebra R C] (e : A.carrier ≃ₐ[R] C)

private abbrev transportedGrade (A : GradedDPAlgebra.{u, v} R)
    (e : A.carrier ≃ₐ[R] C) (m : ℕ) : Submodule R C :=
  (A.grade m).comap e.symm.toLinearMap

private theorem transportedGrade_isInternal (A : GradedDPAlgebra.{u, v} R)
    (e : A.carrier ≃ₐ[R] C) : DirectSum.IsInternal (transportedGrade A e) := by
  have h : DirectSum.coeAddMonoidHom (transportedGrade A e) =
      ((e : A.carrier →+ C).comp (DirectSum.coeAddMonoidHom A.grade)).comp
        (DFinsupp.mapRange.addEquiv fun m ↦
          (e.symm.toLinearEquiv.ofSubmodule' (A.grade m)).toAddEquiv).toAddMonoidHom := by
    refine DirectSum.addHom_ext fun m x ↦ ?_
    rw [DirectSum.coeAddMonoidHom_of]
    refine (e.apply_symm_apply (x : C)).symm.trans (congrArg e ?_)
    refine (DirectSum.coeAddMonoidHom_of A.grade m
      (e.symm.toLinearEquiv.ofSubmodule' (A.grade m) x)).symm.trans (congrArg _ ?_)
    exact (DFinsupp.mapRange_single (hf := fun m ↦
      map_zero (e.symm.toLinearEquiv.ofSubmodule' (A.grade m)))).symm
  change Function.Bijective (DirectSum.coeAddMonoidHom (transportedGrade A e))
  rw [h]
  exact e.bijective.comp ((DirectSum.Decomposition.isInternal A.grade).comp (AddEquiv.bijective _))

@[instance_reducible] private noncomputable def transportedGradedAlgebra
    (A : GradedDPAlgebra.{u, v} R) (e : A.carrier ≃ₐ[R] C) :
    GradedAlgebra (transportedGrade A e) where
  __ := (transportedGrade_isInternal A e).chooseDecomposition
  one_mem := by
    change e.symm 1 ∈ A.grade 0
    exact (map_one e.symm).symm ▸ SetLike.GradedOne.one_mem
  mul_mem := by
    intro i j x y hx hy
    change e.symm (x * y) ∈ A.grade (i + j)
    exact (map_mul e.symm x y).symm ▸ SetLike.mul_mem_graded hx hy

attribute [local instance] transportedGradedAlgebra

private theorem transportedStrictlyGradedComm (A : GradedDPAlgebra.{u, v} R)
    (e : A.carrier ≃ₐ[R] C) : IsStrictlyGradedComm (transportedGrade A e) where
  graded_comm hx hy := by
    apply e.symm.injective
    simpa only [map_mul, map_smul, AlgEquiv.toLinearMap_apply] using
      IsStrictlyGradedComm.graded_comm (𝒜 := A.grade) hx hy
  odd_sq_zero hx := by
    apply e.symm.injective
    simpa only [map_pow, map_zero, AlgEquiv.toLinearMap_apply] using
      IsStrictlyGradedComm.odd_sq_zero (𝒜 := A.grade) hx

attribute [local instance] transportedStrictlyGradedComm

private theorem exists_transportedDividedPowers (A : GradedDPAlgebra.{u, v} R)
    (e : A.carrier ≃ₐ[R] C) :
    ∃! δ : DividedPowerStructure (transportedGrade A e),
      ∀ n a, a ∈ positiveEvenPart A.grade → δ.dpow n (e a) = e (A.gamma.dpow n a) := by
  obtain ⟨δ, hδ, hu⟩ := existsUnique_dividedPowerStructure_of_finiteStages
    (fun _ : Finset Unit ↦ A.carrier) (fun _ ↦ A.grade) (fun _ ↦ A.gamma)
    (transportedGrade A e) (fun _ ↦ AlgHom.id R A.carrier) (fun _ ↦ e.toAlgHom)
    (fun _ _ ↦ rfl)
    (fun _ m a ha ↦ by change e.symm (e a) ∈ A.grade m; simpa using ha)
    (fun m x hx ↦ ⟨∅, e.symm x, hx, e.apply_symm_apply x⟩)
    (fun S T x y h ↦ ⟨S ∪ T, Finset.subset_union_left, Finset.subset_union_right,
      e.injective h⟩)
    (fun _ _ _ h ↦ h) (fun _ _ _ _ ↦ rfl)
  exact ⟨δ, hδ ∅, fun ε hε ↦ hu ε (fun _ ↦ hε)⟩

@[reducible] private noncomputable def transportedDPAlgebra (A : GradedDPAlgebra.{u, v} R)
    (e : A.carrier ≃ₐ[R] C) : GradedDPAlgebra.{u, w} R where
  carrier := C
  ring := inferInstance
  algebra := inferInstance
  grade := transportedGrade A e
  graded := inferInstance
  strict := inferInstance
  gamma := (exists_transportedDividedPowers A e).choose

private noncomputable def transportForward (A : GradedDPAlgebra.{u, v} R)
    (e : A.carrier ≃ₐ[R] C) : GradedDPHom A (transportedDPAlgebra A e) where
  hom := e.toAlgHom
  map_grade := fun m a ha ↦ by change e.symm (e a) ∈ A.grade m; simpa using ha
  map_dpow := (exists_transportedDividedPowers A e).choose_spec.1

private noncomputable def transportBackward (A : GradedDPAlgebra.{u, v} R)
    (e : A.carrier ≃ₐ[R] C) : GradedDPHom (transportedDPAlgebra A e) A where
  hom := e.symm.toAlgHom
  map_grade := fun _ _ ha ↦ ha
  map_dpow := by
    intro n x hx
    have ha := ringHom_mem_positiveEvenPart (transportedGrade A e) A.grade e.symm.toAlgHom
      (fun _ _ h ↦ h) hx
    apply e.injective
    change e (A.gamma.dpow n (e.symm x)) =
      e (e.symm ((transportedDPAlgebra A e).gamma.dpow n x))
    simpa only [AlgEquiv.apply_symm_apply] using
      ((exists_transportedDividedPowers A e).choose_spec.1 n (e.symm x) ha).symm

private theorem exists_equiv_max_universe (A : GradedDPAlgebra.{u, v} R) :
    ∃ (C : GradedDPAlgebra.{u, max u v} R) (f : GradedDPHom A C) (g : GradedDPHom C A),
      (∀ x, g.hom (f.hom x) = x) ∧ ∀ x, f.hom (g.hom x) = x := by
  let e₀ : A.carrier ≃+* ULift.{u} A.carrier := ULift.ringEquiv.symm
  let := ringEquivAlgebra A e₀
  let e := ringEquivAlgEquiv A e₀
  exact ⟨transportedDPAlgebra A e, transportForward A e, transportBackward A e,
    e.symm_apply_apply, e.apply_symm_apply⟩

end Transport

private theorem oneVariableExtension_comp_eq_id {R : Type u} [CommRing R]
    {A : GradedDPAlgebra.{u, v} R} {B : GradedDPAlgebra.{u, w} R}
    (f : GradedDPHom A B) (r : GradedDPHom B A) (hr : ∀ a, r.hom (f.hom a) = a)
    (d : ℕ) (hd : 0 < d)
    (g : GradedDPHom (oneVariableExtension A d hd).algebra (oneVariableExtension B d hd).algebra)
    (k : GradedDPHom (oneVariableExtension B d hd).algebra (oneVariableExtension A d hd).algebra)
    (hg₁ : ∀ a, g.hom ((oneVariableExtension A d hd).coefficient.hom a) =
      (oneVariableExtension B d hd).coefficient.hom (f.hom a))
    (hg₂ : g.hom (oneVariableExtension A d hd).generator = (oneVariableExtension B d hd).generator)
    (hk₁ : ∀ b, k.hom ((oneVariableExtension B d hd).coefficient.hom b) =
      (oneVariableExtension A d hd).coefficient.hom (r.hom b))
    (hk₂ : k.hom (oneVariableExtension B d hd).generator =
      (oneVariableExtension A d hd).generator) :
    k.comp g = GradedDPHom.id (oneVariableExtension A d hd).algebra :=
  oneVariableExtension_hom_ext
    (fun a ↦ (congrArg k.hom (hg₁ a)).trans ((hk₁ _).trans (congrArg _ (hr a))))
    ((congrArg k.hom hg₂).trans hk₂)

private theorem oneVariableExtension_inverse_lifts {R : Type u} [CommRing R]
    {A : GradedDPAlgebra.{u, v} R} {B : GradedDPAlgebra.{u, w} R}
    (f : GradedDPHom A B) (r : GradedDPHom B A)
    (hr : ∀ a, r.hom (f.hom a) = a) (hf : ∀ b, f.hom (r.hom b) = b)
    (d : ℕ) (hd : 0 < d) :
    let E := oneVariableExtension A d hd
    let F := oneVariableExtension B d hd
    ∃ g : GradedDPHom E.algebra F.algebra,
    ∃ k : GradedDPHom F.algebra E.algebra,
      (∀ a, g.hom (E.coefficient.hom a) = F.coefficient.hom (f.hom a)) ∧
      g.hom E.generator = F.generator ∧
      (∀ x, k.hom (g.hom x) = x) ∧ (∀ y, g.hom (k.hom y) = y) := by
  let E := oneVariableExtension A d hd
  let F := oneVariableExtension B d hd
  obtain ⟨g, hg, _⟩ := oneVariableExtension_existsUnique_lift A d hd F.algebra
    (F.coefficient.comp f) F.generator F.generator_mem
  obtain ⟨k, hk, _⟩ := oneVariableExtension_existsUnique_lift B d hd E.algebra
    (E.coefficient.comp r) E.generator E.generator_mem
  have hkg := oneVariableExtension_comp_eq_id f r hr d hd g k hg.1 hg.2 hk.1 hk.2
  have hgk := oneVariableExtension_comp_eq_id r f hf d hd k g hk.1 hk.2 hg.1 hg.2
  exact ⟨g, k, hg.1, hg.2, GradedDPHom.congr_hom hkg, GradedDPHom.congr_hom hgk⟩

private theorem exists_ringEquiv_finiteVariableStage {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (C : GradedDPAlgebra.{u, z} R)
    (f : GradedDPHom (setVariableAlgebra A deg hdeg) C)
    (r : GradedDPHom C (setVariableAlgebra A deg hdeg))
    (hr : ∀ x, r.hom (f.hom x) = x) (S : Finset J) :
    ∃ e : (finiteVariableAlgebra A deg hdeg S).carrier ≃+*
      finiteVariableStage C.gamma (f.hom.comp (setVariableCoefficient A deg hdeg).hom)
        (fun j ↦ f.hom (setVariableGenerator A deg hdeg j)) S,
      ∀ x, (e x : C.carrier) = f.hom ((setVariableStageInclusion A deg hdeg S).hom x) := by
  let i := f.comp (setVariableStageInclusion A deg hdeg S)
  have hi (x) : i.hom x ∈ finiteVariableStage C.gamma
      (f.hom.comp (setVariableCoefficient A deg hdeg).hom)
      (fun j ↦ f.hom (setVariableGenerator A deg hdeg j)) S :=
    map_mem_of_mem_finiteVariableStage f (f := setVariableCoefficient A deg hdeg)
      (f' := f.comp (setVariableCoefficient A deg hdeg)) (fun _ ↦ rfl) (fun j hj ↦ ⟨j, hj, rfl⟩)
      (setVariableStageInclusion_mem_finiteStage A deg hdeg S x)
  obtain ⟨s, hs⟩ := setVariableStageInclusion_exists_retraction A deg hdeg S
  have hqi (x) : (s.comp r).hom (i.hom x) = x := (congrArg s.hom (hr _)).trans (hs x)
  refine ⟨RingEquiv.ofBijective ((i.hom : _ →+* C.carrier).codRestrict _ hi)
    ⟨fun x y h ↦ Function.LeftInverse.injective hqi (congrArg Subtype.val h), fun x ↦
      ⟨(s.comp r).hom x, Subtype.ext ?_⟩⟩, fun _ ↦ rfl⟩
  refine GradedDPHom.eq_of_mem_finiteVariableStage (g := i.comp (s.comp r))
    (h := GradedDPHom.id C) (fun a ↦ ?_) (fun j hj ↦ ?_) x.property
  · have h : i.hom ((finiteVariableCoefficient A deg hdeg S).hom a) =
        f.hom ((setVariableCoefficient A deg hdeg).hom a) :=
      congrArg f.hom (setVariableStageInclusion_coefficient A deg hdeg S a)
    exact (congrArg (i.comp (s.comp r)).hom h.symm).trans ((congrArg i.hom (hqi _)).trans h)
  · have h : i.hom (finiteVariableGenerator A deg hdeg S ⟨j, hj⟩) =
        f.hom (setVariableGenerator A deg hdeg j) :=
      congrArg f.hom (setVariableStageInclusion_generator A deg hdeg S ⟨j, hj⟩)
    exact (congrArg (i.comp (s.comp r)).hom h.symm).trans ((congrArg i.hom (hqi _)).trans h)

private theorem exists_equiv_finiteVariableAlgebra_insert {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    [DecidableEq J] (S : Finset J) (j : J) (hj : j ∉ S) {B : GradedDPAlgebra.{u, z} R}
    (p : GradedDPHom (finiteVariableAlgebra A deg hdeg S) B)
    (q : GradedDPHom B (finiteVariableAlgebra A deg hdeg S))
    (hpq : ∀ x, p.hom (q.hom x) = x) (hqp : ∀ x, q.hom (p.hom x) = x) :
    let E := oneVariableExtension B (deg j) (hdeg j)
    ∃ L : GradedDPHom E.algebra (finiteVariableAlgebra A deg hdeg (insert j S)),
    ∃ M : GradedDPHom (finiteVariableAlgebra A deg hdeg (insert j S)) E.algebra,
      (∀ b, L.hom (E.coefficient.hom b) =
        (finiteVariableMap A deg hdeg (Finset.subset_insert j S)).hom (q.hom b)) ∧
      L.hom E.generator = finiteVariableGenerator A deg hdeg (insert j S) ⟨j, by simp⟩ ∧
      (∀ x, M.hom (L.hom x) = x) ∧ (∀ x, L.hom (M.hom x) = x) := by
  obtain ⟨g, k, hg, hgt, hkg, hgk⟩ := oneVariableExtension_inverse_lifts q p hpq hqp
    (deg j) (hdeg j)
  obtain ⟨l, m, hl, hlt, hml, hlm⟩ := finiteVariable_insert_inverse_lifts A deg hdeg S j hj
  exact ⟨l.comp g, k.comp m, fun b ↦ (congrArg l.hom (hg b)).trans (hl _),
    (congrArg l.hom hgt).trans hlt,
    fun x ↦ (congrArg k.hom (GradedDPHom.congr_hom hml _)).trans (hkg x),
    fun x ↦ (congrArg l.hom (hgk _)).trans (GradedDPHom.congr_hom hlm x)⟩

private theorem exists_ringEquiv_oneVariableExtension {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (C : GradedDPAlgebra.{u, z} R)
    (f : GradedDPHom (setVariableAlgebra A deg hdeg) C)
    (r : GradedDPHom C (setVariableAlgebra A deg hdeg))
    (hr : ∀ x, r.hom (f.hom x) = x) [DecidableEq J] (S : Finset J) (j : J) (hj : j ∉ S)
    {B : GradedDPAlgebra.{u, y} R}
    (p : GradedDPHom (finiteVariableAlgebra A deg hdeg S) B)
    (q : GradedDPHom B (finiteVariableAlgebra A deg hdeg S))
    (hpq : ∀ x, p.hom (q.hom x) = x) (hqp : ∀ x, q.hom (p.hom x) = x) :
    let E := oneVariableExtension B (deg j) (hdeg j)
    ∃ e : E.algebra.carrier ≃+*
      finiteVariableStage C.gamma (f.hom.comp (setVariableCoefficient A deg hdeg).hom)
        (fun j ↦ f.hom (setVariableGenerator A deg hdeg j)) (insert j S),
      (∀ b, (e (E.coefficient.hom b) : C.carrier) =
        f.hom ((setVariableStageInclusion A deg hdeg S).hom (q.hom b))) ∧
      (e E.generator : C.carrier) = f.hom (setVariableGenerator A deg hdeg j) ∧
      (∀ m x, x ∈ E.algebra.grade m ↔ (e x : C.carrier) ∈ C.grade m) ∧
      (∀ n x, x ∈ positiveEvenPart E.algebra.grade →
        C.gamma.dpow n (e x : C.carrier) = (e (E.algebra.gamma.dpow n x) : C.carrier)) := by
  obtain ⟨eT, heT⟩ := exists_ringEquiv_finiteVariableStage A deg hdeg C f r hr (insert j S)
  obtain ⟨L, M, hL, hLt, hML, hLM⟩ :=
    exists_equiv_finiteVariableAlgebra_insert A deg hdeg S j hj p q hpq hqp
  let i := (f.comp (setVariableStageInclusion A deg hdeg (insert j S))).comp L
  obtain ⟨s, hs⟩ := setVariableStageInclusion_exists_retraction A deg hdeg (insert j S)
  have hback (x) : (M.comp (s.comp r)).hom (i.hom x) = x :=
    (congrArg M.hom ((congrArg s.hom (hr _)).trans (hs _))).trans (hML x)
  let e := (RingEquiv.ofBijective L.hom.toRingHom
    ⟨Function.LeftInverse.injective hML, Function.RightInverse.surjective hLM⟩).trans eT
  have hei (x) : (e x : C.carrier) = i.hom x := heT _
  refine ⟨e, fun b ↦ (hei _).trans (congrArg f.hom ?_), (hei _).trans (congrArg f.hom ?_),
    fun m x ↦ ?_, fun n x hx ↦ ?_⟩
  · exact (congrArg _ (hL b)).trans (setVariableStageInclusion_map A deg hdeg _ _)
  · exact (congrArg _ hLt).trans (setVariableStageInclusion_generator A deg hdeg _ _)
  · rw [hei]
    refine ⟨i.map_grade m x, fun hx ↦ ?_⟩
    rw [← hback x]
    exact (M.comp (s.comp r)).map_grade m (i.hom x) hx
  · simpa only [hei] using i.map_dpow n x hx

private theorem setVariable_successor_realization {R : Type u} [CommRing R]
    (A : GradedDPAlgebra.{u, v} R) {J : Type w} (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j)
    (C : GradedDPAlgebra.{u, z} R)
    (f : GradedDPHom (setVariableAlgebra A deg hdeg) C)
    (r : GradedDPHom C (setVariableAlgebra A deg hdeg))
    (hr : ∀ x, r.hom (f.hom x) = x) (S : Finset J) (j : J) (hj : j ∉ S) :
    letI : DecidableEq J := Classical.decEq J
    let Q := fun S ↦ finiteVariableStage C.gamma
      (f.hom.comp (setVariableCoefficient A deg hdeg).hom)
      (fun j ↦ f.hom (setVariableGenerator A deg hdeg j)) S
    ∃ aS : Algebra R (Q S), letI := aS
    (∀ r : R, ((algebraMap R (Q S) r : Q S) : C.carrier) = algebraMap R C.carrier r) ∧
    ∃ Sᵢ : ℕ → Submodule R (Q S), ∃ gS : GradedAlgebra Sᵢ, letI := gS
    ∃ cS : IsStrictlyGradedComm Sᵢ, letI := cS
    ∃ δS : DividedPowerStructure Sᵢ,
      (∀ n (b : Q S), b ∈ positiveEvenPart Sᵢ →
        (δS.dpow n b : C.carrier) = C.gamma.dpow n b) ∧
      let B : GradedDPAlgebra R := ⟨Q S, inferInstance, aS, Sᵢ, gS, cS, δS⟩
      let E := oneVariableExtension B (deg j) (hdeg j)
      ∃ e : E.algebra.carrier ≃+* Q (insert j S),
        (∀ b : Q S, (e (E.coefficient.hom b) : C.carrier) = b) ∧
        (e E.generator : C.carrier) = f.hom (setVariableGenerator A deg hdeg j) ∧
        (∀ m x, x ∈ E.algebra.grade m ↔ (e x : C.carrier) ∈ C.grade m) ∧
        (∀ n x, x ∈ positiveEvenPart E.algebra.grade →
          C.gamma.dpow n (e x : C.carrier) = (e (E.algebra.gamma.dpow n x) : C.carrier)) := by
  classical
  obtain ⟨eS, heS⟩ := exists_ringEquiv_finiteVariableStage A deg hdeg C f r hr S
  let F := finiteVariableAlgebra A deg hdeg S
  let := ringEquivAlgebra F eS
  let a := ringEquivAlgEquiv F eS
  let q := transportBackward F a
  let inc := (f.comp (setVariableStageInclusion A deg hdeg S)).comp q
  have hinc (b) : inc.hom b = (b : C.carrier) :=
    (heS _).symm.trans (congrArg Subtype.val (eS.apply_symm_apply b))
  obtain ⟨e, he, he'⟩ := exists_ringEquiv_oneVariableExtension A deg hdeg C f r hr S j hj
    (transportForward F a) q a.apply_symm_apply a.symm_apply_apply
  let B := transportedDPAlgebra F a
  refine ⟨inferInstance, fun r ↦ (hinc _).symm.trans (inc.hom.commutes r), B.grade, B.graded,
    B.strict, B.gamma, fun n b hb ↦ ?_, e, fun b ↦ (he b).trans (hinc b), he'⟩
  simpa only [hinc] using (inc.map_dpow n b hb).symm

/-- Let $A$ be a graded algebra with divided powers and $J$ a set of variables with positive
degrees. There is an extension $C$ of $A$ with elements $T_j$ of the prescribed degrees such that

1. every element of $C$ lies in a finite stage, the subring generated by $A$ and the divided
powers of finitely many $T_j$; 2. the stage of $S \cup \{j\}$ is the extension of the stage of $S$
by one variable, with its grading and divided powers; 3. a homomorphism $A \to D$ of graded
algebras with divided powers extends uniquely to $C$ with prescribed homogeneous values at the
$T_j$. -/
@[stacks 0F4I "set-indexed construction"]
theorem exists_setVariableDividedPowerExtension
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    [IsStrictlyGradedComm Aᵢ] (γ : DividedPowerStructure Aᵢ)
    (J : Type w) (deg : J → ℕ) (hdeg : ∀ j, 0 < deg j) :
    ∃ (C : Type (max u v w)) (ringC : Ring C),
      letI : Ring C := ringC
      ∃ (algebraC : Algebra R C),
        letI : Algebra R C := algebraC
        ∃ (Cᵢ : ℕ → Submodule R C) (gradedC : GradedAlgebra Cᵢ),
          letI : GradedAlgebra Cᵢ := gradedC
          ∃ (strictC : IsStrictlyGradedComm Cᵢ),
            letI : IsStrictlyGradedComm Cᵢ := strictC
            ∃ (δ : DividedPowerStructure Cᵢ) (ι : A →ₐ[R] C) (T : J → C),
              Function.Injective ι ∧
              (∀ (m : ℕ) (a : A), a ∈ Aᵢ m → ι a ∈ Cᵢ m) ∧
              (∀ (n : ℕ) (a : A), a ∈ positiveEvenPart Aᵢ →
                δ.dpow n (ι a) = ι (γ.dpow n a)) ∧
              (∀ j : J, T j ∈ Cᵢ (deg j)) ∧
              (∀ x : C, ∃ S : Finset J,
                x ∈ finiteVariableStage δ ι T S) ∧
              (∀ (S : Finset J) (j : J), j ∉ S →
                letI : DecidableEq J := Classical.decEq J
                ∃ (aS : Algebra R (finiteVariableStage δ ι T S)),
                  letI : Algebra R (finiteVariableStage δ ι T S) := aS
                  (∀ r : R, ((algebraMap R (finiteVariableStage δ ι T S) r :
                    finiteVariableStage δ ι T S) : C) = algebraMap R C r) ∧
                  ∃ (Sᵢ : ℕ → Submodule R (finiteVariableStage δ ι T S))
                    (gS : GradedAlgebra Sᵢ),
                    letI : GradedAlgebra Sᵢ := gS
                    ∃ (cS : IsStrictlyGradedComm Sᵢ),
                      letI : IsStrictlyGradedComm Sᵢ := cS
                      ∃ δS : DividedPowerStructure Sᵢ,
                      (∀ (n : ℕ) (b : finiteVariableStage δ ι T S),
                        b ∈ positiveEvenPart Sᵢ →
                          (δS.dpow n b : C) = δ.dpow n (b : C)) ∧
                      (∀ hodd : Odd (deg j),
                        ∃ e : OddVariableExtension Sᵢ (deg j) ≃+*
                            finiteVariableStage δ ι T (insert j S),
                          (∀ b : finiteVariableStage δ ι T S,
                            ((e (OddVariableExtension.inclusion
                              Sᵢ (deg j) b) : finiteVariableStage δ ι T (insert j S)) : C) = b) ∧
                          ((e (OddVariableExtension.generator
                            Sᵢ (deg j)) : finiteVariableStage δ ι T (insert j S)) : C) = T j ∧
                          (∀ (m : ℕ)
                            (x : OddVariableExtension Sᵢ (deg j)),
                            x ∈
                                OddVariableExtension.grade
                                  Sᵢ (deg j) m ↔
                              (e x : C) ∈ Cᵢ m) ∧
                          (∀ (n : ℕ)
                            (x : OddVariableExtension Sᵢ (deg j)),
                            x ∈ positiveEvenPart
                              (OddVariableExtension.grade Sᵢ (deg j)) →
                            δ.dpow n (e x : C) =
                              (e ((oddVariableDividedPowerStructure
                                Sᵢ δS (deg j) (hdeg j) hodd).dpow n x) : C))) ∧
                      (∀ heven : Even (deg j),
                        letI : Fact (Even (deg j)) := ⟨heven⟩
                        ∃ e : EvenVariableAlgebra
                            (finiteVariableStage δ ι T S) ≃+*
                            finiteVariableStage δ ι T (insert j S),
                          (∀ b : finiteVariableStage δ ι T S,
                            ((e (EvenVariableAlgebra.coeffEmbedding
                              b) :
                              finiteVariableStage δ ι T (insert j S)) : C) = b) ∧
                          ((e (EvenVariableAlgebra.monomial
                            1 1) : finiteVariableStage δ ι T (insert j S)) : C) = T j ∧
                          (∀ (m : ℕ)
                            (x : EvenVariableAlgebra
                              (finiteVariableStage δ ι T S)),
                            x ∈
                                EvenVariableAlgebra.grade
                                  Sᵢ (deg j) m ↔
                              (e x : C) ∈ Cᵢ m) ∧
                          (∀ (n : ℕ)
                            (x : EvenVariableAlgebra
                              (finiteVariableStage δ ι T S)),
                            x ∈ positiveEvenPart
                              (EvenVariableAlgebra.grade Sᵢ (deg j)) →
                            δ.dpow n (e x : C) =
                              (e ((evenVariableDividedPowerStructure (deg j) (hdeg j)
                                δS).dpow n x) : C)))) ∧
              (∀ {D : Type z} [Ring D] [Algebra R D]
                  (Dᵢ : ℕ → Submodule R D) [GradedAlgebra Dᵢ]
                  [IsStrictlyGradedComm Dᵢ] (ε : DividedPowerStructure Dᵢ)
                  (f : A →ₐ[R] D) (t : J → D),
                  (∀ (m : ℕ) (a : A), a ∈ Aᵢ m → f a ∈ Dᵢ m) →
                  (∀ (n : ℕ) (a : A), a ∈ positiveEvenPart Aᵢ →
                    ε.dpow n (f a) = f (γ.dpow n a)) →
                  (∀ j : J, t j ∈ Dᵢ (deg j)) →
                  ∃! g : C →ₐ[R] D,
                    (∀ a : A, g (ι a) = f a) ∧
                    (∀ j : J, g (T j) = t j) ∧
                    (∀ (m : ℕ) (x : C), x ∈ Cᵢ m → g x ∈ Dᵢ m) ∧
                    (∀ (n : ℕ) (x : C), x ∈ positiveEvenPart Cᵢ →
                      ε.dpow n (g x) = g (δ.dpow n x))) := by
  classical
  let A₀ : GradedDPAlgebra R := ⟨A, inferInstance, inferInstance, Aᵢ, inferInstance,
    inferInstance, γ⟩
  let B := setVariableAlgebra A₀ deg hdeg
  obtain ⟨C, F, K, hKF, hFK⟩ := exists_equiv_max_universe B
  let ι := F.comp (setVariableCoefficient A₀ deg hdeg)
  refine ⟨C.carrier, C.ring, C.algebra, C.grade, C.graded, C.strict, C.gamma, ι.hom,
    fun j ↦ F.hom (setVariableGenerator A₀ deg hdeg j),
    (Function.LeftInverse.injective hKF).comp (setVariableCoefficient_injective A₀ deg hdeg),
    ι.map_grade, ι.map_dpow,
    fun j ↦ F.map_grade _ _ (setVariableGenerator_mem A₀ deg hdeg j), fun x ↦ ?_,
    fun S j hj ↦ ?_, fun {D} ringD algebraD Dᵢ gradedD strictD ε f t hf hγ ht ↦ ?_⟩
  · obtain ⟨S, hS⟩ := setVariableAlgebra_finite_support A₀ deg hdeg (K.hom x)
    have h := map_mem_of_mem_finiteVariableStage F (f := setVariableCoefficient A₀ deg hdeg)
      (f' := ι) (t' := fun j ↦ F.hom (setVariableGenerator A₀ deg hdeg j)) (S' := S)
      (fun _ ↦ rfl) (fun j hj ↦ ⟨j, hj, rfl⟩) hS
    rw [hFK] at h
    exact ⟨S, h⟩
  · obtain ⟨aS, hmapS, Sᵢ, gS, cS, δS, hδ, hE⟩ :=
      setVariable_successor_realization A₀ deg hdeg C F K hKF S j hj
    refine ⟨aS, hmapS, Sᵢ, gS, cS, δS, hδ, fun ho ↦ ?_, fun he ↦ ?_⟩
    · dsimp only at hE
      rw [oneVariableExtension, dite_eq_left ho] at hE
      exact hE
    · dsimp only at hE
      rw [oneVariableExtension, dite_eq_right (Nat.not_odd_iff_even.2 he)] at hE
      exact hE
  · let D₀ : GradedDPAlgebra R := ⟨D, ringD, algebraD, Dᵢ, gradedD, strictD, ε⟩
    obtain ⟨g, hg, hu⟩ := setVariableAlgebra_existsUnique_lift A₀ deg hdeg D₀ ⟨f, hf, hγ⟩ t ht
    refine ⟨(g.comp K).hom, ⟨fun a ↦ (congrArg g.hom (hKF _)).trans (hg.1 a),
      fun j ↦ (congrArg g.hom (hKF _)).trans (hg.2 j), (g.comp K).map_grade,
      (g.comp K).map_dpow⟩, fun k hk ↦ AlgHom.ext fun x ↦ ?_⟩
    let k₀ : GradedDPHom C D₀ := ⟨k, hk.2.2.1, hk.2.2.2⟩
    exact (congrArg k (hFK x)).symm.trans
      (GradedDPHom.congr_hom (hu (k₀.comp F) ⟨hk.1, hk.2.1⟩) (K.hom x))

end DividedPowers.TateResolution
