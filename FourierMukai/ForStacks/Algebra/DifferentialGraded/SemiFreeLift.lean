/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Order.WellFounded.ExistsForall
import FourierMukai.ForStacks.Algebra.DifferentialGraded.SemiFree
import FourierMukai.ForStacks.Algebra.DifferentialGraded.SurjectiveQuasiIso
import FourierMukai.Tags.Attribute

/-!
# Lifting morphisms out of a semi-free module through a surjective quasi-isomorphism

Let `B` be a differential graded algebra vanishing in positive (cohomological) degrees, `F` a
semi-free right differential graded `B`-module and `β : U ⟶ V` a surjective quasi-isomorphism.
This file proves [Avr98, Proposition 1.3.1]: every morphism `α : F ⟶ V` lifts to a morphism
`γ : F ⟶ U` with `γ ≫ β = α`, and two such liftings are homotopic.

The proof is the one of the source.  The basis elements `e l` are treated by decreasing degree
(increasing homological degree): the differential of `e l` is a combination of basis elements of
larger degree, on which the lifting, respectively the homotopy, is already defined, and the
obstruction to extending it to `e l` is a cocycle of the kernel of `β`, which is acyclic.

## Main definitions

* `DifferentialGradedModule.basisLiftHom`: the homomorphism of differential graded modules taking
  prescribed values on a homogeneous basis.
* `DifferentialGradedModule.basisLiftHomotopy`: the homotopy between two homomorphisms taking
  prescribed values on a homogeneous basis.

## Main results

* `WellFounded.exists_forall_of_forall_exists`: a family can be chosen by well-founded recursion
  when the condition on each value depends only on the earlier values and can be met as soon as
  the earlier values meet theirs.
* `DifferentialGradedModule.IsSemiFree.exists_comp_eq`: [Avr98, Proposition 1.3.1], existence of
  the lifting.
* `DifferentialGradedModule.IsSemiFree.homotopic_of_comp_eq`: [Avr98, Proposition 1.3.1],
  uniqueness of the lifting up to homotopy.
* `DifferentialGradedModule.exists_homogeneousMap_closed_comp_eq_zero_of_bijective_basisSum`:
  closed homogeneous maps from a module with a homogeneous basis into the kernel of a surjective
  quasi-isomorphism, with prescribed values on the basis elements of top degree.

## Implementation notes

The induction on the filtration `F^n` of the source is a well-founded recursion on the basis
elements for the relation `deg l < deg l' ≤ N`, where `N` bounds the degrees of `F`: the stage
`F^n` is spanned by the basis elements already treated.  The families of values are taken in the
homogeneous components of `U`, so that homogeneity is part of their type.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 1.3.1.

## Tags

differential graded module, semi-free, lifting, homotopy
-/

universe u v w w'

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {B : DifferentialGradedAlgebra.{u, v} R}

/-- The basis elements of degree larger than a given one and at most `N` come before it in a
well-founded order. -/
theorem wellFounded_deg_lt {Λ : Type*} (deg : Λ → ℤ) (N : ℤ) :
    WellFounded fun l' l : Λ ↦ deg l < deg l' ∧ deg l' ≤ N :=
  Subrelation.wf (r := InvImage (· < ·) fun l ↦ (N - deg l).toNat)
    (fun {l' l} h ↦ show (N - deg l').toNat < (N - deg l).toNat by lia)
    (InvImage.wf _ Nat.lt_wfRel.wf)

section basisLiftHom

variable {Λ : Type w'} {F : DifferentialGradedModule.{u, v, w} B}
  {U : DifferentialGradedModule.{u, v, w} B} {deg : Λ → ℤ} {e : Λ → F.M}
  (he : ∀ l, e l ∈ F.grading (deg l)) (hb : Function.Bijective (basisSum F e))

/-- The homomorphism of differential graded modules `F ⟶ U` taking the values `g l` on a basis
of homogeneous elements `e l` of `F`, for `g l` of the degree of `e l` and
`d (g l) = ∑ g l' · c l'` whenever `d (e l) = ∑ e l' · c l'`. -/
noncomputable def basisLiftHom (g : Λ → U.M) (hg : ∀ l, g l ∈ U.grading (deg l))
    (hd : ∀ l, U.d (g l) = basisLift hb g (F.d (e l))) : F ⟶ U where
  toFun := (basisLift hb g).restrictScalars R
  map_smul x a := map_smul (basisLift hb g) (MulOpposite.op a) x
  map_grading n x hx := mem_grading_congr (add_zero n)
    (basisLift_mem_grading hb he (fun l ↦ mem_grading_congr (add_zero _).symm (hg l)) hx)
  map_d := LinearMap.ext fun x ↦ by
    have h := d_basisLift hb he (k := 0) (fun l ↦ mem_grading_congr (add_zero _).symm (hg l)) x
    simp only [Int.negOnePow_zero, Units.val_one, one_smul, hd, sub_self, basisLift_zero,
      add_zero] at h
    exact h.symm

/-- The homomorphism prescribed by `g` on a basis is the linear map prescribed by `g`. -/
@[simp]
theorem basisLiftHom_toFun_apply (g : Λ → U.M) (hg : ∀ l, g l ∈ U.grading (deg l))
    (hd : ∀ l, U.d (g l) = basisLift hb g (F.d (e l))) (x : F.M) :
    (basisLiftHom he hb g hg hd).toFun x = basisLift hb g x :=
  rfl

/-- The homotopy between two homomorphisms `γ γ' : F ⟶ U` taking the values `s l` on a basis of
homogeneous elements `e l` of `F`, for `s l` of degree one less than `e l` and
`γ (e l) - γ' (e l) = d (s l) + ∑ s l' · c l'` whenever `d (e l) = ∑ e l' · c l'`. -/
noncomputable def basisLiftHomotopy (γ γ' : F ⟶ U) (s : Λ → U.M)
    (hs : ∀ l, s l ∈ U.grading (deg l + -1))
    (hd : ∀ l, γ.toFun (e l) - γ'.toFun (e l) = U.d (s l) + basisLift hb s (F.d (e l))) :
    Homotopy γ γ' where
  toLinearMap := basisLift hb s
  map_grading _ _ hx := basisLift_mem_grading hb he hs hx
  homotopy_eq x := by
    have h := d_basisLift hb he hs x
    simp only [Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul,
      one_smul, sub_neg_eq_add, ← hd] at h
    rw [h, basisLift_sub, γ.basisLift_toFun hb, γ'.basisLift_toFun hb]
    abel

end basisLiftHom

section lifting

variable {Λ : Type w'} {F U V : DifferentialGradedModule.{u, v, w} B} {deg : Λ → ℤ} {e : Λ → F.M}
  (he : ∀ l, e l ∈ F.grading (deg l)) (hb : Function.Bijective (basisSum F e))

/-- If `β (g l) = α (e l)` for the basis elements `e l` occurring in `x`, then `β` carries the
value at `x` of the map prescribed by `g` to `α x`. -/
theorem Hom.toFun_basisLift_eq (β : U ⟶ V) (α : F ⟶ V) {g : Λ → U.M} {x : F.M}
    (h : ∀ l, basisRepr hb x l ≠ 0 → β.toFun (g l) = α.toFun (e l)) :
    β.toFun (basisLift hb g x) = α.toFun x := by
  rw [β.toFun_basisLift hb, ← α.basisLift_toFun hb]
  exact basisLift_congr hb h

/-- If `β (g l) = 0` for the basis elements `e l` occurring in `x`, then `β` kills the value at
`x` of the map prescribed by `g`. -/
theorem Hom.toFun_basisLift_eq_zero (β : U ⟶ V) {g : Λ → U.M} {x : F.M}
    (h : ∀ l, basisRepr hb x l ≠ 0 → β.toFun (g l) = 0) : β.toFun (basisLift hb g x) = 0 := by
  rw [β.toFun_basisLift hb, ← basisLift_zero hb x]
  exact basisLift_congr hb h

include he in
/-- If the map `T` prescribed by a family `g` of elements of the degrees of the basis commutes
with the differentials on the basis elements occurring in `d x`, then `T (d x)` is a cocycle. -/
theorem d_basisLift_d_eq_zero {g : Λ → U.M} (hg : ∀ l, g l ∈ U.grading (deg l)) {x : F.M}
    (h : ∀ l, basisRepr hb (F.d x) l ≠ 0 → U.d (g l) = basisLift hb g (F.d (e l))) :
    U.d (basisLift hb g (F.d x)) = 0 := by
  have hdd : F.d (F.d x) = 0 := LinearMap.congr_fun F.d_comp_d x
  rw [d_basisLift hb he (k := 0) fun l ↦ mem_grading_congr (add_zero _).symm (hg l), hdd,
    map_zero, smul_zero, zero_add, ← basisLift_zero hb (F.d x)]
  exact basisLift_congr hb fun l hl ↦ by
    rw [h l hl, Int.negOnePow_zero, Units.val_one, one_smul, sub_self]

include he in
/-- If the map `σ` prescribed by a family `s` of elements of degrees one less than those of the
basis satisfies `γ - γ' = d ∘ σ + σ ∘ d` on the basis elements occurring in `d x`, then
`d (σ (d x)) = γ (d x) - γ' (d x)`. -/
theorem d_basisLift_d_eq_sub (γ γ' : F ⟶ U) {s : Λ → U.M}
    (hs : ∀ l, s l ∈ U.grading (deg l + -1)) {x : F.M}
    (h : ∀ l, basisRepr hb (F.d x) l ≠ 0 →
      γ.toFun (e l) - γ'.toFun (e l) = U.d (s l) + basisLift hb s (F.d (e l))) :
    U.d (basisLift hb s (F.d x)) = γ.toFun (F.d x) - γ'.toFun (F.d x) := by
  have hdd : F.d (F.d x) = 0 := LinearMap.congr_fun F.d_comp_d x
  rw [d_basisLift hb he hs, hdd, map_zero, smul_zero, zero_add, ← γ.basisLift_toFun hb,
    ← γ'.basisLift_toFun hb, ← basisLift_sub]
  exact basisLift_congr hb fun l hl ↦ by
    rw [h l hl, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul,
      one_smul, sub_neg_eq_add]

variable (hB : ∀ k : ℤ, 0 < k → B.grading k = ⊥) {N : ℤ} (hN : ∀ k : ℤ, N < k → F.grading k = ⊥)

include he hB hN in
/-- **The inductive step of the lifting** [Avr98, Proposition 1.3.1].  Let `β : U ⟶ V` be a
surjective quasi-isomorphism and `α : F ⟶ V` a homomorphism.  If values `g l'` with
`β (g l') = α (e l')` and `d (g l') = γ (d (e l'))` are given on the basis elements `e l'` of
degree larger than that of `e l`, where `γ` is the map prescribed by `g`, then there is such a
value on `e l`. -/
theorem exists_lift_basis (α : F ⟶ V) (β : U ⟶ V) (hβ : Function.Surjective β.toFun)
    (hβq : QuasiIso ((forgetToCochainComplex B).map β)) (g : ∀ l, U.grading (deg l)) (l : Λ)
    (ih : ∀ l', deg l < deg l' ∧ deg l' ≤ N → β.toFun (g l') = α.toFun (e l') ∧
      U.d (g l') = basisLift hb (fun m ↦ (g m : U.M)) (F.d (e l'))) :
    ∃ u : U.grading (deg l), β.toFun u = α.toFun (e l) ∧
      U.d u = basisLift hb (fun m ↦ (g m : U.M)) (F.d (e l)) := by
  have hsupp (l' : Λ) (h : basisRepr hb (F.d (e l)) l' ≠ 0) :=
    ih l' (deg_lt_of_basisRepr_d_basis_ne_zero hb hB hN he h)
  obtain ⟨u, hu, hβu⟩ := Hom.exists_mem_grading_of_surjective hβ (α.map_grading _ _ (he l))
  have hαd : α.toFun (F.d (e l)) = V.d (α.toFun (e l)) := LinearMap.congr_fun α.map_d _
  have hβd : β.toFun (U.d u) = V.d (β.toFun u) := LinearMap.congr_fun β.map_d _
  have hdd : U.d (U.d u) = 0 := LinearMap.congr_fun U.d_comp_d u
  obtain ⟨y, hy, hβy, hdy⟩ := β.exists_d_eq_of_surjective_of_quasiIso hβ hβq (n := deg l)
    (z := basisLift hb (fun m ↦ (g m : U.M)) (F.d (e l)) - U.d u)
    (sub_mem (mem_grading_congr (add_zero _) (basisLift_mem_grading hb he (k := 0)
      (fun m ↦ mem_grading_congr (add_zero _).symm (g m).2) (F.d_mem _ _ (he l))))
      (U.d_mem _ _ hu))
    (by rw [map_sub, d_basisLift_d_eq_zero he hb (fun m ↦ (g m).2) fun l' h ↦ (hsupp l' h).2,
      hdd, sub_zero])
    (by rw [map_sub, β.toFun_basisLift_eq hb α fun l' h ↦ (hsupp l' h).1, hαd, hβd, hβu,
      sub_self])
  exact ⟨⟨u + y, add_mem hu hy⟩, by rw [map_add, hβy, add_zero, hβu], by rw [map_add, hdy]; abel⟩

include he hb hB hN in
/-- **Lifting through a surjective quasi-isomorphism**, for a module with a homogeneous basis:
if the algebra vanishes in positive degrees and `F` is bounded above with a homogeneous basis,
every homomorphism `α : F ⟶ V` factors through a surjective quasi-isomorphism `β : U ⟶ V`. -/
theorem exists_comp_eq_of_bijective_basisSum (α : F ⟶ V) (β : U ⟶ V)
    (hβ : Function.Surjective β.toFun) (hβq : QuasiIso ((forgetToCochainComplex B).map β)) :
    ∃ γ : F ⟶ U, γ ≫ β = α := by
  obtain ⟨g, hg⟩ := (wellFounded_deg_lt deg N).exists_forall_of_forall_exists
    (X := fun l ↦ U.grading (deg l))
    (fun g l u ↦ β.toFun u = α.toFun (e l) ∧
      U.d u = basisLift hb (fun m ↦ (g m : U.M)) (F.d (e l)))
    (fun g g' l h u hu ↦ ⟨hu.1, hu.2.trans (basisLift_congr hb fun l' hl' ↦ congrArg Subtype.val
      (h l' (deg_lt_of_basisRepr_d_basis_ne_zero hb hB hN he hl')))⟩)
    (fun g l ih ↦ exists_lift_basis he hb hB hN α β hβ hβq g l ih)
  refine ⟨basisLiftHom he hb (fun l ↦ (g l : U.M)) (fun l ↦ (g l).2) fun l ↦ (hg l).2,
    Hom.ext (LinearMap.ext fun x ↦ ?_)⟩
  exact β.toFun_basisLift_eq hb α fun l _ ↦ (hg l).1

include he hB hN in
/-- **The inductive step of the homotopy** [Avr98, Proposition 1.3.1].  Let `β : U ⟶ V` be a
surjective quasi-isomorphism and `γ γ' : F ⟶ U` with `γ ≫ β = γ' ≫ β`.  If values `s l'` with
`β (s l') = 0` and `γ (e l') - γ' (e l') = d (s l') + σ (d (e l'))` are given on the basis
elements `e l'` of degree larger than that of `e l`, where `σ` is the map prescribed by `s`, then
there is such a value on `e l`. -/
theorem exists_homotopy_basis (β : U ⟶ V) (hβ : Function.Surjective β.toFun)
    (hβq : QuasiIso ((forgetToCochainComplex B).map β)) {γ γ' : F ⟶ U} (h : γ ≫ β = γ' ≫ β)
    (s : ∀ l, U.grading (deg l + -1)) (l : Λ)
    (ih : ∀ l', deg l < deg l' ∧ deg l' ≤ N → β.toFun (s l') = 0 ∧
      γ.toFun (e l') - γ'.toFun (e l') =
        U.d (s l') + basisLift hb (fun m ↦ (s m : U.M)) (F.d (e l'))) :
    ∃ t : U.grading (deg l + -1), β.toFun t = 0 ∧
      γ.toFun (e l) - γ'.toFun (e l) =
        U.d t + basisLift hb (fun m ↦ (s m : U.M)) (F.d (e l)) := by
  have hsupp (l' : Λ) (h : basisRepr hb (F.d (e l)) l' ≠ 0) :=
    ih l' (deg_lt_of_basisRepr_d_basis_ne_zero hb hB hN he h)
  have hβγ (x : F.M) : β.toFun (γ.toFun x) = β.toFun (γ'.toFun x) :=
    congrArg (fun f : F ⟶ V ↦ f.toFun x) h
  have hγd : U.d (γ.toFun (e l)) = γ.toFun (F.d (e l)) := (LinearMap.congr_fun γ.map_d _).symm
  have hγ'd : U.d (γ'.toFun (e l)) = γ'.toFun (F.d (e l)) :=
    (LinearMap.congr_fun γ'.map_d _).symm
  obtain ⟨t, ht, hβt, hdt⟩ := β.exists_d_eq_of_surjective_of_quasiIso hβ hβq (n := deg l + -1)
    (z := γ.toFun (e l) - γ'.toFun (e l) - basisLift hb (fun m ↦ (s m : U.M)) (F.d (e l)))
    (sub_mem (sub_mem (mem_grading_congr (by ring) (γ.map_grading _ _ (he l)))
        (mem_grading_congr (by ring) (γ'.map_grading _ _ (he l))))
      (mem_grading_congr (by ring) (basisLift_mem_grading hb he (fun m ↦ (s m).2)
        (F.d_mem _ _ (he l)))))
    (by rw [map_sub, map_sub, hγd, hγ'd,
      d_basisLift_d_eq_sub he hb γ γ' (fun m ↦ (s m).2) fun l' h ↦ (hsupp l' h).2, sub_self])
    (by rw [map_sub, map_sub, hβγ, sub_self, zero_sub, neg_eq_zero,
      β.toFun_basisLift_eq_zero hb fun l' h ↦ (hsupp l' h).1])
  exact ⟨⟨t, ht⟩, hβt, by rw [hdt]; abel⟩

include he hb hB hN in
/-- **Uniqueness up to homotopy of liftings through a surjective quasi-isomorphism**, for a
module with a homogeneous basis: if the algebra vanishes in positive degrees and `F` is bounded
above with a homogeneous basis, two homomorphisms `F ⟶ U` with the same composite with a
surjective quasi-isomorphism `β : U ⟶ V` are homotopic. -/
theorem homotopic_of_comp_eq_of_bijective_basisSum (β : U ⟶ V)
    (hβ : Function.Surjective β.toFun) (hβq : QuasiIso ((forgetToCochainComplex B).map β))
    {γ γ' : F ⟶ U} (h : γ ≫ β = γ' ≫ β) : Homotopic γ γ' := by
  obtain ⟨s, hs⟩ := (wellFounded_deg_lt deg N).exists_forall_of_forall_exists
    (X := fun l ↦ U.grading (deg l + -1))
    (fun s l t ↦ β.toFun t = 0 ∧ γ.toFun (e l) - γ'.toFun (e l) =
      U.d t + basisLift hb (fun m ↦ (s m : U.M)) (F.d (e l)))
    (fun s s' l h t ht ↦ ⟨ht.1, ht.2.trans (congrArg (U.d t + ·) (basisLift_congr hb
      fun l' hl' ↦ congrArg Subtype.val
        (h l' (deg_lt_of_basisRepr_d_basis_ne_zero hb hB hN he hl'))))⟩)
    (fun s l ih ↦ exists_homotopy_basis he hb hB hN β hβ hβq h s l ih)
  exact ⟨basisLiftHomotopy he hb γ γ' (fun l ↦ (s l : U.M)) (fun l ↦ (s l).2) fun l ↦ (hs l).2⟩

end lifting

variable {F U V : DifferentialGradedModule.{u, v, w} B}

/-- **Proposition 1.3.1** [Avr98], existence. A morphism from a semi-free module lifts through a
surjective quasi-isomorphism.

Source statement: "If $F$ is a semi-free DG module over a DG algebra $A$, then each diagram of
morphisms of DG modules over $A$ represented by solid arrows […] with a surjective quasi-isomorphism
$\beta$ can be completed to a commutative diagram by a morphism $\gamma$, that is defined uniquely
up to $A$–linear homotopy." The solid arrows of the diagram are $\alpha\colon F\to V$ and
$\beta\colon U\to V$, and $\gamma\colon F\to U$.

This is the existence of `γ`; the uniqueness is
`DifferentialGradedModule.IsSemiFree.homotopic_of_comp_eq`. The hypothesis `hB` is the source's
standing convention that $A_i = 0$ for $i < 0$, in the cohomological grading. -/
@[paper Avr98 "1.3.1" "(existence)"]
theorem IsSemiFree.exists_comp_eq [F.IsSemiFree] (hB : ∀ k : ℤ, 0 < k → B.grading k = ⊥)
    (α : F ⟶ V) (β : U ⟶ V) (hβ : Function.Surjective β.toFun)
    (hβq : QuasiIso ((forgetToCochainComplex B).map β)) : ∃ γ : F ⟶ U, γ ≫ β = α := by
  obtain ⟨⟨N, hN⟩, Λ, deg, e, he, hb⟩ := isSemiFree_iff.1 ‹F.IsSemiFree›
  exact exists_comp_eq_of_bijective_basisSum he hb hB hN α β hβ hβq

/-- **Proposition 1.3.1** [Avr98], uniqueness up to homotopy. Two liftings of a morphism from a
semi-free module through a surjective quasi-isomorphism are homotopic.

Source statement: "If $F$ is a semi-free DG module over a DG algebra $A$, then each diagram of
morphisms of DG modules over $A$ represented by solid arrows […] with a surjective quasi-isomorphism
$\beta$ can be completed to a commutative diagram by a morphism $\gamma$, that is defined uniquely
up to $A$–linear homotopy." The solid arrows of the diagram are $\alpha\colon F\to V$ and
$\beta\colon U\to V$, and $\gamma\colon F\to U$.

This is the clause "defined uniquely up to $A$–linear homotopy"; the existence is
`DifferentialGradedModule.IsSemiFree.exists_comp_eq`. The hypothesis `hB` is the source's standing
convention that $A_i = 0$ for $i < 0$, in the cohomological grading. -/
@[paper Avr98 "1.3.1" "(uniqueness up to homotopy)"]
theorem IsSemiFree.homotopic_of_comp_eq [F.IsSemiFree]
    (hB : ∀ k : ℤ, 0 < k → B.grading k = ⊥) (β : U ⟶ V) (hβ : Function.Surjective β.toFun)
    (hβq : QuasiIso ((forgetToCochainComplex B).map β)) {γ γ' : F ⟶ U}
    (h : γ ≫ β = γ' ≫ β) : Homotopic γ γ' := by
  obtain ⟨⟨N, hN⟩, Λ, deg, e, he, hb⟩ := isSemiFree_iff.1 ‹F.IsSemiFree›
  exact homotopic_of_comp_eq_of_bijective_basisSum he hb hB hN β hβ hβq h

section ClosedLift

variable {Λ : Type w'} {F U V : DifferentialGradedModule.{u, v, w} B} {deg : Λ → ℤ}
  {e : Λ → F.M} (he : ∀ l, e l ∈ F.grading (deg l)) (hb : Function.Bijective (basisSum F e))

include he in
/-- If the map `T` prescribed on a basis by a family `g` of elements of the degrees of the basis
raised by `n` satisfies $\partial T=(-1)^nT\partial$ on the basis elements occurring in
`d x`, then `T (d x)` is a cocycle. -/
theorem d_basisLift_d_eq_zero_of_forall {n : ℤ} {g : Λ → U.M}
    (hg : ∀ l, g l ∈ U.grading (deg l + n)) {x : F.M}
    (h : ∀ l, basisRepr hb (F.d x) l ≠ 0 →
      U.d (g l) = (n.negOnePow : ℤ) • basisLift hb g (F.d (e l))) :
    U.d (basisLift hb g (F.d x)) = 0 := by
  have hdd : F.d (F.d x) = 0 := LinearMap.congr_fun F.d_comp_d x
  rw [d_basisLift hb he hg, hdd, map_zero, smul_zero, zero_add, ← basisLift_zero hb (F.d x)]
  exact basisLift_congr hb fun l hl ↦ by rw [h l hl, sub_self]

variable (hB : ∀ k : ℤ, 0 < k → B.grading k = ⊥) {N : ℤ} (hN : ∀ k : ℤ, N < k → F.grading k = ⊥)

include he hB hN in
/-- The inductive step of the construction of a closed homogeneous map of degree `n` into the
kernel of a surjective quasi-isomorphism `β : U ⟶ V`, with prescribed values `w l` of degree
zero on the basis elements of degree `-n`, when `U` vanishes in positive degrees: if values
`g l'` with `β (g l') = 0` and $\partial g_{l'}=(-1)^nT(\partial e_{l'})$ are given on the
basis elements `e l'` of degree larger than that of `e l`, where `T` is the map prescribed by
`g`, then there is such a value on `e l`. -/
theorem exists_closed_lift_basis (hU : ∀ k : ℤ, 0 < k → U.grading k = ⊥) (β : U ⟶ V)
    (hβ : Function.Surjective β.toFun) (hβq : QuasiIso ((forgetToCochainComplex B).map β))
    (n : ℤ) (w : Λ → U.M) (hw : ∀ l, deg l + n = 0 → w l ∈ U.grading 0)
    (hβw : ∀ l, deg l + n = 0 → β.toFun (w l) = 0) (g : ∀ l, U.grading (deg l + n)) (l : Λ)
    (ih : ∀ l', deg l < deg l' ∧ deg l' ≤ N → β.toFun (g l') = 0 ∧
      U.d (g l') = (n.negOnePow : ℤ) • basisLift hb (fun m ↦ (g m : U.M)) (F.d (e l'))) :
    ∃ y : U.grading (deg l + n), β.toFun y = 0 ∧
      U.d y = (n.negOnePow : ℤ) • basisLift hb (fun m ↦ (g m : U.M)) (F.d (e l)) ∧
      (deg l + n = 0 → (y : U.M) = w l) := by
  have hmem : basisLift hb (fun m ↦ (g m : U.M)) (F.d (e l)) ∈ U.grading (deg l + 1 + n) :=
    basisLift_mem_grading hb he (fun m ↦ (g m).2) (F.d_mem _ _ (he l))
  have hbot : ∀ {k : ℤ} {z : U.M}, 0 < k → z ∈ U.grading k → z = 0 := fun hk hz ↦
    (Submodule.mem_bot R).1 (hU _ hk ▸ hz)
  rcases lt_trichotomy (deg l + n) 0 with hlt | heq | hgt
  · have hsupp (l' : Λ) (h : basisRepr hb (F.d (e l)) l' ≠ 0) :=
      ih l' (deg_lt_of_basisRepr_d_basis_ne_zero hb hB hN he h)
    obtain ⟨y, hy, hβy, hdy⟩ := β.exists_d_eq_of_surjective_of_quasiIso hβ hβq (n := deg l + n)
      (z := (n.negOnePow : ℤ) • basisLift hb (fun m ↦ (g m : U.M)) (F.d (e l)))
      (zsmul_mem (mem_grading_congr (by ring) hmem) _)
      (by rw [map_zsmul, d_basisLift_d_eq_zero_of_forall he hb (fun m ↦ (g m).2)
        fun l' h ↦ (hsupp l' h).2, smul_zero])
      (by rw [map_zsmul, β.toFun_basisLift_eq_zero hb fun l' h ↦ (hsupp l' h).1, smul_zero])
    exact ⟨⟨y, hy⟩, hβy, hdy, fun h ↦ absurd h hlt.ne⟩
  · have hd0 : U.d (w l) = 0 := hbot (by lia) (U.d_mem 0 _ (hw l heq))
    exact ⟨⟨w l, mem_grading_congr heq.symm (hw l heq)⟩, hβw l heq,
      by rw [hd0, hbot (by lia) hmem, smul_zero], fun _ ↦ rfl⟩
  · exact ⟨0, map_zero _, by rw [hbot (by lia) hmem, smul_zero]; exact map_zero _,
      fun h ↦ absurd h hgt.ne'⟩

include he hb hB hN in
/-- **Closed homogeneous maps into the kernel of a surjective quasi-isomorphism**, for a module
`F` with a homogeneous basis: if the algebra vanishes in positive degrees, `F` is bounded above
and `U` vanishes in positive degrees, then for a surjective quasi-isomorphism `β : U ⟶ V` and
elements `w l` of degree zero in the kernel of `β`, attached to the basis elements `e l` of
degree `-n`, there is a closed homogeneous map `T : F → U` of degree `n` with `β ∘ T = 0` and
`T (e l) = w l` for the basis elements of degree `-n`. -/
theorem exists_homogeneousMap_closed_comp_eq_zero_of_bijective_basisSum
    (hU : ∀ k : ℤ, 0 < k → U.grading k = ⊥) (β : U ⟶ V) (hβ : Function.Surjective β.toFun)
    (hβq : QuasiIso ((forgetToCochainComplex B).map β)) (n : ℤ) (w : Λ → U.M)
    (hw : ∀ l, deg l + n = 0 → w l ∈ U.grading 0)
    (hβw : ∀ l, deg l + n = 0 → β.toFun (w l) = 0) :
    ∃ T : HomogeneousMap B F U n, homogeneousMapDifferential B T = 0 ∧
      β.toFun ∘ₗ T.1 = 0 ∧ ∀ l, deg l + n = 0 → T.1 (e l) = w l := by
  obtain ⟨g, hg⟩ := (wellFounded_deg_lt deg N).exists_forall_of_forall_exists
    (X := fun l ↦ U.grading (deg l + n))
    (fun g l y ↦ β.toFun y = 0 ∧
      U.d y = (n.negOnePow : ℤ) • basisLift hb (fun m ↦ (g m : U.M)) (F.d (e l)) ∧
      (deg l + n = 0 → (y : U.M) = w l))
    (fun g g' l h y hy ↦ ⟨hy.1, hy.2.1.trans (congrArg ((n.negOnePow : ℤ) • ·)
      (basisLift_congr hb fun l' hl' ↦ congrArg Subtype.val
        (h l' (deg_lt_of_basisRepr_d_basis_ne_zero hb hB hN he hl')))), hy.2.2⟩)
    (fun g l ih ↦ exists_closed_lift_basis he hb hB hN hU β hβ hβq n w hw hβw g l
      fun l' hl' ↦ ⟨(ih l' hl').1, (ih l' hl').2.1⟩)
  refine ⟨⟨(basisLift hb fun l ↦ (g l : U.M)).restrictScalars R,
    fun _ _ hx ↦ basisLift_mem_grading hb he (fun l ↦ (g l).2) hx,
    fun a x ↦ map_smul (basisLift hb fun l ↦ (g l : U.M)) (MulOpposite.op a) x⟩,
    Subtype.ext (LinearMap.ext fun x ↦ ?_),
    LinearMap.ext fun x ↦ β.toFun_basisLift_eq_zero hb fun l _ ↦ (hg l).1,
    fun l hl ↦ (basisLift_basis hb _ l).trans ((hg l).2.2 hl)⟩
  have h := d_basisLift hb he (fun l ↦ (g l).2) x
  have h0 : basisLift hb (fun l ↦ U.d (g l) -
      (n.negOnePow : ℤ) • basisLift hb (fun l ↦ (g l : U.M)) (F.d (e l))) x = 0 :=
    (basisLift_congr hb fun l _ ↦ by rw [(hg l).2.1, sub_self]).trans (basisLift_zero hb x)
  rw [h0, add_zero, ← Int.cast_smul_eq_zsmul R, DifferentialGraded.intCast_negOnePow] at h
  exact sub_eq_zero.2 h

end ClosedLift

end DifferentialGradedModule
