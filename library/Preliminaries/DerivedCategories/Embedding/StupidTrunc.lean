/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/Embedding/StupidTrunc.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# The inclusion and the projection of a stupid truncation

Let `e : c.Embedding c'` be an embedding of complex shapes and `K` a complex of shape `c'`. The
stupid truncation `K.stupidTrunc e` is `K` in the degrees in the image of `e` and zero in the
others.

## Main definitions

* `HomologicalComplex.ιStupidTrunc`: the inclusion `K.stupidTrunc e ⟶ K`, if `e` is `IsTruncGE`.
* `HomologicalComplex.πStupidTrunc`: the projection `K ⟶ K.stupidTrunc e`, if `e` is `IsTruncLE`.

## Main results

* `HomologicalComplex.isIso_ιStupidTrunc_f`, `HomologicalComplex.isIso_πStupidTrunc_f`: both are
  isomorphisms in the degrees in the image of `e`.
-/

@[expose] public section

open CategoryTheory Category Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex C c') (e : c.Embedding c')

/-- In a degree `e.f i` the isomorphism `stupidTruncXIso` is that of the extension of
`K.restriction e`. -/
lemma stupidTruncXIso_rfl [e.IsRelIff] (i : ι) :
    K.stupidTruncXIso e rfl = (K.restriction e).extendXIso e (rfl : e.f i = e.f i) :=
  Iso.trans_refl _

/-- The differential of a stupid truncation is that of `K`, up to the identifications
`stupidTruncXIso`. -/
lemma stupidTrunc_d_eq [e.IsRelIff] {i j : ι} {i' j' : ι'} (hi : e.f i = i')
    (hj : e.f j = j') :
    (K.stupidTrunc e).d i' j' = (K.stupidTruncXIso e hi).hom ≫ K.d i' j' ≫
      (K.stupidTruncXIso e hj).inv := by
  subst hi hj
  rw [stupidTruncXIso_rfl, stupidTruncXIso_rfl]
  exact (K.restriction e).extend_d_eq e rfl rfl

open Classical in
/-- The inclusion `K.stupidTrunc e ⟶ K`, for `e` with `IsTruncGE`: it is `stupidTruncXIso` in the
degrees in the image of `e` and zero in the others. -/
noncomputable def ιStupidTrunc [e.IsTruncGE] : K.stupidTrunc e ⟶ K where
  f i' := if hi' : ∃ i, e.f i = i' then (K.stupidTruncXIso e hi'.choose_spec).hom else 0
  comm' i' j' hij' := by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨j, hj⟩ := e.mem_next (by rw [← hi'.choose_spec] at hij'; exact hij')
      have hj' : ∃ k, e.f k = j' := ⟨j, hj⟩
      simp [hi', hj', stupidTrunc_d_eq K e hi'.choose_spec hj'.choose_spec]
    · exact (K.isZero_stupidTrunc_X e i' (by simpa using hi')).eq_of_src _ _

/-- In a degree `i' = e.f i` the inclusion of the stupid truncation is `stupidTruncXIso`. -/
lemma ιStupidTrunc_f [e.IsTruncGE] {i : ι} {i' : ι'} (hi' : e.f i = i') :
    (K.ιStupidTrunc e).f i' = (K.stupidTruncXIso e hi').hom := by
  have h : ∃ k, e.f k = i' := ⟨i, hi'⟩
  obtain rfl : h.choose = i := e.injective_f (by rw [h.choose_spec, hi'])
  simp [ιStupidTrunc, h]

/-- The inclusion of the stupid truncation is an isomorphism in the degrees in the image of `e`. -/
lemma isIso_ιStupidTrunc_f [e.IsTruncGE] {i : ι} {i' : ι'} (hi' : e.f i = i') :
    IsIso ((K.ιStupidTrunc e).f i') := by
  rw [K.ιStupidTrunc_f e hi']
  infer_instance

/-- The inclusion of the stupid truncation is natural in the complex. -/
@[reassoc (attr := simp)]
lemma stupidTruncMap_ιStupidTrunc [e.IsTruncGE] {K L : HomologicalComplex C c'} (φ : K ⟶ L) :
    stupidTruncMap φ e ≫ L.ιStupidTrunc e = K.ιStupidTrunc e ≫ φ := by
  ext i' : 1
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    simp [K.ιStupidTrunc_f e hi, L.ιStupidTrunc_f e hi]
  · exact (K.isZero_stupidTrunc_X e i' (by simpa using hi')).eq_of_src _ _

/-- The projection `K ⟶ K.stupidTrunc e`, for `e` with `IsTruncLE`: it extends the identity of
`K.restriction e`. -/
noncomputable def πStupidTrunc [e.IsTruncLE] : K ⟶ K.stupidTrunc e :=
  e.liftExtend (𝟙 (K.restriction e)) (fun _ hj _ hij' ↦ by
    obtain ⟨i, hi⟩ := e.mem_prev hij'
    exact absurd (hi ▸ hij') (hj.2 i))

/-- The projection to the stupid truncation is an isomorphism in the degrees in the image of `e`. -/
lemma isIso_πStupidTrunc_f [e.IsTruncLE] {i : ι} {i' : ι'} (hi' : e.f i = i') :
    IsIso ((K.πStupidTrunc e).f i') :=
  (e.isIso_liftExtend_f_iff _ _ hi').2 (by rw [id_f]; infer_instance)

end HomologicalComplex
