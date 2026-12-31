/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/StupidTruncation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.Single
public import Preliminaries.DerivedCategories.Embedding.StupidTrunc
import Preliminaries.DerivedCategories.Embedding.StupidTruncHomology

/-!
# The stupid truncations `σ^{≥a}` and their tower

For a cochain complex `K` the stupid truncations `σ^{≥a}K` are subcomplexes of `K` that grow as `a`
falls, and for each `p` there is a short exact sequence
`0 ⟶ σ^{≥p+1}K ⟶ σ^{≥p}K ⟶ (single p).obj (Kᵖ) ⟶ 0`.

## Main definitions

* `DCAG.StupidTruncation.liftStupidTrunc`: a morphism `L ⟶ K` from a complex supported on `e`
  factors through `K.stupidTrunc e`.
* `DCAG.StupidTruncation.stupidTruncTower`: the functor `i ↦ σ^{≥-i}K` from `ℤ`.
* `DCAG.StupidTruncation.stupidTruncGEShortComplex`: the short complex
  `σ^{≥p+1}K ⟶ σ^{≥p}K ⟶ (single p).obj (Kᵖ)`.

## Main results

* `DCAG.StupidTruncation.mono_ιStupidTrunc`: the inclusion of a stupid truncation is a monomorphism.
* `DCAG.StupidTruncation.stupidTruncGEShortComplex_shortExact`: the short complex above is short
  exact.
* `DCAG.StupidTruncation.isIso_homologyMap_ιStupidTruncGE`: `σ^{≥a}K ⟶ K` is an isomorphism on
  cohomology above `a`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.StupidTruncation

universe u v

section Inclusion

open HomologicalComplex ComplexShape

variable {A : Type*} [Category* A] [HasZeroMorphisms A] [HasZeroObject A]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex A c') (e : c.Embedding c')

/-- The inclusion of a stupid truncation is a monomorphism. -/
theorem mono_ιStupidTrunc [e.IsTruncGE] : Mono (ιStupidTrunc K e) := by
  refine mono_of_mono_f _ fun i' ↦ ?_
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    rw [ιStupidTrunc_f K e hi]
    infer_instance
  · exact (K.isZero_stupidTrunc_X e i' (by simpa using hi')).mono _

attribute [local instance] mono_ιStupidTrunc

/-- A morphism from a complex that is strictly supported on `e` factors through the stupid
truncation along `e`. -/
noncomputable def liftStupidTrunc [e.IsRelIff]
    {L : HomologicalComplex A c'} [L.IsStrictlySupported e] (f : L ⟶ K) :
    L ⟶ K.stupidTrunc e :=
  e.liftExtend (restrictionMap f e) (fun _ hj i' hij' ↦
    (L.isZero_X_of_isStrictlySupported e i' (hj.notMem hij')).eq_of_src _ _)

/-- The morphism `liftStupidTrunc K e f`, followed by the inclusion of the stupid truncation, is
`f`. -/
lemma liftStupidTrunc_ι [e.IsTruncGE]
    {L : HomologicalComplex A c'} [L.IsStrictlySupported e] (f : L ⟶ K) :
    liftStupidTrunc K e f ≫ ιStupidTrunc K e = f := by
  ext i'
  rw [comp_f]
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, rfl⟩ := hi'
    have h : (liftStupidTrunc K e f).f (e.f i) =
        f.f (e.f i) ≫ (K.stupidTruncXIso e rfl).inv := by
      rw [stupidTruncXIso_rfl]
      exact (e.liftExtend_f _ _ rfl).trans (Category.id_comp _)
    simp [ιStupidTrunc_f K e rfl, h]
  · exact (L.isZero_X_of_isStrictlySupported e i' (by simpa using hi')).eq_of_src _ _

end Inclusion

attribute [local instance] mono_ιStupidTrunc

section Tower

open HomologicalComplex ComplexShape

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  (K : CochainComplex C ℤ)

/-- The inclusion `σ^{≥b}K ⟶ σ^{≥a}K` for `a ≤ b`. -/
noncomputable def stupidTruncGEMapLE {a b : ℤ} (h : a ≤ b) :
    K.stupidTrunc (embeddingUpIntGE b) ⟶ K.stupidTrunc (embeddingUpIntGE a) := by
  letI := CochainComplex.isStrictlyGE_of_ge (K.stupidTrunc (embeddingUpIntGE b)) a b h
  exact liftStupidTrunc K (embeddingUpIntGE a) (ιStupidTrunc K (embeddingUpIntGE b))

/-- The inclusion `σ^{≥b}K ⟶ σ^{≥a}K`, followed by the one into `K`, is the inclusion
`σ^{≥b}K ⟶ K`. -/
lemma stupidTruncGEMapLE_ι {a b : ℤ} (h : a ≤ b) :
    stupidTruncGEMapLE K h ≫ ιStupidTrunc K (embeddingUpIntGE a) =
      ιStupidTrunc K (embeddingUpIntGE b) := by
  have := CochainComplex.isStrictlyGE_of_ge (K.stupidTrunc (embeddingUpIntGE b)) a b h
  apply liftStupidTrunc_ι

/-- The functor `i ↦ σ^{≥-i}K` from `ℤ` to cochain complexes. -/
noncomputable def stupidTruncTower : ℤ ⥤ CochainComplex C ℤ where
  obj i := K.stupidTrunc (embeddingUpIntGE (-i))
  map f := stupidTruncGEMapLE K (neg_le_neg (leOfHom f))
  map_id i := by
    apply (cancel_mono (ιStupidTrunc K (embeddingUpIntGE (-i)))).1
    simp only [stupidTruncGEMapLE_ι, Category.id_comp]
  map_comp f g := by
    apply (cancel_mono (ιStupidTrunc K (embeddingUpIntGE _))).1
    simp only [Category.assoc, stupidTruncGEMapLE_ι]

/-- The isomorphism `(σ^{≥a}K)ⁿ ≅ Kⁿ` for `n ≥ a`. -/
noncomputable abbrev stupidTruncGEXIso (a n : ℤ) (h : a ≤ n) :
    (K.stupidTrunc (embeddingUpIntGE a)).X n ≅ K.X n :=
  K.stupidTruncXIso (embeddingUpIntGE a) (i := (n - a).toNat)
    (by change a + ((n - a).toNat : ℤ) = n; lia)

/-- In a degree `n ≥ a` the inclusion `σ^{≥a}K ⟶ K` is `stupidTruncGEXIso`. -/
lemma ιStupidTruncGE_f (a n : ℤ) (h : a ≤ n) :
    (ιStupidTrunc K (embeddingUpIntGE a)).f n = (stupidTruncGEXIso K a n h).hom :=
  ιStupidTrunc_f K _ _

/-- In a degree `n ≥ b` the inclusion `σ^{≥b}K ⟶ σ^{≥a}K` is the composite of the isomorphisms with
`Kⁿ`. -/
lemma stupidTruncGEMapLE_f {a b : ℤ} (h : a ≤ b) (n : ℤ) (hn : b ≤ n) :
    (stupidTruncGEMapLE K h).f n = (stupidTruncGEXIso K b n hn).hom ≫
      (stupidTruncGEXIso K a n (h.trans hn)).inv := by
  apply (cancel_mono (stupidTruncGEXIso K a n (h.trans hn)).hom).1
  have eq := congrArg (fun f ↦ f.f n) (stupidTruncGEMapLE_ι K h)
  simpa only [HomologicalComplex.comp_f, ιStupidTruncGE_f K a n (h.trans hn),
    ιStupidTruncGE_f K b n hn, Category.assoc, Iso.inv_hom_id, Category.comp_id] using eq

/-- The stupid truncation `σ^{≥a}K` is zero below degree `a`. -/
private theorem isZero_stupidTruncGE_X (a n : ℤ) (h : n < a) :
    IsZero ((K.stupidTrunc (embeddingUpIntGE a)).X n) :=
  CochainComplex.isZero_of_isStrictlyGE _ a n h

/-- The projection of `σ^{≥p}K` to its lowest term `Kᵖ`, as a complex in degree `p`. -/
noncomputable def stupidTruncGEπ (p : ℤ) :
    K.stupidTrunc (embeddingUpIntGE p) ⟶ (single C (.up ℤ) p).obj (K.X p) :=
  mkHomToSingle (stupidTruncGEXIso K p p le_rfl).hom (fun i hi ↦
    (CochainComplex.isZero_of_isStrictlyGE (K.stupidTrunc (embeddingUpIntGE p)) p i
      (by change i + 1 = p at hi; lia)).eq_of_src _ _)

/-- In degree `p` the projection `stupidTruncGEπ K p` is the isomorphism `(σ^{≥p}K)ᵖ ≅ Kᵖ`. -/
lemma stupidTruncGEπ_f (p : ℤ) :
    (stupidTruncGEπ K p).f p = (stupidTruncGEXIso K p p le_rfl).hom ≫
      (singleObjXSelf (.up ℤ) p (K.X p)).inv :=
  mkHomToSingle_f _ _

/-- The short complex `σ^{≥p+1}K ⟶ σ^{≥p}K ⟶ (single p).obj (Kᵖ)`. -/
noncomputable def stupidTruncGEShortComplex (p : ℤ) :
    ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (stupidTruncGEMapLE K (show p ≤ p + 1 by lia)) (stupidTruncGEπ K p)
    (by
      apply to_single_hom_ext
      exact (CochainComplex.isZero_of_isStrictlyGE (K.stupidTrunc (embeddingUpIntGE (p + 1)))
        (p + 1) p (by lia)).eq_of_src _ _)

end Tower

section ShortExact

open HomologicalComplex ComplexShape

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ)

/-- In each degree the sequence `0 ⟶ σ^{≥p+1}K ⟶ σ^{≥p}K ⟶ (single p).obj (Kᵖ) ⟶ 0` splits. -/
noncomputable def stupidTruncGEShortComplexSplitting (p n : ℤ) :
    ((stupidTruncGEShortComplex K p).map (eval C (.up ℤ) n)).Splitting :=
  if hn : n = p then
    .ofIsZeroOfIsIso _ (by exact isZero_stupidTruncGE_X K (p + 1) n (by lia)) (by
      subst n
      change IsIso ((stupidTruncGEπ K p).f p)
      rw [stupidTruncGEπ_f]
      infer_instance)
  else
    .ofIsIsoOfIsZero _ (by
      change IsIso ((stupidTruncGEMapLE K (show p ≤ p + 1 by lia)).f n)
      by_cases hpn : p < n
      · rw [stupidTruncGEMapLE_f K _ n (by lia)]
        infer_instance
      · exact IsZero.isIso (isZero_stupidTruncGE_X K (p + 1) n (by lia))
          (isZero_stupidTruncGE_X K p n (by lia)) _)
      (isZero_single_obj_X (.up ℤ) p (K.X p) n hn)

/-- The sequence `0 ⟶ σ^{≥p+1}K ⟶ σ^{≥p}K ⟶ (single p).obj (Kᵖ) ⟶ 0` is short exact. -/
lemma stupidTruncGEShortComplex_shortExact (p : ℤ) :
    (stupidTruncGEShortComplex K p).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n ↦
    (stupidTruncGEShortComplexSplitting K p n).shortExact

end ShortExact

section Cohomology

open HomologicalComplex ComplexShape

/-- The inclusion `σ^{≥a}K ⟶ K` is an isomorphism on cohomology in the degrees `i > a`. -/
theorem isIso_homologyMap_ιStupidTruncGE {A : Type u} [Category.{v} A] [Abelian A]
    (K : CochainComplex A ℤ) (a i : ℤ) (hi : a < i) :
    IsIso (HomologicalComplex.homologyMap (ιStupidTrunc K (embeddingUpIntGE a)) i) :=
  K.isIso_homologyMap_ιStupidTrunc_embeddingUpIntGE a i hi

end Cohomology

end DCAG.StupidTruncation
