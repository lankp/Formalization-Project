/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/StupidTruncationLE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Single
public import Preliminaries.DerivedCategories.Embedding.StupidTrunc

/-!
# The stupid truncations `σ^{≤p}` and the stupid filtration

For a cochain complex `K` the stupid truncations `σ^{≤p}K` are quotients of `K`, with projections
`σ^{≤p}K ⟶ σ^{≤p-1}K`. The kernel of such a projection is the term `Kᵖ` in degree `p`, so that in
the derived category there is a distinguished triangle
`σ^{≤p}K ⟶ σ^{≤p-1}K ⟶ (Kᵖ)⟦1 - p⟧ ⟶ (σ^{≤p}K)⟦1⟧`.

## Main definitions

* `DCAG.StupidTruncation.descStupidTrunc`: a morphism `K ⟶ L` to a complex supported on `e` factors
  through `K.stupidTrunc e`.
* `DCAG.StupidTruncation.stupidTruncLEShortComplex`: the short complex
  `(single p).obj (Kᵖ) ⟶ σ^{≤p}K ⟶ σ^{≤p'}K`, for `p' + 1 = p`.
* `DCAG.StupidTruncation.stupidFiltration`: the objects `σ^{≤p}K` of the derived category, for
  `p : ℕ`.

## Main results

* `DCAG.StupidTruncation.stupidTruncLEShortComplex_shortExact`: the short complex above is short
  exact.
* `DCAG.StupidTruncation.exists_distTriang_stupidTruncLE`,
  `DCAG.StupidTruncation.exists_distTriang_stupidFiltration`: the distinguished triangle above.
* `DCAG.StupidTruncation.isIso_stupidTruncLEι`: `σ^{≤p}K` is `Kᵖ`, if `K` is zero below degree `p`.
* `DCAG.StupidTruncation.isIso_πStupidTruncLE`: `K ⟶ σ^{≤p}K` is an isomorphism, if `K` is zero
  above degree `p`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace DCAG.StupidTruncation

universe w v u

section Projection

open HomologicalComplex ComplexShape

variable {A : Type*} [Category* A] [HasZeroMorphisms A] [HasZeroObject A]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex A c') (e : c.Embedding c')

open Classical in
/-- The component of `descStupidTrunc` in degree `i'`: that of `f` in the degrees in the image of
`e`, zero in the others. -/
noncomputable abbrev descStupidTruncf [e.IsRelIff] {L : HomologicalComplex A c'} (f : K ⟶ L)
    (i' : ι') : (K.stupidTrunc e).X i' ⟶ L.X i' :=
  if hi' : ∃ i, e.f i = i' then (K.stupidTruncXIso e hi'.choose_spec).hom ≫ f.f i' else 0

/-- In a degree `i' = e.f i` the component `descStupidTruncf` is that of `f`. -/
lemma descStupidTruncf_eq [e.IsRelIff] {L : HomologicalComplex A c'} (f : K ⟶ L)
    {i : ι} {i' : ι'} (hi' : e.f i = i') :
    descStupidTruncf K e f i' = (K.stupidTruncXIso e hi').hom ≫ f.f i' := by
  have h : ∃ k, e.f k = i' := ⟨i, hi'⟩
  have : h.choose = i := e.injective_f (by rw [h.choose_spec, hi'])
  grind

/-- A morphism to a complex that is strictly supported on `e` factors through the stupid truncation
along `e`. -/
noncomputable def descStupidTrunc [e.IsTruncLE] {L : HomologicalComplex A c'}
    [L.IsStrictlySupported e] (f : K ⟶ L) : K.stupidTrunc e ⟶ L where
  f i' := descStupidTruncf K e f i'
  comm' i' j' hij' := by
    by_cases hj' : ∃ j, e.f j = j'
    · obtain ⟨j, hj⟩ := hj'
      obtain ⟨i, hi⟩ := e.mem_prev (by rw [hj]; exact hij')
      rw [descStupidTruncf_eq K e f hi, descStupidTruncf_eq K e f hj,
        K.stupidTrunc_d_eq e hi hj]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, HomologicalComplex.Hom.comm]
    · exact (L.isZero_X_of_isStrictlySupported e j' (by simpa using hj')).eq_of_tgt _ _

/-- In a degree `i' = e.f i` the morphism `descStupidTrunc K e f` is `f`. -/
lemma descStupidTrunc_f [e.IsTruncLE] {L : HomologicalComplex A c'} [L.IsStrictlySupported e]
    (f : K ⟶ L) {i : ι} {i' : ι'} (hi : e.f i = i') :
    (descStupidTrunc K e f).f i' = (K.stupidTruncXIso e hi).hom ≫ f.f i' :=
  descStupidTruncf_eq K e f hi

/-- In a degree `i' = e.f i` the projection to the stupid truncation is the inverse of
`stupidTruncXIso`. -/
lemma πStupidTrunc_f [e.IsTruncLE] {i : ι} {i' : ι'} (hi : e.f i = i') :
    (K.πStupidTrunc e).f i' = (K.stupidTruncXIso e hi).inv := by
  subst hi
  rw [stupidTruncXIso_rfl]
  exact (e.liftExtend_f _ _ rfl).trans ((Category.id_comp _).trans (Category.id_comp _))

end Projection

section Tower

open HomologicalComplex ComplexShape

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  (K : CochainComplex C ℤ)

/-- The embedding `embeddingUpIntLE a` takes `a - n` to `n`, for `n ≤ a`. -/
private theorem embeddingUpIntLE_f_toNat (a n : ℤ) (h : n ≤ a) :
    (embeddingUpIntLE a).f (a - n).toNat = n := by
  change a - ((a - n).toNat : ℤ) = n
  lia

/-- The isomorphism `(σ^{≤a}K)ⁿ ≅ Kⁿ` for `n ≤ a`. -/
noncomputable abbrev stupidTruncLEXIso (a n : ℤ) (h : n ≤ a) :
    (K.stupidTrunc (embeddingUpIntLE a)).X n ≅ K.X n :=
  K.stupidTruncXIso (embeddingUpIntLE a) (i := (a - n).toNat)
    (by change a - ((a - n).toNat : ℤ) = n; lia)

/-- The projection `K ⟶ σ^{≤a}K` is an isomorphism in the degrees `n ≤ a`. -/
lemma isIso_πStupidTruncLE_f (a n : ℤ) (h : n ≤ a) :
    IsIso ((K.πStupidTrunc (embeddingUpIntLE a)).f n) :=
  K.isIso_πStupidTrunc_f _ (embeddingUpIntLE_f_toNat a n h)

/-- The projection `σ^{≤b}K ⟶ σ^{≤a}K` for `a ≤ b`. -/
noncomputable def stupidTruncLEMapLE {a b : ℤ} (h : a ≤ b) :
    K.stupidTrunc (embeddingUpIntLE b) ⟶ K.stupidTrunc (embeddingUpIntLE a) := by
  letI := CochainComplex.isStrictlyLE_of_le (K.stupidTrunc (embeddingUpIntLE a)) a b h
  exact descStupidTrunc K (embeddingUpIntLE b) (K.πStupidTrunc (embeddingUpIntLE a))

/-- In a degree `n ≤ a` the projection `σ^{≤b}K ⟶ σ^{≤a}K` is the composite of the isomorphisms with
`Kⁿ`. -/
lemma stupidTruncLEMapLE_f {a b : ℤ} (h : a ≤ b) (n : ℤ) (hn : n ≤ a) :
    (stupidTruncLEMapLE K h).f n = (stupidTruncLEXIso K b n (hn.trans h)).hom ≫
      (stupidTruncLEXIso K a n hn).inv := by
  have := CochainComplex.isStrictlyLE_of_le (K.stupidTrunc (embeddingUpIntLE a)) a b h
  change (descStupidTrunc K (embeddingUpIntLE b)
    (K.πStupidTrunc (embeddingUpIntLE a))).f n = _
  rw [descStupidTrunc_f K (embeddingUpIntLE b) _ (embeddingUpIntLE_f_toNat b n (hn.trans h)),
    πStupidTrunc_f K _ (embeddingUpIntLE_f_toNat a n hn)]

/-- The projection `σ^{≤b}K ⟶ σ^{≤a}K` is an isomorphism in the degrees `n ≤ a`. -/
lemma isIso_stupidTruncLEMapLE_f {a b : ℤ} (h : a ≤ b) (n : ℤ) (hn : n ≤ a) :
    IsIso ((stupidTruncLEMapLE K h).f n) := by
  rw [stupidTruncLEMapLE_f K h n hn]
  infer_instance

/-- The inclusion of the highest term `Kᵖ` of `σ^{≤p}K`, as a complex in degree `p`. -/
noncomputable def stupidTruncLEι (p : ℤ) :
    (single C (.up ℤ) p).obj (K.X p) ⟶ K.stupidTrunc (embeddingUpIntLE p) :=
  mkHomFromSingle (stupidTruncLEXIso K p p le_rfl).inv (fun i hi ↦
    (CochainComplex.isZero_of_isStrictlyLE (K.stupidTrunc (embeddingUpIntLE p)) p i
      (by change p + 1 = i at hi; lia)).eq_of_tgt _ _)

/-- In degree `p` the inclusion `stupidTruncLEι K p` is the isomorphism `Kᵖ ≅ (σ^{≤p}K)ᵖ`. -/
lemma stupidTruncLEι_f (p : ℤ) :
    (stupidTruncLEι K p).f p = (singleObjXSelf (.up ℤ) p (K.X p)).hom ≫
      (stupidTruncLEXIso K p p le_rfl).inv :=
  mkHomFromSingle_f _ _

/-- The short complex `(single p).obj (Kᵖ) ⟶ σ^{≤p}K ⟶ σ^{≤p'}K`, for `p' + 1 = p`. -/
noncomputable def stupidTruncLEShortComplex (p p' : ℤ) (hp : p' + 1 = p) :
    ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (stupidTruncLEι K p) (stupidTruncLEMapLE K (show p' ≤ p by lia))
    (by
      apply from_single_hom_ext
      exact (CochainComplex.isZero_of_isStrictlyLE
        (K.stupidTrunc (embeddingUpIntLE p')) p' p (by lia)).eq_of_tgt _ _)

/-- If `K` is zero below degree `p`, the inclusion `(single p).obj (Kᵖ) ⟶ σ^{≤p}K` is an
isomorphism. -/
instance isIso_stupidTruncLEι (p : ℤ) [K.IsStrictlyGE p] : IsIso (stupidTruncLEι K p) := by
  have : ∀ n : ℤ, IsIso ((stupidTruncLEι K p).f n) := by
    intro n
    by_cases hn : n = p
    · subst hn
      rw [stupidTruncLEι_f]
      infer_instance
    · refine IsZero.isIso (isZero_single_obj_X (.up ℤ) p (K.X p) n hn) ?_ _
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact (CochainComplex.isZero_of_isStrictlyGE K p n hlt).of_iso
          (stupidTruncLEXIso K p n hlt.le)
      · exact CochainComplex.isZero_of_isStrictlyLE
          (K.stupidTrunc (embeddingUpIntLE p)) p n hgt
  exact HomologicalComplex.Hom.isIso_of_components _

/-- If `K` is zero above degree `p`, the projection `K ⟶ σ^{≤p}K` is an isomorphism. -/
instance isIso_πStupidTruncLE (p : ℤ) [K.IsStrictlyLE p] :
    IsIso (K.πStupidTrunc (embeddingUpIntLE p)) := by
  have : ∀ n : ℤ, IsIso ((K.πStupidTrunc (embeddingUpIntLE p)).f n) := by
    intro n
    by_cases hn : n ≤ p
    · exact isIso_πStupidTruncLE_f K p n hn
    · exact IsZero.isIso (CochainComplex.isZero_of_isStrictlyLE K p n (by lia))
        (CochainComplex.isZero_of_isStrictlyLE (K.stupidTrunc (embeddingUpIntLE p)) p n
          (by lia)) _
  exact HomologicalComplex.Hom.isIso_of_components _

end Tower

section ShortExact

open HomologicalComplex ComplexShape

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ)

/-- The sequence `0 ⟶ (single p).obj (Kᵖ) ⟶ σ^{≤p}K ⟶ σ^{≤p'}K ⟶ 0` is short exact, for
`p' + 1 = p`. -/
lemma stupidTruncLEShortComplex_shortExact (p p' : ℤ) (hp : p' + 1 = p) :
    (stupidTruncLEShortComplex K p p' hp).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  let S := (stupidTruncLEShortComplex K p p' hp).map (eval C (.up ℤ) n)
  change S.ShortExact
  by_cases hn : n = p
  · subst n
    apply (ShortComplex.Splitting.ofIsIsoOfIsZero S ?_ ?_).shortExact
    · change IsIso ((stupidTruncLEι K p).f p)
      rw [stupidTruncLEι_f]
      infer_instance
    · exact CochainComplex.isZero_of_isStrictlyLE (K.stupidTrunc (embeddingUpIntLE p')) p' p
        (by lia)
  · apply (ShortComplex.Splitting.ofIsZeroOfIsIso S ?_ ?_).shortExact
    · exact isZero_single_obj_X (.up ℤ) p (K.X p) n hn
    · change IsIso ((stupidTruncLEMapLE K (show p' ≤ p by lia)).f n)
      by_cases hpn : n < p
      · exact isIso_stupidTruncLEMapLE_f K _ n (by lia)
      · exact IsZero.isIso
          (CochainComplex.isZero_of_isStrictlyLE (K.stupidTrunc (embeddingUpIntLE p)) p n (by lia))
          (CochainComplex.isZero_of_isStrictlyLE (K.stupidTrunc (embeddingUpIntLE p')) p' n
            (by lia)) _

end ShortExact

section Triangles

open HomologicalComplex ComplexShape DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (K : CochainComplex C ℤ)

variable {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The third object of a distinguished triangle can be replaced by an isomorphic one. -/
private lemma exists_distTriang_of_iso₃ {X Y Z Z' : D} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ X⟦(1 : ℤ)⟧) (hT : Triangle.mk f g h ∈ distTriang D) (φ : Z ≅ Z') :
    ∃ (g' : Y ⟶ Z') (h' : Z' ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g' h' ∈ distTriang D :=
  ⟨g ≫ φ.hom, φ.inv ≫ h, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) φ.symm (by simp) (by simp) (by simp))⟩

/-- The isomorphism `X[-p][1] ≅ X[1 - p]` in the derived category. -/
noncomputable def singleShiftOneIso (X : C) (p : ℤ) :
    ((singleFunctor C p).obj X)⟦(1 : ℤ)⟧ ≅ ((singleFunctor C 0).obj X)⟦(1 - p : ℤ)⟧ :=
  (shiftFunctorAdd' (DerivedCategory C) p (1 - p) 1 (by lia)).app _ ≪≫
    (shiftFunctor (DerivedCategory C) (1 - p)).mapIso
      (((singleFunctors C).shiftIso p 0 p (add_zero p)).app X)

/-- For `p' + 1 = p` there is a distinguished triangle
`σ^{≤p}K ⟶ σ^{≤p'}K ⟶ (Kᵖ)⟦1 - p⟧ ⟶ (σ^{≤p}K)⟦1⟧`, whose first map is the projection. -/
theorem exists_distTriang_stupidTruncLE (p p' : ℤ) (hp : p' + 1 = p) :
    ∃ (g : Q.obj (K.stupidTrunc (embeddingUpIntLE p')) ⟶
        ((singleFunctor C 0).obj (K.X p))⟦(1 - p : ℤ)⟧)
      (h : ((singleFunctor C 0).obj (K.X p))⟦(1 - p : ℤ)⟧ ⟶
        (Q.obj (K.stupidTrunc (embeddingUpIntLE p)))⟦(1 : ℤ)⟧),
      Triangle.mk (Q.map (stupidTruncLEMapLE K (show p' ≤ p by lia))) g h ∈
        distTriang (DerivedCategory C) :=
  exists_distTriang_of_iso₃ _ _ _
    (rot_of_distTriang _ (triangleOfSES_distinguished
      (stupidTruncLEShortComplex_shortExact K p p' hp)))
    (singleShiftOneIso (K.X p) p)

/-- The stupid truncation `σ^{≤p}K` as an object of the derived category, for `p : ℕ`. -/
noncomputable def stupidFiltration (p : ℕ) : DerivedCategory C :=
  Q.obj (K.stupidTrunc (embeddingUpIntLE (p : ℤ)))

/-- For `0 < p` there is a distinguished triangle
`σ^{≤p}K ⟶ σ^{≤p-1}K ⟶ (Kᵖ)⟦1 - p⟧ ⟶ (σ^{≤p}K)⟦1⟧`. -/
theorem exists_distTriang_stupidFiltration (p : ℕ) (hp : 0 < p) :
    ∃ (f : stupidFiltration K p ⟶ stupidFiltration K (p - 1))
      (g : stupidFiltration K (p - 1) ⟶ ((singleFunctor C 0).obj (K.X (p : ℤ)))⟦(1 - p : ℤ)⟧)
      (h : ((singleFunctor C 0).obj (K.X (p : ℤ)))⟦(1 - p : ℤ)⟧ ⟶
        (stupidFiltration K p)⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang (DerivedCategory C) :=
  ⟨_, exists_distTriang_stupidTruncLE K (p : ℤ) ((p - 1 : ℕ) : ℤ) (by lia)⟩

end Triangles

end DCAG.StupidTruncation

end
