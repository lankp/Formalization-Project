/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/BifunctorBoundedAbove.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories
public import Preliminaries.DerivedCategories.StupidTruncation
public import Preliminaries.DerivedCategories.TotalSingleRow
public import Preliminaries.MoreOnAlgebra.KFlat.Bifunctor
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Bounded complexes and bifunctor-relative K-flatness

Let `F : A ⥤ B ⥤ D` be a bifunctor which is additive in each variable, with `D` abelian, and
let `KFlat F` be the K-flatness of `CochainComplex.KFlatBifunctor`: a complex `K` of objects
of `B` is K-flat when `Tot(F(G, K))` is acyclic for every acyclic complex `G` of objects of
`A`.  On a ringed site, with `F = ⊗_O`, this is Stacks Tag 06YN.

## Main results

* `CochainComplex.KFlatBifunctor.KFlat.of_iso`: K-flatness transports along an isomorphism
  of complexes.
* `CochainComplex.KFlatBifunctor.kFlat_X₂_of_degreewiseSplit`: in a degreewise split short exact
  sequence of complexes the middle one is K-flat if the outer ones are.
* `CochainComplex.KFlatBifunctor.kFlat_single_of_exact`: an object `M` of
  `B` placed in a degree `q` gives a K-flat complex as soon as `F(-, M)` carries acyclic
  complexes to acyclic complexes.
* `CochainComplex.KFlatBifunctor.kFlat_of_kFlat_single_top`: a complex which is strictly
  bounded above by `b` is K-flat as soon as its top term, placed in degree `b`, and its
  stupid truncation in degrees `≤ b - 1` are.
* `CochainComplex.KFlatBifunctor.kFlat_of_isColimit`: K-flatness is stable under colimits,
  given that `F` commutes with them in the second variable and that they are exact in `D`.
* `CochainComplex.KFlatBifunctor.kFlat_of_isStrictlyLE`: a complex
  which is strictly bounded above is K-flat as soon as each of its terms, placed in its own
  degree, is.

## References

* [The Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
* [The Stacks Project, Tag 07A3](https://stacks.math.columbia.edu/tag/07A3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Pretriangulated
open ComplexShape HomologicalComplex

noncomputable section

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Preadditive A] [Preadditive B] [HasZeroObject B] [HasBinaryBiproducts B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

omit [HasZeroObject B] [HasBinaryBiproducts B] in
/-- K-flatness is invariant under isomorphism of complexes. -/
theorem KFlat.of_iso {K K' : CochainComplex B ℤ} (hK : KFlat F K) (e : K ≅ K') :
    KFlat F K' := fun G hG n ↦
  HomologicalComplex.ExactAt.of_iso (hK G hG n)
    (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).obj G).mapIso e)

/-- Two out of three in a degreewise split short exact sequence of complexes: the middle
term is K-flat as soon as the two outer ones are. -/
theorem kFlat_X₂_of_degreewiseSplit (S : ShortComplex (CochainComplex B ℤ))
    (σ : ∀ n, (S.map (HomologicalComplex.eval B _ n)).Splitting)
    (h₁ : KFlat F S.X₁) (h₃ : KFlat F S.X₃) : KFlat F S.X₂ :=
  kFlat_obj₂_of_distTriang F _ _ _
    (CochainComplex.trianglehOfDegreewiseSplit_distinguished S σ) h₁ h₃

section Single

/-- The complex `p ↦ F(Gᵖ, M)`.  It is `((F.flip.obj M).mapHomologicalComplex _).obj G`,
written out so as not to carry the additivity of `F.flip.obj M` as an instance, and it is the
row `q` of the double complex attached to `G` and to `M` placed in the degree `q`. -/
noncomputable def rowComplex (G : CochainComplex A ℤ) (M : B) : CochainComplex D ℤ where
  X p := (F.obj (G.X p)).obj M
  d p p' := (F.map (G.d p p')).app M
  shape p p' h := by rw [G.shape p p' h, F.map_zero, zero_app]
  d_comp_d' p p' p'' _ _ := by
    rw [← NatTrans.comp_app, ← F.map_comp, G.d_comp_d, F.map_zero, zero_app]

/-- The double complex of a complex concentrated in one degree is concentrated in one row.
Applying `F` to `G` and to `M` placed in the degree `q` gives the double complex
`(p, r) ↦ F(Gᵖ, (M[q])ʳ)`, which vanishes for `r ≠ q` and whose row `q` is `F(G, M)`.  In each
first degree `p` this is `HomologicalComplex.singleMapHomologicalComplex` for the functor
`F(Gᵖ, -)`, and the squares commute by naturality of `F` in the first variable. -/
noncomputable def mapBifunctorSingleIso (G : CochainComplex A ℤ) (M : B) (q : ℤ) :
    ((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj G).obj
        ((single B (ComplexShape.up ℤ) q).obj M) ≅
      DCAG.TotalSingleRow.singleRow (rowComplex F G M) q :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦ (HomologicalComplex.singleMapHomologicalComplex (F.obj (G.X p))
      (ComplexShape.up ℤ) q).app M)
    (fun p p' _ ↦ DCAG.TotalSingleRow.singleMapHomologicalComplex_naturality
      (F.map (G.d p p')) q M)

omit [HasBinaryBiproducts B] in
/-- An object `M` of `B` placed in a degree `q` gives a complex which is K-flat for `F` as soon as
`F(-, M)` carries acyclic complexes to acyclic complexes.  Indeed `Tot(F(G, M[q]))` is the shift by
`-q` of `F(G, M)`: the double complex is concentrated in the row `q` by `mapBifunctorSingleIso`, and
the total complex of a double complex concentrated in one row is the corresponding shift of that
row, by `DCAG.TotalSingleRow.totalSingleRowUnit`.  For `F = ⊗_O` on a ringed site the hypothesis is
the flatness of the `O`-module `M`.  This is the first step in the proof that bounded above
complexes of flat modules are K-flat ([Stacks, Tag 06YQ]). -/
theorem kFlat_single_of_exact (M : B) (q : ℤ)
    (h : ∀ G : CochainComplex A ℤ, G.Acyclic → (rowComplex F G M).Acyclic) :
    KFlat F ((single B (ComplexShape.up ℤ) q).obj M) := by
  intro G hG
  have e := mapBifunctorSingleIso F G M q
  have : (DCAG.TotalSingleRow.singleRow (rowComplex F G M) q).HasTotal
      (ComplexShape.up ℤ) := HomologicalComplex₂.hasTotal_of_iso e _
  have hac := DCAG.TotalSingleRow.acyclic_total_singleRow (rowComplex F G M) q (h G hG)
  have etot :
      (((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj G).obj
          ((single B (ComplexShape.up ℤ) q).obj M)).total (ComplexShape.up ℤ) ≅
        (DCAG.TotalSingleRow.singleRow (rowComplex F G M) q).total
          (ComplexShape.up ℤ) :=
    { hom := HomologicalComplex₂.total.map e.hom (ComplexShape.up ℤ)
      inv := HomologicalComplex₂.total.map e.inv (ComplexShape.up ℤ)
      hom_inv_id := by
        rw [← HomologicalComplex₂.total.map_comp, e.hom_inv_id,
          HomologicalComplex₂.total.map_id]
      inv_hom_id := by
        rw [← HomologicalComplex₂.total.map_comp, e.inv_hom_id,
          HomologicalComplex₂.total.map_id] }
  intro n
  exact HomologicalComplex.ExactAt.of_iso (hac n) etot.symm

end Single

section Bounded

variable (L : CochainComplex B ℤ) (b : ℤ)

omit [HasZeroObject B] [HasBinaryBiproducts B] in
private lemma comp_d_eq_zero_of_isStrictlyLE [L.IsStrictlyLE b] :
    ∀ k, (ComplexShape.up ℤ).Rel b k → (𝟙 (L.X b)) ≫ L.d b k = 0 := by
  intro k hk
  simp only [ComplexShape.up_Rel] at hk
  exact (L.isZero_of_isStrictlyLE b k (by lia)).eq_of_tgt _ _

/-- The inclusion of the top term of `L` is an isomorphism in degree `b`. -/
private lemma isIso_mkHomFromSingle_f_top {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] (L : CochainComplex C ℤ) (b : ℤ) [L.IsStrictlyLE b] :
    IsIso ((mkHomFromSingle (𝟙 (L.X b)) (comp_d_eq_zero_of_isStrictlyLE L b)).f b) := by
  rw [mkHomFromSingle_f, Category.comp_id]
  infer_instance

/-- The stupid truncation of `L` in degrees `≤ b - 1` vanishes in degrees `> b - 1`. -/
private lemma isZero_stupidTrunc_X_of_gt {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] (L : CochainComplex C ℤ) (b q : ℤ) (hq : b - 1 < q) :
    IsZero ((L.stupidTrunc (embeddingUpIntLE (b - 1))).X q) :=
  L.isZero_stupidTrunc_X _ q (fun k ↦ by change (b - 1 : ℤ) - (k : ℤ) ≠ q; lia)

/-- A complex concentrated in the single degree `b` is isomorphic to its term in degree `b`
placed in degree `b`. -/
private def isoSingleOfConcentrated [L.IsStrictlyLE b] [L.IsStrictlyGE b] :
    (single B (ComplexShape.up ℤ) b).obj (L.X b) ≅ L := by
  haveI : ∀ i : ℤ,
      IsIso ((mkHomFromSingle (𝟙 (L.X b)) (comp_d_eq_zero_of_isStrictlyLE L b)).f i) := by
    intro i
    by_cases hi : i = b
    · subst hi
      exact isIso_mkHomFromSingle_f_top L i
    · refine (isZero_single_obj_X (ComplexShape.up ℤ) b (L.X b) i hi).isIso ?_ _
      rcases lt_or_gt_of_ne hi with h | h
      · exact L.isZero_of_isStrictlyGE b i h
      · exact L.isZero_of_isStrictlyLE b i h
  haveI := HomologicalComplex.Hom.isIso_of_components
    (mkHomFromSingle (𝟙 (L.X b)) (comp_d_eq_zero_of_isStrictlyLE L b))
  exact asIso (mkHomFromSingle (𝟙 (L.X b)) (comp_d_eq_zero_of_isStrictlyLE L b))

omit [HasBinaryBiproducts B] in
/-- The projection of `L` onto its truncation in degrees `≤ b - 1` is an isomorphism away from
degree `b`. -/
private theorem isIso_liftExtend_stupidTrunc_f [L.IsStrictlyLE b]
    (hlift : (embeddingUpIntLE (b - 1)).HasLift (𝟙 (L.restriction (embeddingUpIntLE (b - 1)))))
    (i : ℤ) (hi : i ≠ b) :
    IsIso (((embeddingUpIntLE (b - 1)).liftExtend (𝟙 (L.restriction (embeddingUpIntLE (b - 1))))
      hlift).f i) := by
  by_cases hib : i ≤ b - 1
  · refine ((embeddingUpIntLE (b - 1)).isIso_liftExtend_f_iff _ hlift
      (DerivedCategory.embeddingUpIntLE_f_toNat (b - 1) i hib)).2 ?_
    rw [HomologicalComplex.id_f]
    infer_instance
  · exact (L.isZero_of_isStrictlyLE b i (by lia)).isIso
      (isZero_stupidTrunc_X_of_gt L b i (by lia)) _

/-- Splitting off the top term of a complex which is strictly bounded above: the complex is
K-flat as soon as its top term, placed in degree `b`, and its stupid truncation in degrees
`≤ b - 1` are.  The two sit in a degreewise split short exact sequence with the complex, so
the two-out-of-three property applies. -/
theorem kFlat_of_kFlat_single_top [L.IsStrictlyLE b]
    (htop : KFlat F ((single B (ComplexShape.up ℤ) b).obj (L.X b)))
    (hrest : KFlat F (L.stupidTrunc (embeddingUpIntLE (b - 1)))) :
    KFlat F L := by
  set e := embeddingUpIntLE (b - 1) with he
  set ι := mkHomFromSingle (𝟙 (L.X b)) (comp_d_eq_zero_of_isStrictlyLE L b) with hιdef
  have hιb : IsIso (ι.f b) := isIso_mkHomFromSingle_f_top L b
  have hlift : e.HasLift (𝟙 (L.restriction e)) :=
    fun _ hj _ _ ↦ (hj.false_of_isTruncLE).elim
  set π := e.liftExtend (𝟙 (L.restriction e)) hlift with hπdef
  have hTb : IsZero ((L.stupidTrunc e).X b) := isZero_stupidTrunc_X_of_gt L b b (by lia)
  have hcomp : ι ≫ π = 0 := HomologicalComplex.hom_ext _ _ fun i ↦ by
    by_cases hi : i = b
    · subst hi; exact hTb.eq_of_tgt _ _
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) b (L.X b) i hi).eq_of_src _ _
  refine kFlat_X₂_of_degreewiseSplit F (ShortComplex.mk ι π hcomp) (fun n ↦ ?_) htop hrest
  by_cases hn : n = b
  · subst hn
    have := hιb
    exact { r := inv (ι.f n)
            s := 0
            f_r := by simp
            s_g := hTb.eq_of_tgt _ _
            id := by simp }
  · have := isIso_liftExtend_stupidTrunc_f L b hlift n hn
    exact { r := 0
            s := inv (π.f n)
            f_r := (isZero_single_obj_X (ComplexShape.up ℤ) b (L.X b) n hn).eq_of_src _ _
            s_g := by simp
            id := by simp }

private lemma kFlat_of_bounds (n : ℕ) : ∀ (L : CochainComplex B ℤ) (a b : ℤ),
    L.IsStrictlyLE b → L.IsStrictlyGE a → a + n = b →
    (∀ q : ℤ, a ≤ q → q ≤ b →
      KFlat F ((single B (ComplexShape.up ℤ) q).obj (L.X q))) → KFlat F L := by
  induction n with
  | zero =>
      intro L a b hle hge hab hterm
      obtain rfl : a = b := by lia
      exact ((hterm a le_rfl le_rfl).of_iso F (isoSingleOfConcentrated L a))
  | succ n IH =>
      intro L a b hle hge hab hterm
      set e := embeddingUpIntLE (b - 1) with he
      have hiso : ∀ q : ℤ, q ≤ b - 1 → ((L.stupidTrunc e).X q ≅ L.X q) := fun q hq ↦
        L.stupidTruncXIso e (DerivedCategory.embeddingUpIntLE_f_toNat (b - 1) q hq)
      have hgeT : CochainComplex.IsStrictlyGE (L.stupidTrunc e) a := by
        refine IsStrictlySupported.mk (fun i hi ↦ ?_)
        rw [notMem_range_embeddingUpIntGE_iff] at hi
        by_cases hib : i ≤ b - 1
        · exact IsZero.of_iso (L.isZero_of_isStrictlyGE a i hi) (hiso i hib)
        · exact isZero_stupidTrunc_X_of_gt L b i (by lia)
      refine kFlat_of_kFlat_single_top F L b (hterm b (by lia) le_rfl)
        (IH _ a (b - 1) inferInstance hgeT (by lia) (fun q hq hq' ↦ ?_))
      exact (hterm q hq (by lia)).of_iso F
        ((single B (ComplexShape.up ℤ) q).mapIso (hiso q hq').symm)

end Bounded

section Colimit

omit [Preadditive A] [HasZeroObject B] [HasBinaryBiproducts B] [Abelian D] in
/-- A cocone over a diagram indexed by a preorder is a colimit as soon as its leg is an
isomorphism at every index above some `j₀` and the diagram vanishes at every other index.
This is the shape of the presentation of a bounded above complex as the colimit of its stupid
truncations: in each degree that tower is zero up to a point and constant afterwards. -/
noncomputable def isColimitOfEventuallyIsIso {E J : Type*} [Category E] [Preorder J]
    {Dg : J ⥤ E} (c : Cocone Dg) (j₀ : J) (hiso : ∀ j, j₀ ≤ j → IsIso (c.ι.app j))
    (hzero : ∀ j, ¬ j₀ ≤ j → IsZero (Dg.obj j)) :
    IsColimit c where
  desc s := haveI := hiso j₀ le_rfl; inv (c.ι.app j₀) ≫ s.ι.app j₀
  fac s j := by
    have := hiso j₀ le_rfl
    by_cases hj : j₀ ≤ j
    · have := hiso j hj
      have hw : Dg.map (homOfLE hj) ≫ c.ι.app j = c.ι.app j₀ := c.w _
      have hws : Dg.map (homOfLE hj) ≫ s.ι.app j = s.ι.app j₀ := s.w _
      have : IsIso (Dg.map (homOfLE hj)) := by
        have he : Dg.map (homOfLE hj) = c.ι.app j₀ ≫ inv (c.ι.app j) := by
          rw [← hw, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        rw [he]
        infer_instance
      have h1 : Dg.map (homOfLE hj) ≫ c.ι.app j ≫ inv (c.ι.app j₀) = 𝟙 _ := by
        rw [← Category.assoc, hw, IsIso.hom_inv_id]
      rw [← Category.assoc, ← IsIso.inv_eq_of_hom_inv_id h1, ← hws, IsIso.inv_hom_id_assoc]
    · exact (hzero j hj).eq_of_src _ _
  uniq s m hm := by
    have := hiso j₀ le_rfl
    rw [← hm j₀, IsIso.inv_hom_id_assoc]

variable [∀ K : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]
  {J : Type*} [Category J] [HasColimitsOfShape J B] [HasColimitsOfShape J D]

omit [HasZeroObject B] [HasBinaryBiproducts B] [HasColimitsOfShape J D]
  [∀ K : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      K.HasTotal (ComplexShape.up ℤ)]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)] in
/-- An additive functor which preserves colimits of shape `J` induces a functor on cochain
complexes which preserves them too, colimits of complexes being computed degreewise. -/
theorem preservesColimitsOfShape_mapHomologicalComplex (Φ : B ⥤ D) [Φ.Additive]
    [PreservesColimitsOfShape J Φ] :
    PreservesColimitsOfShape J (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) where
  preservesColimit :=
    { preserves := fun {_s} hs ↦ ⟨HomologicalComplex.isColimitOfEval _ _ (fun r ↦
        isColimitOfPreserves (HomologicalComplex.eval B (ComplexShape.up ℤ) r ⋙ Φ) hs)⟩ }

omit [HasZeroObject B] [HasBinaryBiproducts B] [HasColimitsOfShape J D]
  [∀ K : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      K.HasTotal (ComplexShape.up ℤ)]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)] in
/-- The functor `K ↦ F(G, K)` to double complexes preserves colimits of shape `J` if each `F(X, -)`
does. -/
theorem preservesColimitsOfShape_mapBifunctorObj (G : CochainComplex A ℤ)
    (hF : ∀ X : A, PreservesColimitsOfShape J (F.obj X)) :
    PreservesColimitsOfShape J
      ((F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj G) where
  preservesColimit :=
    { preserves := fun {_s} hs ↦ ⟨HomologicalComplex.isColimitOfEval _ _ (fun p ↦ by
        have := hF (G.X p)
        have := preservesColimitsOfShape_mapHomologicalComplex (J := J) (F.obj (G.X p))
        exact isColimitOfPreserves
          ((F.obj (G.X p)).mapHomologicalComplex (ComplexShape.up ℤ)) hs)⟩ }

omit [Preadditive A] [Preadditive B] [HasZeroObject B] [HasBinaryBiproducts B] in
/-- The total-complex functor preserves colimits of shape `J`. -/
theorem preservesColimitsOfShape_totalFunctor :
    PreservesColimitsOfShape J
      (HomologicalComplex₂.totalFunctor D (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)) where
  preservesColimit {E} := KFlat.preservesColimit_totalFunctor (ComplexShape.up ℤ) E

omit [HasZeroObject B] [HasBinaryBiproducts B] in
/-- `Tot(F(G, -))` as a functor on cochain complexes. -/
noncomputable def totFunctor (G : CochainComplex A ℤ) :
    CochainComplex B ℤ ⥤ CochainComplex D ℤ :=
  (F.mapBifunctorHomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj G ⋙
    HomologicalComplex₂.totalFunctor D (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)

omit [HasZeroObject B] [HasBinaryBiproducts B]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)] in
/-- K-flatness is stable under colimits.  The vertex of a colimit cocone over a diagram of K-flat
complexes is K-flat, given that `F` commutes with colimits of that shape in the second variable and
that colimits of that shape are exact in `D`.  Both hold for `F = ⊗_O` on a ringed site and a
filtered shape: the first because `Mod(O)` is monoidal closed, the second because filtered colimits
are exact in `Mod(O)`. -/
@[stacks 06YR "for a bifunctor"]
theorem kFlat_of_isColimit {Dg : J ⥤ CochainComplex B ℤ} (c : Cocone Dg) (hc : IsColimit c)
    (hF : ∀ X : A, PreservesColimitsOfShape J (F.obj X))
    (hexact : ∀ (E : J ⥤ CochainComplex D ℤ) (s : Cocone E), IsColimit s →
      (∀ i, (E.obj i).Acyclic) → s.pt.Acyclic)
    (hDg : ∀ i, KFlat F (Dg.obj i)) : KFlat F c.pt := by
  intro G hG
  have : PreservesColimitsOfShape J (totFunctor F G) := by
    have := preservesColimitsOfShape_mapBifunctorObj (J := J) F G hF
    have := preservesColimitsOfShape_totalFunctor (D := D) (J := J)
    exact comp_preservesColimitsOfShape _ _
  exact hexact (Dg ⋙ totFunctor F G) _ (isColimitOfPreserves (totFunctor F G) hc)
    (fun i ↦ hDg i G hG)

end Colimit

section BoundedAbove

variable [∀ K : HomologicalComplex₂ D (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]
  [HasColimitsOfShape ℕ B] [HasColimitsOfShape ℕ D]

/-- The tower of stupid truncations `σ^{≥ b - m}K` of `K`, indexed by `ℕ`: it is the tower
`DCAG.StupidTruncation.stupidTruncTower` reindexed so that the term at `m` is strictly
bounded below by `b - m`, hence — for `K` strictly bounded above by `b` — bounded on both
sides with length `m`. -/
@[ega "0 11.5.1"]
noncomputable def truncDiagram (K : CochainComplex B ℤ) (b : ℤ) :
    ℕ ⥤ CochainComplex B ℤ :=
  (Monotone.functor (f := fun m : ℕ ↦ (m : ℤ) - b)
      (fun _ _ h ↦ by simpa using Int.ofNat_le.2 h)) ⋙
    DCAG.StupidTruncation.stupidTruncTower K

/-- The cocone on `truncDiagram K b` with vertex `K`, given by the inclusions of the stupid
truncations.  It is a colimit cocone; see `isColimitTruncCocone`. -/
noncomputable def truncCocone (K : CochainComplex B ℤ) (b : ℤ) :
    Cocone (truncDiagram K b) where
  pt := K
  ι :=
    { app := fun m ↦ HomologicalComplex.ιStupidTrunc K
        (embeddingUpIntGE (-((m : ℤ) - b)))
      naturality := fun m m' f ↦ by
        have hmm : m ≤ m' := leOfHom f
        exact (DCAG.StupidTruncation.stupidTruncGEMapLE_ι K
          (show -((m' : ℤ) - b) ≤ -((m : ℤ) - b) by lia)).trans
          (Category.comp_id _).symm }

/-- A complex is the colimit of its stupid truncations from below.  In each degree `n` the
tower `σ^{≥ b - m}K` vanishes for `b - m > n` and the inclusion into `K` is an isomorphism as
soon as `b - m ≤ n`, so `isColimitOfEventuallyIsIso` applies degreewise. -/
noncomputable def isColimitTruncCocone (K : CochainComplex B ℤ) (b : ℤ) :
    IsColimit (truncCocone K b) := by
  refine HomologicalComplex.isColimitOfEval _ _ (fun n ↦ ?_)
  refine isColimitOfEventuallyIsIso _ (b - n).toNat (fun m hm ↦ ?_) (fun m hm ↦ ?_)
  · change IsIso ((HomologicalComplex.ιStupidTrunc K
      (embeddingUpIntGE (-((m : ℤ) - b)))).f n)
    rw [DCAG.StupidTruncation.ιStupidTruncGE_f K _ n (by lia)]
    infer_instance
  · exact CochainComplex.isZero_of_isStrictlyGE
      (K.stupidTrunc (embeddingUpIntGE (-((m : ℤ) - b)))) (-((m : ℤ) - b)) n (by lia)

omit [HasColimitsOfShape ℕ B] [HasColimitsOfShape ℕ D]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)] in
/-- Each term of `truncDiagram K b` is K-flat, for `K` strictly bounded above by `b`: the term
at `m` is strictly bounded above by `b` and strictly bounded below by `b - m`, and in each
retained degree its term is the corresponding term of `K`. -/
lemma kFlat_truncDiagram_obj (K : CochainComplex B ℤ) (b : ℤ) [K.IsStrictlyLE b]
    (hterm : ∀ q : ℤ, KFlat F ((single B (ComplexShape.up ℤ) q).obj (K.X q))) (m : ℕ) :
    KFlat F ((truncDiagram K b).obj m) := by
  have h₁ : CochainComplex.IsStrictlyLE (K.stupidTrunc (embeddingUpIntGE (-((m : ℤ) - b)))) b :=
    inferInstance
  have h₂ : CochainComplex.IsStrictlyGE
      (K.stupidTrunc (embeddingUpIntGE (-((m : ℤ) - b)))) (-((m : ℤ) - b)) := inferInstance
  refine kFlat_of_bounds F m (K.stupidTrunc (embeddingUpIntGE (-((m : ℤ) - b))))
    (-((m : ℤ) - b)) b h₁ h₂ (by lia) (fun q hq _ ↦ ?_)
  exact (hterm q).of_iso F ((single B (ComplexShape.up ℤ) q).mapIso
    (DCAG.StupidTruncation.stupidTruncGEXIso K (-((m : ℤ) - b)) q hq).symm)

omit [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
    (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
    K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)] in
/-- A complex which is strictly bounded above is K-flat if each of its terms, placed in its own
degree, is ([stacks 06YQ]). -/
theorem kFlat_of_isStrictlyLE (K : CochainComplex B ℤ) (b : ℤ) [K.IsStrictlyLE b]
    (hF : ∀ X : A, PreservesColimitsOfShape ℕ (F.obj X))
    (hexact : ∀ (E : ℕ ⥤ CochainComplex D ℤ) (s : Cocone E), IsColimit s →
      (∀ i, (E.obj i).Acyclic) → s.pt.Acyclic)
    (hterm : ∀ q : ℤ, KFlat F ((single B (ComplexShape.up ℤ) q).obj (K.X q))) :
    KFlat F K :=
  kFlat_of_isColimit F (truncCocone K b) (isColimitTruncCocone K b) hF hexact
    (kFlat_truncDiagram_obj F K b hterm)

end BoundedAbove

end CochainComplex.KFlatBifunctor

end
