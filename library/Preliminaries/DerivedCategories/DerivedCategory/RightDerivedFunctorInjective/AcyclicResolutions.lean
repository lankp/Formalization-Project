/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/RightDerivedFunctorInjective/AcyclicResolutions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedTriangulated
import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.ENatToNat
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
import Preliminaries.Categories.Localization.RightResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.DerivedCategories.Embedding.StupidTrunc
import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorsOnDerivedCategories
import Preliminaries.Categories.EssentiallyConstant.IndObject
public import Preliminaries.DerivedCategories.Computing
import Preliminaries.DerivedCategories.DefinedAt
import Preliminaries.DerivedCategories.QuasiIsoOfAcyclicKernel
import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.DerivedCategories.Triangle.Values
public import Preliminaries.DerivedCategories.Triangle.EssentiallyConstant
public import Preliminaries.DerivedCategories.Triangle.RightDerived
public import Preliminaries.DerivedCategories.Triangle.LeftDerived
import Preliminaries.DerivedCategories.Elementary
public import Preliminaries.DerivedCategories.Functor
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.TruncGELTSingle
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor

/-!
# Derived functors from acyclic resolutions

Let `F : 𝒜 ⥤ ℬ` be an additive functor between abelian categories. An object `A` of `𝒜` is acyclic
for `RF` if the complex `A[0]` computes the right derived functor of `F`; the existence of `RF` is
not assumed. If every object of `𝒜` embeds in an acyclic one, then `RF` is defined on `D⁺(𝒜)`, is
exact, and is computed by bounded below complexes of acyclic objects. The dual statement holds for
`LF` on `D⁻(𝒜)`.

## Main results

* `CategoryTheory.Functor.computesRightDerived_iff_isIso_app`: an object computes a right derived
  functor if and only if the unit is invertible there.
* `CategoryTheory.Functor.hasDerivedFunctors_of_enough_acyclic_objects`

## References

* [Stacks Project, Tag 05TA](https://stacks.math.columbia.edu/tag/05TA)
-/

@[expose] public section

universe v₁ v₂ v₃ w₁ w₂ u₁ u₂ u₃

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe w w' v v' u u'

open CochainComplex ZeroObject

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

section RightCat

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]

/-- The cocone on the resolution ind-object of `G` at `X` given by `α : G ⟶ L ⋙ R`. -/
private noncomputable def unitCocone {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (G : C ⥤ E) (L : C ⥤ D) (R : D ⥤ E)
    (W : MorphismProperty C) [L.IsLocalization W] (α : G ⟶ L ⋙ R) (X : C) :
    Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ G) where
  pt := R.obj (L.obj X)
  ι :=
    { app s := α.app s.right ≫ R.map (Localization.isoOfHom L W s.hom s.prop).inv
      naturality s t u := by
        have : IsIso (L.map s.hom) := Localization.inverts L W s.hom s.prop
        dsimp only [Functor.const_obj_obj, Functor.const_obj_map,
          MorphismProperty.Under.forget_comp_forget_comp_obj,
          MorphismProperty.Under.forget_comp_forget_comp_map]
        rw [Category.comp_id, α.naturality_assoc, Functor.comp_map, ← R.map_comp]
        congr 2
        rw [← cancel_epi (L.map s.hom), ← L.map_comp_assoc, MorphismProperty.Under.w u]
        simp }

private lemma unitCocone_ι_app_id {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (G : C ⥤ E) (L : C ⥤ D) (R : D ⥤ E)
    (W : MorphismProperty C) [W.ContainsIdentities] [L.IsLocalization W] (α : G ⟶ L ⋙ R)
    (X : C) : (unitCocone G L R W α X).ι.app
      (MorphismProperty.Under.mk ⊤ (𝟙 X) (MorphismProperty.id_mem W X)) = α.app X := by
  simp [unitCocone, Localization.isoOfHom]

/-- Let `α : G ⟶ L ⋙ R` be a natural transformation, where `L` is a localization functor for `W`. If
every object has a morphism in `W` to an object at which `α` is invertible, then `X` computes the
right derived functor of `G` (`CategoryTheory.Functor.ComputesRightDerived`) if and only if `α` is
invertible at `X`. -/
public lemma computesRightDerived_iff_isIso_app {C D E : Type*} [Category* C] [Category* D]
    [Category* E] (G : C ⥤ E) (L : C ⥤ D) (R : D ⥤ E)
    (W : MorphismProperty C) [W.HasLeftCalculusOfFractions] [L.IsLocalization W]
    (α : G ⟶ L ⋙ R) (X : C)
    (h : ∀ K : C, ∃ (I : C) (s : K ⟶ I) (_ : W s), IsIso (α.app I)) :
    G.ComputesRightDerived W X ↔ IsIso (α.app X) := by
  let c := unitCocone G L R W α X
  have hleg (s : W.Under ⊤ X) : ∃ (t : W.Under ⊤ X) (_ : s ⟶ t), IsIso (c.ι.app t) := by
    obtain ⟨I, f, hf, hI⟩ := h s.right
    exact ⟨MorphismProperty.Under.mk ⊤ (s.hom ≫ f) (W.comp_mem _ _ s.prop hf),
      MorphismProperty.Under.homMk f rfl, by
        dsimp only [c, unitCocone, MorphismProperty.Under.mk_right]
        exact IsIso.comp_isIso' hI inferInstance⟩
  obtain ⟨s₀, _, hs₀⟩ := hleg (MorphismProperty.Under.mk ⊤ (𝟙 X) (MorphismProperty.id_mem W X))
  have hc : G.IsRightDerivedValueAt W X c := by
    refine (G.isRightDerivedValueAt_iff W X c).2 ⟨s₀, @CategoryTheory.inv _ _ _ _ (c.ι.app s₀) hs₀,
      ⟨@IsIso.inv_hom_id _ _ _ _ _ hs₀, fun s ↦ ?_⟩⟩
    obtain ⟨t, w, ht⟩ := hleg (IsFiltered.max s s₀)
    refine ⟨t, IsFiltered.rightToMax s s₀ ≫ w, IsFiltered.leftToMax s s₀ ≫ w, ?_⟩
    rw [← cancel_mono (c.ι.app t), c.w, Category.assoc, Category.assoc, c.w,
      @IsIso.inv_hom_id _ _ _ _ _ hs₀]
    exact (Category.comp_id _).symm
  have hi : c.ι.app (MorphismProperty.Under.mk ⊤ (𝟙 X) (MorphismProperty.id_mem W X)) =
      α.app X := unitCocone_ι_app_id G L R W α X
  constructor
  · rintro ⟨d, hd, hdι⟩
    rw [← hi, ← hd.isColimit.comp_coconePointUniqueUpToIso_hom hc.isColimit]
    exact IsIso.comp_isIso' hdι (Iso.isIso_hom _)
  · intro hα
    exact ⟨c, hc, hi ▸ hα⟩

end RightCat

section Acyclic

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w'} D]

/-- The quasi-isomorphisms of `K⁺(𝒜)` form a saturated multiplicative system. -/
lemma quasiIsoPlus_isSaturated :
    (HomotopyCategory.Plus.quasiIso C).IsSaturated := by
  have hleft : (HomotopyCategory.Plus.quasiIso C).HasLeftCalculusOfFractions := by
    rw [HomotopyCategory.Plus.quasiIso_eq_subcategoryAcyclic_trW]
    infer_instance
  have hright : (HomotopyCategory.Plus.quasiIso C).HasRightCalculusOfFractions := by
    rw [HomotopyCategory.Plus.quasiIso_eq_subcategoryAcyclic_trW]
    infer_instance
  refine ⟨hleft, hright, ?_⟩
  intro X Y Z T f g h hfg hgh n
  let H := HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) n
  have : IsIso (H.map f.hom ≫ H.map g.hom) := by
    rw [← H.map_comp]; exact hfg n
  have : IsIso (H.map g.hom ≫ H.map h.hom) := by
    rw [← H.map_comp]; exact hgh n
  have : Epi (H.map g.hom) := epi_of_epi (H.map f.hom) (H.map g.hom)
  have : Mono (H.map g.hom) := mono_of_mono (H.map g.hom) (H.map h.hom)
  exact isIso_of_mono_of_epi (H.map g.hom)

private lemma quasiIsoPlus_compatible :
    (HomotopyCategory.Plus.quasiIso C).IsCompatibleWithTriangulation := by
  rw [HomotopyCategory.Plus.quasiIso_eq_subcategoryAcyclic_trW]
  infer_instance

/-- The object `X` of `K⁺(𝒜)` computes the right derived functor of `F`. It is an abbreviation so
that lemmas on `Functor.ComputesRightDerived` apply. -/
private abbrev Computes (F : C ⥤ D) [F.Additive] (X : HomotopyCategory.Plus C) : Prop :=
  (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).ComputesRightDerived
    (HomotopyCategory.Plus.quasiIso C) X

/-- The objects of `𝒜` acyclic for the right derived functor of `F`. It is an abbreviation so that
lemmas on `Functor.ComputesRightDerived` apply. -/
private abbrev acyclicObjects (F : C ⥤ D) [F.Additive] : ObjectProperty C :=
  fun A ↦ Computes F ((HomotopyCategory.Plus.singleFunctor C 0).obj A)

/-- The bounded below complexes with acyclic terms. It is an abbreviation so that lemmas on
`Functor.ComputesRightDerived` apply. -/
private abbrev acyclicTerms (F : C ⥤ D) [F.Additive] : ObjectProperty (HomotopyCategory.Plus C) :=
  fun X ↦ ∀ n, acyclicObjects F (X.obj.as.X n)

/-! ### Lower bounds -/

/-- A lower cohomological bound is preserved by retracts. -/
private lemma isGE_of_retract_plus {X Y : DerivedCategory.Plus D}
    (i : X ⟶ Y) (p : Y ⟶ X) (hip : i ≫ p = 𝟙 X)
    (a : ℤ) [Y.IsGE a] : X.IsGE a := by
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
  exact DCAG.RightDerivedMovesRight.isGE_of_retract (DerivedCategory.Plus.ι.map i)
    (DerivedCategory.Plus.ι.map p)
    (by rw [← Functor.map_comp, hip, Functor.map_id]) a inferInstance

private lemma isGE_mapHomotopyCategoryPlus_obj (F : C ⥤ D) [F.Additive]
    (X : HomotopyCategory.Plus C) (a : ℤ) [h : CochainComplex.IsStrictlyGE X.obj.as a] :
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj X).IsGE a :=
  isGE_Phi_obj F X.obj.as ⟨a, h⟩ a h

private lemma quasiIso_out {X Y : HomotopyCategory.Plus C} {f : X ⟶ Y}
    (hf : HomotopyCategory.Plus.quasiIso C f) : QuasiIso f.hom.out :=
  (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1
    (by rwa [HomotopyCategory.quotient_map_out])

private lemma isGE_of_quasiIso {X Y : HomotopyCategory.Plus C} {f : X ⟶ Y}
    (hf : HomotopyCategory.Plus.quasiIso C f) (a : ℤ) (hX : CochainComplex.IsGE X.obj.as a) :
    CochainComplex.IsGE Y.obj.as a := by
  have := quasiIso_out hf
  rw [CochainComplex.isGE_iff] at hX ⊢
  exact fun n hn ↦ (exactAt_iff_of_quasiIsoAt f.hom.out n).1 (hX n hn)

/-- A bounded below complex with cohomology in degrees `≥ a` has a quasi-isomorphism to a complex in
degrees `≥ a`. -/
private lemma exists_quasiIso_isStrictlyGE (X : HomotopyCategory.Plus C) (a : ℤ)
    (hX : CochainComplex.IsGE X.obj.as a) :
    ∃ (Y : HomotopyCategory.Plus C) (q : X ⟶ Y), HomotopyCategory.Plus.quasiIso C q ∧
      CochainComplex.IsStrictlyGE Y.obj.as a :=
  ⟨plusObj (CochainComplex.truncGE X.obj.as a) ⟨a, inferInstance⟩,
    ObjectProperty.homMk ((HomotopyCategory.quotient C _).map (CochainComplex.πTruncGE X.obj.as a)),
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2
      ((CochainComplex.quasiIso_πTruncGE_iff _ a).2 hX),
    inferInstanceAs (CochainComplex.IsStrictlyGE (CochainComplex.truncGE X.obj.as a) a)⟩

private lemma isGE_of_retraction (F : C ⥤ D) [F.Additive] (X : HomotopyCategory.Plus C) (a : ℤ)
    (hX : CochainComplex.IsGE X.obj.as a)
    (c : Cocone (MorphismProperty.Under.forget (HomotopyCategory.Plus.quasiIso C) ⊤ X ⋙
      Under.forget X ⋙ (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)))
    (s : (HomotopyCategory.Plus.quasiIso C).Under ⊤ X)
    (r : c.pt ⟶ (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj s.right)
    (hr : r ≫ c.ι.app s = 𝟙 c.pt) : c.pt.IsGE a := by
  let G := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let W := HomotopyCategory.Plus.quasiIso C
  obtain ⟨Y, q, hq, hY⟩ := exists_quasiIso_isStrictlyGE s.right a (isGE_of_quasiIso s.prop a hX)
  let t : W.Under ⊤ X := MorphismProperty.Under.mk ⊤ (s.hom ≫ q) (W.comp_mem _ _ s.prop hq)
  have hw : G.map q ≫ c.ι.app t = c.ι.app s := c.w (MorphismProperty.Under.homMk q rfl : s ⟶ t)
  have : (G.obj Y).IsGE a := isGE_mapHomotopyCategoryPlus_obj F Y a
  exact isGE_of_retract_plus (r ≫ G.map q) (c.ι.app t)
    ((Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hw).trans hr)) a

/-- If a complex with cohomology in degrees `≥ a` computes the right derived functor of `F`, then
its image under `F` has cohomology in degrees `≥ a`. -/
private lemma isGE_map_of_computes (F : C ⥤ D) [F.Additive] (X : HomotopyCategory.Plus C) (a : ℤ)
    (hX : CochainComplex.IsGE X.obj.as a) (h : Computes F X) :
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj X).IsGE a := by
  obtain ⟨c, ⟨s, r, hr, -⟩, hi⟩ := h
  have : c.pt.IsGE a := isGE_of_retraction F X a hX c s r hr
  exact DerivedCategory.Plus.TStructure.t.isGE_of_iso
    (@asIso _ _ ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj X) c.pt _ hi).symm a

/-! ### Bounded complexes of acyclic objects -/

private lemma computes_of_isZero (F : C ⥤ D) [F.Additive] {X : HomotopyCategory.Plus C}
    (hX : IsZero X) : Computes F X := by
  let G := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  let W := HomotopyCategory.Plus.quasiIso C
  have hZ : IsZero (G.obj X) := G.map_isZero hX
  let c : Cocone (MorphismProperty.Under.forget W ⊤ X ⋙ Under.forget X ⋙ G) :=
    { pt := G.obj X
      ι := { app t := G.map (0 : t.right ⟶ X)
             naturality := fun _ _ _ ↦ hZ.eq_of_tgt _ _ } }
  let i₀ : W.Under ⊤ X := MorphismProperty.Under.mk ⊤ (𝟙 X) (MorphismProperty.id_mem W X)
  refine ⟨c, ⟨i₀, 𝟙 _, hZ.eq_of_src _ _, fun t ↦ ?_⟩, hZ.isIso hZ _⟩
  exact ⟨i₀, MorphismProperty.Under.homMk (0 : t.right ⟶ X) (hX.eq_of_src _ _), 𝟙 _,
    hZ.eq_of_tgt _ _⟩

private lemma computes_of_distTriang (F : C ⥤ D) [F.Additive]
    (T : Pretriangulated.Triangle (HomotopyCategory.Plus C)) (hT : T ∈ distTriang _)
    (h₃ : Computes F T.obj₃) (h₁ : Computes F T.obj₁) : Computes F T.obj₂ := by
  have := quasiIsoPlus_compatible (C := C)
  exact (Functor.computesRightDerived_and_computesLeftDerived_of_distTriang _ _
    quasiIsoPlus_isSaturated T hT).2.2.1 h₃ h₁

private lemma computes_singleFunctor_obj (F : C ⥤ D) [F.Additive] (A : C)
    (hA : acyclicObjects F A) (n : ℤ) :
    Computes F ((HomotopyCategory.Plus.singleFunctor C n).obj A) := by
  apply Functor.ComputesRightDerived.of_iso
    (((HomotopyCategory.Plus.singleFunctors C).shiftIso (-n) n 0 (by simp)).app A)
  exact (Functor.computesRightDerived_shift_iff _ _ _ (-n)).1 hA

private lemma acyclicObjects_stupidTrunc (F : C ⥤ D) [F.Additive]
    {ι : Type*} {c : ComplexShape ι} (e : c.Embedding (ComplexShape.up ℤ)) [e.IsRelIff]
    (K : CochainComplex C ℤ) (hK : ∀ n, acyclicObjects F (K.X n)) (n : ℤ) :
    acyclicObjects F ((K.stupidTrunc e).X n) := by
  by_cases hn : ∃ i, e.f i = n
  · obtain ⟨i, hi⟩ := hn
    exact Functor.ComputesRightDerived.of_iso
      ((HomotopyCategory.Plus.singleFunctor C 0).mapIso (K.stupidTruncXIso e hi).symm) (hK n)
  · exact computes_of_isZero F ((HomotopyCategory.Plus.singleFunctor C 0).map_isZero
      (K.isZero_stupidTrunc_X e n (by simpa using hn)))

private lemma computes_of_isZero_ne (F : C ⥤ D) [F.Additive]
    (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K) (a : ℤ)
    (hzero : ∀ i, i ≠ a → IsZero (K.X i)) (hA : acyclicObjects F (K.X a)) :
    Computes F (plusObj K hK) :=
  Functor.ComputesRightDerived.of_iso (isoSingleFunctorObjPlus K hK a hzero).symm
    (computes_singleFunctor_obj F _ hA a)

private lemma computes_of_bounded_aux (F : C ⥤ D) [F.Additive] (m : ℕ) :
    ∀ (a : ℤ) (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K),
    (∀ i, (i < a ∨ a + m < i) → IsZero (K.X i)) → (∀ i, acyclicObjects F (K.X i)) →
    Computes F (plusObj K hK) := by
  induction m with
  | zero =>
    intro a K hK hz ha
    apply computes_of_isZero_ne F K hK a (fun i hi ↦ hz i ?_) (ha a)
    lia
  | succ m ih =>
    intro a K hK hz ha
    apply computes_of_distTriang F (stupidTruncTrianglehPlus K a hK)
      (stupidTruncTrianglehPlus_distinguished K a hK)
    · apply computes_of_isZero_ne F _ (plus_stupidTruncLE K hK a) a
        (fun i hi ↦ ?_) (acyclicObjects_stupidTrunc F _ K ha a)
      rcases lt_or_gt_of_ne hi with h | h
      · exact isZero_stupidTrunc_X_of_isZero K _ i (hz i (Or.inl h))
      · exact isZero_stupidTruncLE_X_of_lt K a i h
    · refine ih (a + 1) _ (plus_stupidTruncGE K (a + 1)) (fun i hi ↦ ?_)
        (acyclicObjects_stupidTrunc F _ K ha)
      rcases hi with hi | hi
      · exact isZero_stupidTruncGE_X_of_lt K (a + 1) i hi
      · exact isZero_stupidTrunc_X_of_isZero K _ i (hz i (Or.inr (by push_cast; lia)))

/-- A complex of acyclic objects that vanishes outside `[a, b]` computes the right derived functor
of `F`. -/
private lemma computes_of_bounded (F : C ⥤ D) [F.Additive]
    (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K) (a b : ℤ)
    (hz : ∀ i, (i < a ∨ b < i) → IsZero (K.X i)) (ha : ∀ i, acyclicObjects F (K.X i)) :
    Computes F (plusObj K hK) :=
  computes_of_bounded_aux F (b - a).toNat a K hK (fun i hi ↦ hz i (by lia)) ha

private lemma computes_plusTruncLE (F : C ⥤ D) [F.Additive]
    (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K) (n : ℤ)
    (ha : ∀ i, acyclicObjects F (K.X i)) : Computes F (plusTruncLE K n hK) := by
  obtain ⟨a, hge⟩ := id hK
  refine computes_of_bounded F _ (plus_stupidTruncLE K hK n) a n (fun i hi ↦ ?_)
    (acyclicObjects_stupidTrunc F _ K ha)
  rcases hi with hi | hi
  · exact isZero_stupidTrunc_X_of_isZero K _ i ((CochainComplex.isStrictlyGE_iff K a).1 hge i hi)
  · exact isZero_stupidTruncLE_X_of_lt K n i hi

/-! ### Acyclic complexes of acyclic objects -/

private lemma quasiIsoAt_of_isIso_f {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ)
    (h : ∀ i, n - 1 ≤ i → i ≤ n + 1 → IsIso (f.f i)) : QuasiIsoAt f n := by
  rw [quasiIsoAt_iff]
  have h₁ : IsIso (((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n).map f).τ₁) :=
    h _ (by simp) (by rw [CochainComplex.prev]; lia)
  have h₂ : IsIso (((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n).map f).τ₂) :=
    h _ (by lia) (by lia)
  have h₃ : IsIso (((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n).map f).τ₃) :=
    h _ (by rw [CochainComplex.next]; lia) (by simp)
  have := ShortComplex.isIso_of_isIso
    ((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n).map f)
  infer_instance

private lemma isIso_πStupidTruncLE_f (K : CochainComplex C ℤ) {i n : ℤ} (hi : i ≤ n) :
    IsIso ((K.πStupidTrunc (ComplexShape.embeddingUpIntLE n)).f i) :=
  K.isIso_πStupidTrunc_f _ (i := (n - i).toNat) (by rw [ComplexShape.embeddingUpIntLE_f]; lia)

private lemma isGE_mapComplex_of_isGE_mapPlus (F : C ⥤ D) [F.Additive]
    (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K) (a : ℤ)
    (h : ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).obj (plusObj K hK)).IsGE a) :
    CochainComplex.IsGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) a := by
  rw [← DerivedCategory.isGE_Q_obj_iff]
  have : DerivedCategory.TStructure.t.IsGE
      (DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
        F.mapHomotopyCategory (ComplexShape.up ℤ)).obj K)) a :=
    (DerivedCategory.Plus.isGE_ι_obj_iff _ a).2 h
  exact DerivedCategory.TStructure.t.isGE_of_iso (DerivedCategory.Qh.mapIso
    ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app K) ≪≫
      (DerivedCategory.quotientCompQhIso D).app _) a

/-- The functor `F` maps an acyclic bounded below complex of acyclic objects to an acyclic
complex. -/
private lemma acyclic_map_of_acyclicObjects (F : C ⥤ D) [F.Additive]
    (K : CochainComplex C ℤ) (hK : CochainComplex.plus C K) (hac : K.Acyclic)
    (ha : ∀ i, acyclicObjects F (K.X i)) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic := by
  intro n
  let q := K.πStupidTrunc (ComplexShape.embeddingUpIntLE (n + 1))
  have hL : CochainComplex.IsGE (K.stupidTrunc (ComplexShape.embeddingUpIntLE (n + 1)))
      (n + 1) := by
    refine (CochainComplex.isGE_iff _ _).2 fun i hi ↦ ?_
    have := quasiIsoAt_of_isIso_f q i fun j _ hj ↦ isIso_πStupidTruncLE_f K (by lia)
    exact (exactAt_iff_of_quasiIsoAt q i).1 (hac i)
  have hFL := isGE_mapComplex_of_isGE_mapPlus F _ (plus_stupidTruncLE K hK (n + 1)) (n + 1)
    (isGE_map_of_computes F (plusTruncLE K (n + 1) hK) (n + 1) hL
      (computes_plusTruncLE F K hK (n + 1) ha))
  have : QuasiIsoAt ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q) n :=
    quasiIsoAt_of_isIso_f _ _ fun i _ hi ↦
      have := isIso_πStupidTruncLE_f K hi
      inferInstanceAs (IsIso (F.map (q.f i)))
  exact (exactAt_iff_of_quasiIsoAt ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map q) n).2
    ((CochainComplex.isGE_iff _ _).1 hFL n (by lia))

private lemma acyclicObjects_biprod (F : C ⥤ D) [F.Additive] (X Y : C)
    (hX : acyclicObjects F X) (hY : acyclicObjects F Y) : acyclicObjects F (X ⊞ Y) := by
  apply Functor.ComputesRightDerived.of_iso
    ((HomotopyCategory.Plus.singleFunctor C 0).mapBiprod X Y).symm
  exact computes_of_distTriang F _
    (Pretriangulated.binaryBiproductTriangle_distinguished _ _) hY hX

private lemma plus_mappingCone {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hK : CochainComplex.plus C K) (hL : CochainComplex.plus C L) :
    CochainComplex.plus C (mappingCone f) := by
  obtain ⟨a, ha⟩ := hK
  obtain ⟨b, hb⟩ := hL
  exact ⟨min (a - 1) b, isStrictlyGE_mappingCone f a b _ (by lia) (by lia)⟩

private lemma acyclicObjects_mappingCone_X (F : C ⥤ D) [F.Additive]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (hK : ∀ i, acyclicObjects F (K.X i))
    (hL : ∀ i, acyclicObjects F (L.X i)) (i : ℤ) : acyclicObjects F ((mappingCone f).X i) := by
  have heq : (mappingCone f).X i = (K.X ((ComplexShape.up ℤ).next i) ⊞ L.X i) :=
    dite_eq_left (by simp)
  rw [heq]
  exact acyclicObjects_biprod F _ _ (hK _) (hL i)

/-- The functor `F` maps a quasi-isomorphism between bounded below complexes of acyclic objects to a
quasi-isomorphism. -/
private lemma quasiIso_map_of_acyclicObjects (F : C ⥤ D) [F.Additive]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (hf : QuasiIso f)
    (hK : CochainComplex.plus C K) (hL : CochainComplex.plus C L)
    (haK : ∀ i, acyclicObjects F (K.X i)) (haL : ∀ i, acyclicObjects F (L.X i)) :
    QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  have hc := acyclic_map_of_acyclicObjects F (mappingCone f) (plus_mappingCone f hK hL)
    ((quasiIso_iff_acyclic_mappingCone f).1 hf) (acyclicObjects_mappingCone_X F f haK haL)
  refine (quasiIso_iff_acyclic_mappingCone _).2 fun i ↦ ?_
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact (hc i).isZero_homology.of_iso
    (((HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) i).mapIso
      (mappingCone.mapHomologicalComplexIso f F)).symm)

/-! ### Resolutions by acyclic objects -/

/-- If every object embeds in an acyclic one, then a bounded below complex with cohomology in
degrees `≥ a` has a quasi-isomorphism to a complex of acyclic objects in degrees `≥ a`. -/
private lemma exists_quasiIso_acyclicTerms (F : C ⥤ D) [F.Additive]
    (h : ∀ X : C, ∃ (Y : C) (i : X ⟶ Y), Mono i ∧ acyclicObjects F Y)
    (X : HomotopyCategory.Plus C) (a : ℤ) (hX : CochainComplex.IsGE X.obj.as a) :
    ∃ (Y : HomotopyCategory.Plus C) (r : X ⟶ Y), HomotopyCategory.Plus.quasiIso C r ∧
      acyclicTerms F Y ∧ CochainComplex.IsStrictlyGE Y.obj.as a := by
  have : (acyclicObjects F).ContainsZero := ⟨0, isZero_zero C,
    computes_of_isZero F ((HomotopyCategory.Plus.singleFunctor C 0).map_isZero (isZero_zero C))⟩
  obtain ⟨N, r, hr, hN, _, hn⟩ := CochainComplex.exists_quasiIso_prop_isStrictlyGE
    (acyclicObjects F) (fun A ↦ let ⟨B, i, hi, hB⟩ := h A; ⟨B, hB, i, hi⟩) a X.obj.as
  exact ⟨plusObj N ⟨a, hn⟩, ObjectProperty.homMk ((HomotopyCategory.quotient C _).map r),
    (HomotopyCategory.quotient_map_mem_quasiIso_iff r).2 hr, hN, hn⟩

/-- The complex underlying an object of `K⁺(E)` is bounded below. -/
private lemma plus_obj_as {E : Type*} [Category* E] [Abelian E] (X : HomotopyCategory.Plus E) :
    CochainComplex.plus E X.obj.as :=
  (HomotopyCategory.plus_quotient_obj_iff X.obj.as).1 X.property

/-- The inclusion of the complexes with acyclic terms, as a morphism of localizers. It is an
abbreviation so that lemmas on `inclusionLocalizerMorphism` apply. -/
private abbrev acyclicTermsι (F : C ⥤ D) [F.Additive] :
    LocalizerMorphism ((HomotopyCategory.Plus.quasiIso C).inverseImage (acyclicTerms F).ι)
      (HomotopyCategory.Plus.quasiIso C) :=
  CategoryTheory.LeftDerivedByResolutions.inclusionLocalizerMorphism _ (acyclicTerms F)

private lemma exists_acyclicTerms (F : C ⥤ D) [F.Additive]
    (h : ∀ X : C, ∃ (Y : C) (i : X ⟶ Y), Mono i ∧ acyclicObjects F Y)
    (X : HomotopyCategory.Plus C) :
    ∃ (Y : HomotopyCategory.Plus C) (_ : acyclicTerms F Y) (r : X ⟶ Y),
      HomotopyCategory.Plus.quasiIso C r := by
  obtain ⟨a, ha⟩ := plus_obj_as X
  obtain ⟨Y, r, hr, hY, _⟩ := exists_quasiIso_acyclicTerms F h X a inferInstance
  exact ⟨Y, hY, r, hr⟩

private lemma isRightDerivabilityStructure_acyclicTermsι (F : C ⥤ D) [F.Additive]
    (h : ∀ X : C, ∃ (Y : C) (i : X ⟶ Y), Mono i ∧ acyclicObjects F Y) :
    (acyclicTermsι F).IsRightDerivabilityStructure :=
  have := quasiIsoPlus_isSaturated (C := C) |>.hasLeftCalculusOfFractions
  LocalizerMorphism.isRightDerivabilityStructure_of_resolutions _ _ (exists_acyclicTerms F h)

private lemma derives_acyclicTermsι (F : C ⥤ D) [F.Additive] :
    (acyclicTermsι F).Derives (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) := by
  intro X Y f hf
  have hF := quasiIso_map_of_acyclicObjects F f.hom.hom.out (quasiIso_out hf)
    (plus_obj_as X.obj) (plus_obj_as Y.obj) X.property Y.property
  have h : HomotopyCategory.quasiIso D _ ((F.mapHomotopyCategory _).map
      ((HomotopyCategory.quotient C _).map f.hom.hom.out)) :=
    (HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hF
  rw [HomotopyCategory.quotient_map_out] at h
  exact Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso D)
    (F.mapHomotopyCategoryPlus.map f.hom) h

/-- The triangle of `K⁺(𝒜)` attached to the mapping cone of a morphism of bounded below
complexes. -/
private noncomputable def mappingConeTrianglePlus {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hK : CochainComplex.plus C K) (hL : CochainComplex.plus C L) :
    Pretriangulated.Triangle (HomotopyCategory.Plus C) :=
  Pretriangulated.Triangle.mk
    (ObjectProperty.homMk (X := plusObj K hK) (Y := plusObj L hL)
      ((HomotopyCategory.quotient C _).map f))
    (ObjectProperty.homMk (X := plusObj L hL)
      (Y := plusObj (mappingCone f) (plus_mappingCone f hK hL))
      ((HomotopyCategory.quotient C _).map (mappingCone.inr f)))
    (ObjectProperty.homMk
      (X := plusObj (mappingCone f) (plus_mappingCone f hK hL))
      (Y := (plusObj K hK)⟦(1 : ℤ)⟧)
      ((mappingCone.triangleh f).mor₃ ≫
        ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ)).inv.app (plusObj K hK)))

private lemma mappingConeTrianglePlus_distinguished {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (hK : CochainComplex.plus C K) (hL : CochainComplex.plus C L) :
    mappingConeTrianglePlus f hK hL ∈ distTriang _ := by
  rw [← Functor.map_distinguished_iff (HomotopyCategory.Plus.ι C)]
  refine Pretriangulated.isomorphic_distinguished _
    (HomotopyCategory.mappingCone_triangleh_distinguished f) _
    (Pretriangulated.Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have h : (CategoryTheory.shiftFunctor (HomotopyCategory C (ComplexShape.up ℤ)) (1 : ℤ)).map
        (Iso.refl (((HomotopyCategory.Plus.ι C).mapTriangle.obj
          (mappingConeTrianglePlus f hK hL)).obj₁)).hom = 𝟙 _ := by simp
    have h₂ : ((mappingCone.triangleh f).mor₃ ≫
        ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ)).inv.app (plusObj K hK)) ≫
        ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ)).hom.app (plusObj K hK) =
        (mappingCone.triangleh f).mor₃ :=
      (Category.assoc _ _ _).trans
        ((congrArg (fun g ↦ (mappingCone.triangleh f).mor₃ ≫ g)
          (Iso.inv_hom_id_app ((HomotopyCategory.Plus.ι C).commShiftIso (1 : ℤ))
            (plusObj K hK))).trans (Category.comp_id _))
    exact (congrArg (fun g ↦ ((HomotopyCategory.Plus.ι C).mapTriangle.obj
        (mappingConeTrianglePlus f hK hL)).mor₃ ≫ g) h).trans
      ((Category.comp_id _).trans (h₂.trans (Category.id_comp _).symm))

end Acyclic

section Resolutions

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Abelian C] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]

private lemma isTriangulated_of_isIso_app (F : C ⥤ D) [F.Additive]
    (h : ∀ X : C, ∃ (Y : C) (i : X ⟶ Y), Mono i ∧ acyclicObjects F Y)
    (RF : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (α : F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶ DerivedCategory.Plus.Qh ⋙ RF)
    [RF.CommShift ℤ] [NatTrans.CommShift α ℤ]
    (hα : ∀ X : HomotopyCategory.Plus C, acyclicTerms F X → IsIso (α.app X)) :
    RF.IsTriangulated := by
  have := isRightDerivabilityStructure_acyclicTermsι F h
  have := quasiIsoPlus_isSaturated (C := C) |>.hasLeftCalculusOfFractions
  have : (acyclicTermsι F).arrow.HasRightResolutions :=
    LocalizerMorphism.hasRightResolutions_arrow_of_resolutions _ _ (exists_acyclicTerms F h)
  have : ((acyclicTerms F).ι ⋙ DerivedCategory.Plus.Qh).mapArrow.EssSurj :=
    LocalizerMorphism.essSurj_mapArrow_functor_comp (acyclicTermsι F) _
  refine RF.isTriangulated_of_leftExtension α fun X Y f ↦ ?_
  let g := ((acyclicTerms F).ι ⋙ DerivedCategory.Plus.Qh).mapArrow.objPreimage (Arrow.mk f)
  let e := ((acyclicTerms F).ι ⋙ DerivedCategory.Plus.Qh).mapArrow.objObjPreimageIso (Arrow.mk f)
  let T := mappingConeTrianglePlus g.hom.hom.hom.out (plus_obj_as g.left.obj)
    (plus_obj_as g.right.obj)
  refine ⟨T, mappingConeTrianglePlus_distinguished _ _ _, hα _ g.left.property,
    hα _ g.right.property, hα _ (acyclicObjects_mappingCone_X F _
      g.left.property g.right.property), ?_⟩
  have heq : T.mor₁ = g.hom.hom :=
    ObjectProperty.hom_ext _ (HomotopyCategory.quotient_map_out g.hom.hom.hom)
  rw [heq]
  rw [Functor.mapArrow_obj, Functor.comp_map, ObjectProperty.ι_map] at e
  exact ⟨e⟩

/-- The unit of a right derived functor is invertible at complexes with acyclic terms. -/
private lemma isIso_app_of_acyclicTerms (F : C ⥤ D) [F.Additive]
    (h : ∀ X : C, ∃ (Y : C) (i : X ⟶ Y), Mono i ∧ acyclicObjects F Y)
    (RF : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (α : F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶ DerivedCategory.Plus.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso C)]
    (X : HomotopyCategory.Plus C) (hX : acyclicTerms F X) : IsIso (α.app X) :=
  have := isRightDerivabilityStructure_acyclicTermsι F h
  (derives_acyclicTermsι F).isIso_of_isRightDerivedFunctor α ⟨X, hX⟩

private lemma isGE_obj_of_isIso_app (F : C ⥤ D) [F.Additive]
    (h : ∀ X : C, ∃ (Y : C) (i : X ⟶ Y), Mono i ∧ acyclicObjects F Y)
    (RF : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (α : F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶ DerivedCategory.Plus.Qh ⋙ RF)
    (hα : ∀ X : HomotopyCategory.Plus C, acyclicTerms F X → IsIso (α.app X))
    (X : HomotopyCategory.Plus C) (a : ℤ) (hX : CochainComplex.IsGE X.obj.as a) :
    (RF.obj (DerivedCategory.Plus.Qh.obj X)).IsGE a := by
  obtain ⟨Y, r, hr, hY, hge⟩ := exists_quasiIso_acyclicTerms F h X a hX
  have := hα Y hY
  have := Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C) r hr
  have := isGE_mapHomotopyCategoryPlus_obj F Y a
  exact DerivedCategory.Plus.TStructure.t.isGE_of_iso
    (asIso (α.app Y) ≪≫ (RF.mapIso (asIso (DerivedCategory.Plus.Qh.map r))).symm) a

/-- If every object of `𝒜` embeds in an object acyclic for `RF`, then `RF` is defined on `K⁺(𝒜)`, is
triangulated, and is computed by the bounded below complexes of right acyclic objects. -/
public theorem hasRightDerivedFunctor_of_enough_source_acyclic_objects (F : C ⥤ D) [F.Additive]
    (h : ∀ X : C, ∃ (Y : C) (i : X ⟶ Y), Mono i ∧
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).ComputesRightDerived
        (HomotopyCategory.Plus.quasiIso C) ((HomotopyCategory.Plus.singleFunctor C 0).obj Y)) :
    ∃ h : (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasPointwiseRightDerivedFunctor
        (HomotopyCategory.Plus.quasiIso C),
      letI := h
      ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
          DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).IsTriangulated ∧
        ∀ X : HomotopyCategory.Plus C,
          (∀ n : ℤ, F.rightAcyclic (X.obj.as.X n)) →
            IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
              DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app X) := by
  let G := F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh
  have := isRightDerivabilityStructure_acyclicTermsι F h
  have hRF := (derives_acyclicTermsι F).hasPointwiseRightDerivedFunctor
  let RF := G.totalRightDerived DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)
  let α := G.totalRightDerivedUnit DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)
  have hα := isIso_app_of_acyclicTerms F h RF α
  have hRF' : RF.IsTriangulated := isTriangulated_of_isIso_app F h RF α hα
  refine ⟨hRF, hRF', fun X hX ↦ ?_⟩
  exact isIso_app_of_plus F (fun L hL a ha ↦
      have := ha
      isGE_obj_of_isIso_app F h RF α hα (plusObj L hL) a
        (inferInstance : CochainComplex.IsGE L a))
    X.obj.as (plus_obj_as X) hX

/-- Suppose that every object of `𝒜` embeds in an object acyclic for `RF`, and let `(RF, α)` be a
right derived functor of `F`. Then `α` is invertible at the bounded below complexes with acyclic
terms, and `RF` maps a complex with cohomology in degrees `≥ a` to an object that is `≥ a`. -/
public theorem isIso_unit_and_isGE_of_enough_source_acyclic_objects (F : C ⥤ D) [F.Additive]
    (h : ∀ X : C, ∃ (Y : C) (i : X ⟶ Y), Mono i ∧
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).ComputesRightDerived
        (HomotopyCategory.Plus.quasiIso C) ((HomotopyCategory.Plus.singleFunctor C 0).obj Y))
    (RF : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (α : F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶ DerivedCategory.Plus.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso C)] :
    (∀ X : HomotopyCategory.Plus C,
      (∀ n, (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).ComputesRightDerived
        (HomotopyCategory.Plus.quasiIso C)
        ((HomotopyCategory.Plus.singleFunctor C 0).obj (X.obj.as.X n))) →
      IsIso (α.app X)) ∧
    (∀ (X : HomotopyCategory.Plus C) (a : ℤ), CochainComplex.IsGE X.obj.as a →
      (RF.obj (DerivedCategory.Plus.Qh.obj X)).IsGE a) := by
  have hα := isIso_app_of_acyclicTerms F h RF α
  exact ⟨hα, isGE_obj_of_isIso_app F h RF α hα⟩

/-- Suppose that every object of `𝒜` embeds in an object acyclic for `RF`, and let `(RF, α)` be a
right derived functor of `F`. Then a bounded below complex `X` computes `RF`
(`CategoryTheory.Functor.ComputesRightDerived`) if and only if `α` is invertible at `X`. -/
public theorem computesRightDerived_iff_isIso_unit_of_enough_source_acyclic_objects
    (F : C ⥤ D) [F.Additive]
    (h : ∀ X : C, ∃ (Y : C) (i : X ⟶ Y), Mono i ∧
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).ComputesRightDerived
        (HomotopyCategory.Plus.quasiIso C) ((HomotopyCategory.Plus.singleFunctor C 0).obj Y))
    (RF : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    (α : F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶ DerivedCategory.Plus.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.Plus.quasiIso C)]
    (X : HomotopyCategory.Plus C) :
    (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).ComputesRightDerived
      (HomotopyCategory.Plus.quasiIso C) X ↔ IsIso (α.app X) := by
  have := quasiIsoPlus_isSaturated (C := C) |>.hasLeftCalculusOfFractions
  refine computesRightDerived_iff_isIso_app _ DerivedCategory.Plus.Qh RF _ α X fun K ↦ ?_
  obtain ⟨a, ha⟩ := plus_obj_as K
  obtain ⟨I, s, hs, hI, _⟩ := exists_quasiIso_acyclicTerms F h K a inferInstance
  exact ⟨I, s, hs, (isIso_unit_and_isGE_of_enough_source_acyclic_objects F h RF α).1 I hI⟩

variable [HasDerivedCategory.{w} Cᵒᵖ] [HasDerivedCategory.{w'} Dᵒᵖ]

/-- Let `F : 𝒜 ⥤ ℬ` be an additive functor between abelian categories. 1. If every object of `𝒜`
embeds in an object acyclic for `RF`, then `RF` is defined on `K⁺(𝒜)`, the functor
`RF : D⁺(𝒜) ⥤ D⁺(ℬ)` is exact, and every bounded below complex with right acyclic terms computes
`RF`. 2. If every object of `𝒜` is a quotient of an object acyclic for `LF`, then `LF` is defined on
`K⁻(𝒜)`, is exact, and is computed by bounded above complexes of objects acyclic for `LF`. Part (2)
is stated through opposite categories: `K⁻(𝒜)` is `K⁺(𝒜ᵒᵖ)`, and `LF` is the right derived functor
of `F.op`. -/
@[stacks 05TA, sga "4 XVII 1.2.7"]
public theorem hasDerivedFunctors_of_enough_acyclic_objects (F : C ⥤ D) [F.Additive] :
    ((∀ X : C, ∃ (Y : C) (i : X ⟶ Y), Mono i ∧
        (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).ComputesRightDerived
          (HomotopyCategory.Plus.quasiIso C)
          ((HomotopyCategory.Plus.singleFunctor C 0).obj Y)) →
      ∃ h : (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasPointwiseRightDerivedFunctor
          (HomotopyCategory.Plus.quasiIso C),
        letI := h
        ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
            DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).IsTriangulated ∧
          ∀ X : HomotopyCategory.Plus C,
            (∀ n : ℤ, F.rightAcyclic (X.obj.as.X n)) →
              IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
                DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)).app X)) ∧
    ((∀ X : C, ∃ (Y : C) (p : Y ⟶ X), Epi p ∧
        (F.op.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).ComputesRightDerived
          (HomotopyCategory.Plus.quasiIso Cᵒᵖ)
          ((HomotopyCategory.Plus.singleFunctor Cᵒᵖ 0).obj (Opposite.op Y))) →
      ∃ h : (F.op.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasPointwiseRightDerivedFunctor
          (HomotopyCategory.Plus.quasiIso Cᵒᵖ),
        letI := h
        ((F.op.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
            DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso Cᵒᵖ)).IsTriangulated ∧
          ∀ X : HomotopyCategory.Plus Cᵒᵖ,
            (∀ n : ℤ, F.op.rightAcyclic (X.obj.as.X n)) →
              IsIso (((F.op.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
                DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso Cᵒᵖ)).app X)) := by
  refine ⟨hasRightDerivedFunctor_of_enough_source_acyclic_objects F, fun h ↦
    hasRightDerivedFunctor_of_enough_source_acyclic_objects F.op fun X ↦ ?_⟩
  obtain ⟨Y, p, hp, hY⟩ := h X.unop
  exact ⟨Opposite.op Y, p.op, inferInstance, hY⟩

end Resolutions

end CategoryTheory.Functor

end
