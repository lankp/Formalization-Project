/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Coproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Preliminaries.Categories.Localization.DiscreteDiagrams
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.MoreOnAlgebra.HomologyColimit

/-!
# Direct sums in the derived category

Let `A` be an abelian category in which direct sums indexed by `J` exist and are exact.  Then the
derived category `D(A)` has direct sums indexed by `J`, and they are computed by the direct sums of
complexes: the functor `Q : C(A) ⥤ D(A)` preserves them.

The set `J` is arbitrary; the source has countable direct sums.  If `A` has enough injectives and
exact countable products, then `Q` preserves all direct sums that exist in `A`, exact or not.

## Main results

* `DerivedCategory.preservesColimitsOfShape_discrete_Q`: `Q` preserves exact direct sums.
* `DerivedCategory.preservesColimitsOfShape_discrete_homologyFunctor`: cohomology commutes with
  exact direct sums.
* `DerivedCategory.nonempty_isColimit_mapCocone_Q`,
  `DerivedCategory.hasCountableCoproducts_of_countableAB4`: the case of countable direct sums.
* `DerivedCategory.preservesColimitsOfShape_discrete_Q_of_enoughInjectives`: `Q` preserves direct
  sums if `A` has enough injectives and exact countable products.

## References

* [Stacks Project, Tag 0A5L](https://stacks.math.columbia.edu/tag/0A5L)
-/

@[expose] public section

open CategoryTheory Limits

universe t w v u

/-- Let `F : C ⥤ D` be essentially surjective.  If `F` and `F ⋙ G` preserve coproducts indexed by
`J`, then so does `G`. -/
theorem CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_essSurj_comp {C D E : Type*}
    [Category* C] [Category* D] [Category* E] (F : C ⥤ D) (G : D ⥤ E) (J : Type*)
    [HasCoproductsOfShape J C] [F.EssSurj] [PreservesColimitsOfShape (Discrete J) F]
    [PreservesColimitsOfShape (Discrete J) (F ⋙ G)] : PreservesColimitsOfShape (Discrete J) G where
  preservesColimit {K} := by
    let L : Discrete J ⥤ C := Discrete.functor fun j ↦ F.objPreimage (K.obj ⟨j⟩)
    have : PreservesColimit (L ⋙ F) G := preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves F (colimit.isColimit L))
      (isColimitOfPreserves (F ⋙ G) (colimit.isColimit L))
    exact preservesColimit_of_iso_diagram G
      (Discrete.natIso fun j ↦ F.objObjPreimageIso (K.obj j) : L ⋙ F ≅ K)

variable (A : Type u) [Category.{v} A] [Abelian A]

/-! ### The homotopy category -/

section

variable {A} {J : Type t} [HasCoproductsOfShape J A]

/-- In degree `n`, the direct sum of complexes `∐ Kⱼ` with its injections is a direct sum in `A`. -/
noncomputable def CochainComplex.isColimitCoproductEval (K : J → CochainComplex A ℤ) (n : ℤ) :
    IsColimit (Cofan.mk ((∐ K).X n) fun j ↦ (Sigma.ι K j).f n) :=
  isColimitCofanMkObjOfIsColimit (HomologicalComplex.eval A (ComplexShape.up ℤ) n) _ _
    (coproductIsCoproduct K)

/-- Two morphisms on a direct sum of complexes are homotopic if their restrictions to the summands
are. -/
noncomputable def CochainComplex.homotopyCoproductOfComponents {K : J → CochainComplex A ℤ}
    {Y : CochainComplex A ℤ} {f g : ∐ K ⟶ Y}
    (H : ∀ j, Homotopy (Sigma.ι K j ≫ f) (Sigma.ι K j ≫ g)) :
    Homotopy f g where
  hom p q := Cofan.IsColimit.desc (CochainComplex.isColimitCoproductEval K p) fun j ↦ (H j).hom p q
  zero p q hpq := Cofan.IsColimit.hom_ext (CochainComplex.isColimitCoproductEval K p) _ _ fun j ↦
    (Cofan.IsColimit.fac (CochainComplex.isColimitCoproductEval K p) _ j).trans
      (((H j).zero p q hpq).trans comp_zero.symm)
  comm n := Cofan.IsColimit.hom_ext (CochainComplex.isColimitCoproductEval K n) _ _ fun j ↦ by
    have h (p q : ℤ) : (Sigma.ι K j).f p ≫
        Cofan.IsColimit.desc (CochainComplex.isColimitCoproductEval K p) (fun j ↦ (H j).hom p q) =
          (H j).hom p q :=
      Cofan.IsColimit.fac (CochainComplex.isColimitCoproductEval K p) _ j
    have := (H j).comm n
    simp only [HomologicalComplex.comp_f] at this
    simp only [Cofan.mk_pt, Cofan.inj, Cofan.mk_ι_app, Preadditive.comp_add, ← dNext_comp_left,
      ← prevD_comp_left, h, this]

variable (A) in
/-- The direct sum of complexes is a direct sum in the homotopy category. -/
noncomputable def HomotopyCategory.isColimitQuotientCoproductCofan (K : J → CochainComplex A ℤ) :
    IsColimit (Cofan.mk ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (∐ K))
      fun j ↦ (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (Sigma.ι K j)) :=
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have h (s : Cofan fun j ↦ q.obj (K j)) (j : J) : q.map (Sigma.ι K j) ≫ q.map (Sigma.desc fun j ↦
      q.preimage (Y := s.pt.as) (s.inj j)) = s.inj j :=
    (q.map_comp _ _).symm.trans ((congrArg q.map (Sigma.ι_comp_desc _ _)).trans
      (q.map_preimage (Y := s.pt.as) _))
  Cofan.IsColimit.mk _ (fun s ↦ q.map (Sigma.desc fun j ↦ q.preimage (Y := s.pt.as) (s.inj j))) h
    fun s m hm ↦ by
      obtain ⟨m, rfl⟩ := q.map_surjective (Y := s.pt.as) m
      refine HomotopyCategory.eq_of_homotopy _ _
        (CochainComplex.homotopyCoproductOfComponents fun j ↦ HomotopyCategory.homotopyOfEq _ _ ?_)
      rw [Functor.map_comp, Functor.map_comp]
      exact (hm j).trans (h s j).symm

end

/-- The functor from complexes to the homotopy category preserves direct sums. -/
theorem HomotopyCategory.preservesColimitsOfShape_discrete_quotient (J : Type t)
    [HasCoproductsOfShape J A] :
    PreservesColimitsOfShape (Discrete J) (HomotopyCategory.quotient A (ComplexShape.up ℤ)) :=
  have (K : J → CochainComplex A ℤ) :
      PreservesColimit (Discrete.functor K) (HomotopyCategory.quotient A (ComplexShape.up ℤ)) :=
    preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct K)
      ((isColimitMapCoconeCofanMkEquiv _ K (Sigma.ι K)).symm
        (HomotopyCategory.isColimitQuotientCoproductCofan A K))
  preservesColimitsOfShape_of_discrete _

/-- The homotopy category has direct sums if `A` has. -/
theorem HomotopyCategory.hasCoproductsOfShape (J : Type t) [HasCoproductsOfShape J A] :
    HasCoproductsOfShape J (HomotopyCategory A (ComplexShape.up ℤ)) where
  has_colimit F :=
    have : HasColimit (Discrete.functor fun j ↦ F.obj ⟨j⟩) :=
      ⟨⟨_, HomotopyCategory.isColimitQuotientCoproductCofan A fun j ↦ (F.obj ⟨j⟩).as⟩⟩
    hasColimit_of_iso (F := Discrete.functor fun j ↦ F.obj ⟨j⟩) Discrete.natIsoFunctor

/-! ### Exact direct sums -/

section Exact

variable (J : Type t) [HasCoproductsOfShape J A] [HasExactColimitsOfShape (Discrete J) A]

/-- The cohomology of objects of the homotopy category commutes with exact direct sums. -/
theorem HomotopyCategory.preservesColimitsOfShape_discrete_homologyFunctor (n : ℤ) :
    PreservesColimitsOfShape (Discrete J)
      (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n) :=
  have := HomotopyCategory.preservesColimitsOfShape_discrete_quotient A J
  have := DCAG.HomologyColimit.preservesColimitsOfShape_homologyFunctor (A := A) (J := Discrete J)
    (ComplexShape.up ℤ) n
  have : PreservesColimitsOfShape (Discrete J) (HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n) :=
    preservesColimitsOfShape_of_natIso
      (HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) n).symm
  CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_essSurj_comp
    (HomotopyCategory.quotient A _) _ J

/-- An exact direct sum of quasi-isomorphisms in the homotopy category is a quasi-isomorphism. -/
theorem HomotopyCategory.quasiIso_isStableUnderCoproductsOfShape :
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).IsStableUnderCoproductsOfShape J := by
  refine .mk _ _ fun X Y _ _ f hf ↦ (HomotopyCategory.mem_quasiIso_iff _).2 fun n ↦ ?_
  have := HomotopyCategory.preservesColimitsOfShape_discrete_homologyFunctor A J n
  set H := HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n
  have (j : J) : IsIso (H.map (f j)) := (HomotopyCategory.mem_quasiIso_iff _).1 (hf j) n
  have h : sigmaComparison H X ≫ H.map (Limits.Sigma.map f) =
      (Limits.Sigma.map fun j ↦ H.map (f j)) ≫ sigmaComparison H Y := by
    ext j
    rw [ι_comp_sigmaComparison_assoc, ← H.map_comp, Sigma.ι_map, H.map_comp, Sigma.ι_map_assoc,
      ι_comp_sigmaComparison]
  exact IsIso.of_isIso_fac_left h

variable [HasDerivedCategory.{w} A]

/-- The localization functor `K(A) ⥤ D(A)` preserves exact direct sums. -/
theorem DerivedCategory.preservesColimitsOfShape_discrete_Qh :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.Qh (C := A)) :=
  have := HomotopyCategory.hasCoproductsOfShape A J
  have := HomotopyCategory.quasiIso_isStableUnderCoproductsOfShape A J
  Localization.preservesCoproductsOfShape_of_hasLeftCalculusOfFractions DerivedCategory.Qh
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) J

/-- The localization functor from complexes to `D(A)` preserves exact direct sums. -/
theorem DerivedCategory.preservesColimitsOfShape_discrete_Q :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := A)) :=
  have := HomotopyCategory.preservesColimitsOfShape_discrete_quotient A J
  have := DerivedCategory.preservesColimitsOfShape_discrete_Qh A J
  preservesColimitsOfShape_of_natIso (DerivedCategory.quotientCompQhIso A)

/-- The cohomology of objects of `D(A)` commutes with exact direct sums. -/
theorem DerivedCategory.preservesColimitsOfShape_discrete_homologyFunctor (n : ℤ) :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.homologyFunctor A n) :=
  have := DerivedCategory.preservesColimitsOfShape_discrete_Q A J
  have := DCAG.HomologyColimit.preservesColimitsOfShape_homologyFunctor (A := A) (J := Discrete J)
    (ComplexShape.up ℤ) n
  have : PreservesColimitsOfShape (Discrete J)
      (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor A n) :=
    preservesColimitsOfShape_of_natIso (DerivedCategory.homologyFunctorFactors A n).symm
  CategoryTheory.Limits.preservesColimitsOfShape_discrete_of_essSurj_comp DerivedCategory.Q _ J

end Exact

section Countable

variable [HasDerivedCategory.{w} A] [HasCountableCoproducts A] [CountableAB4 A]

/-- If countable direct sums are exact in `A`, then the direct sum of a countable family of
complexes is their direct sum in the derived category. -/
@[stacks 0A5L]
theorem DerivedCategory.nonempty_isColimit_mapCocone_Q (J : Type) [Countable J]
    (K : J → CochainComplex A ℤ) :
    Nonempty (IsColimit ((DerivedCategory.Q (C := A)).mapCocone (Cofan.mk (∐ K) (Sigma.ι K)))) :=
  have := DerivedCategory.preservesColimitsOfShape_discrete_Q A J
  ⟨isColimitOfPreserves _ (coproductIsCoproduct K)⟩

/-- If countable direct sums exist and are exact in `A`, then the derived category of `A` has
countable direct sums. -/
@[stacks 0A5L]
theorem DerivedCategory.hasCountableCoproducts_of_countableAB4 :
    HasCountableCoproducts (DerivedCategory A) where
  out J _ := ⟨fun F ↦
    have := DerivedCategory.preservesColimitsOfShape_discrete_Q A J
    let K : Discrete J ⥤ CochainComplex A ℤ :=
      Discrete.functor fun j ↦ DerivedCategory.Q.objPreimage (F.obj ⟨j⟩)
    have : HasColimit (K ⋙ DerivedCategory.Q) :=
      ⟨⟨_, isColimitOfPreserves DerivedCategory.Q (colimit.isColimit K)⟩⟩
    hasColimit_of_iso (Discrete.natIso fun j ↦ DerivedCategory.Q.objObjPreimageIso (F.obj j) :
      K ⋙ DerivedCategory.Q ≅ F).symm⟩

end Countable

/-! ### Direct sums by K-injective complexes -/

/-- Let `F : C ⥤ E` be a functor such that every object of `E` is isomorphic to some `F(I)` with
`Hom(X, I) ⟶ Hom(F(X), F(I))` bijective for all `X`.  Then `F` preserves coproducts. -/
theorem CategoryTheory.Functor.nonempty_isColimit_mapCofan_of_exists_map_bijective {C E : Type*}
    [Category* C] [Category* E] (F : C ⥤ E) (hF : ∀ Y : E, ∃ I : C, ∃ _e : F.obj I ≅ Y,
      ∀ X : C, Function.Bijective (F.map : (X ⟶ I) → _))
    {J : Type*} {K : J → C} {S : C} (ι : ∀ j, K j ⟶ S) (hc : IsColimit (Cofan.mk S ι)) :
    Nonempty (IsColimit (Cofan.mk (F.obj S) fun j ↦ F.map (ι j))) := by
  have hd (s : Cofan fun j ↦ F.obj (K j)) :
      ∃! m : F.obj S ⟶ s.pt, ∀ j, F.map (ι j) ≫ m = s.inj j := by
    obtain ⟨I, e, hI⟩ := hF s.pt
    choose l hl using fun j ↦ (hI (K j)).surjective (s.inj j ≫ e.inv)
    have ha (j : J) : ι j ≫ Cofan.IsColimit.desc hc l = l j := Cofan.IsColimit.fac hc l j
    refine ⟨F.map (Cofan.IsColimit.desc hc l) ≫ e.hom, fun j ↦ ?_, fun m hm ↦ ?_⟩
    · rw [← F.map_comp_assoc, ha, hl, Category.assoc, e.inv_hom_id, Category.comp_id]
    · obtain ⟨b, hb⟩ := (hI S).surjective (m ≫ e.inv)
      have h (j : J) : ι j ≫ b = l j :=
        (hI (K j)).injective (by rw [F.map_comp, hb, ← Category.assoc, hm, hl])
      have : b = Cofan.IsColimit.desc hc l :=
        Cofan.IsColimit.hom_ext hc _ _ fun j ↦ (h j).trans (ha j).symm
      rw [← this, hb, Category.assoc, e.inv_hom_id, Category.comp_id]
  exact ⟨Cofan.IsColimit.mk _ (fun s ↦ (hd s).choose) (fun s ↦ (hd s).choose_spec.1)
    fun s m hm ↦ (hd s).choose_spec.2 m hm⟩

variable [HasDerivedCategory.{w} A]

/-- Assume that every complex has a quasi-isomorphism to a K-injective complex.  Then every object
of `D(A)` is the image of an object `I` of the homotopy category such that the morphisms to `I` are
the same in both categories. -/
theorem DerivedCategory.exists_map_bijective_Qh_of_exists_quasiIso_isKInjective
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      QuasiIso f ∧ I.IsKInjective) (Y : DerivedCategory A) :
    ∃ I : HomotopyCategory A (ComplexShape.up ℤ), ∃ _e : DerivedCategory.Qh.obj I ≅ Y,
      ∀ X : HomotopyCategory A (ComplexShape.up ℤ),
        Function.Bijective (DerivedCategory.Qh.map : (X ⟶ I) → _) := by
  obtain ⟨I, f, hf, hI⟩ := hres (DerivedCategory.Q.objPreimage Y)
  exact ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I,
    (DerivedCategory.quotientCompQhIso A).app I ≪≫
      (asIso (DerivedCategory.Q.map f)).symm ≪≫ DerivedCategory.Q.objObjPreimageIso Y,
    fun X ↦ CochainComplex.IsKInjective.Qh_map_bijective X I⟩

variable [EnoughInjectives A] [HasProductsOfShape ℕ A] [HasExactLimitsOfShape (Discrete ℕ) A]

/-- Let `A` have enough injectives and exact countable products.  Then every object of `D(A)` is the
image of an object `I` of the homotopy category such that the morphisms to `I` are the same in both
categories. -/
theorem DerivedCategory.exists_map_bijective_Qh (Y : DerivedCategory A) :
    ∃ I : HomotopyCategory A (ComplexShape.up ℤ), ∃ _e : DerivedCategory.Qh.obj I ≅ Y,
      ∀ X : HomotopyCategory A (ComplexShape.up ℤ),
        Function.Bijective (DerivedCategory.Qh.map : (X ⟶ I) → _) :=
  DerivedCategory.exists_map_bijective_Qh_of_exists_quasiIso_isKInjective A
    (fun K ↦ by
      obtain ⟨I, f, hf, hI⟩ := CochainComplex.exists_quasiIso_isKInjective K
      exact ⟨I, f, hf, hI⟩) Y

/-- If `A` has enough injectives and exact countable products, then the functor from complexes to
`D(A)` preserves all direct sums that exist in `A`. -/
theorem DerivedCategory.preservesColimitsOfShape_discrete_Q_of_enoughInjectives (J : Type t)
    [HasCoproductsOfShape J A] :
    PreservesColimitsOfShape (Discrete J) (DerivedCategory.Q (C := A)) :=
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have (K : J → CochainComplex A ℤ) :
      PreservesColimit (Discrete.functor K) (DerivedCategory.Q (C := A)) :=
    have := preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct K)
      ((isColimitMapCoconeCofanMkEquiv (q ⋙ DerivedCategory.Qh) K (Sigma.ι K)).symm
        (Functor.nonempty_isColimit_mapCofan_of_exists_map_bijective DerivedCategory.Qh
          (DerivedCategory.exists_map_bijective_Qh A) (fun j ↦ q.map (Sigma.ι K j))
          (HomotopyCategory.isColimitQuotientCoproductCofan A K)).some)
    preservesColimit_of_natIso _ (DerivedCategory.quotientCompQhIso A)
  preservesColimitsOfShape_of_discrete _
