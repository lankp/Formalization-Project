/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Products.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Preliminaries.Categories.Localization.DiscreteDiagrams
public import Preliminaries.MoreOnAlgebra.HomologyColimit

/-!
# Products in the derived category

Let `A` be an abelian category in which products indexed by `I` exist and are exact.  Then the
derived category `D(A)` has products indexed by `I`, they are computed by the products of complexes,
and `Hᵖ(∏ Kᵢ) = ∏ Hᵖ(Kᵢ)`.

The set `I` is arbitrary; the source has countable products.

## Main results

* `DerivedCategory.hasProductsOfShape`: `D(A)` has products.
* `DerivedCategory.preservesLimitsOfShape_discrete_Q`,
  `DerivedCategory.nonempty_isLimit_productFan`: a product of complexes is a product in `D(A)`.
* `DerivedCategory.isIso_piComparison_homologyFunctor`: the cohomology of a product.

## References

* [Stacks Project, Tag 07KC](https://stacks.math.columbia.edu/tag/07KC)
-/

@[expose] public section

open CategoryTheory Limits

variable {I : Type*}

/-- A functor preserves products indexed by `I` if the comparison maps `F(∏ Xᵢ) ⟶ ∏ F(Xᵢ)` are
isomorphisms. -/
theorem CategoryTheory.Limits.preservesLimitsOfShape_discrete_of_isIso_piComparison {C D : Type*}
    [Category* C] [Category* D] (F : C ⥤ D) [HasProductsOfShape I C] [HasProductsOfShape I D]
    (h : ∀ X : I → C, IsIso (piComparison F X)) : PreservesLimitsOfShape (Discrete I) F :=
  have (X : I → C) : PreservesLimit (Discrete.functor X) F :=
    have := h X
    PreservesProduct.of_iso_comparison F X
  preservesLimitsOfShape_of_discrete F

/-- Let `F : C ⥤ D` be essentially surjective.  If `F` and `F ⋙ G` preserve products indexed by `I`,
then so does `G`. -/
theorem CategoryTheory.Limits.preservesLimitsOfShape_discrete_of_essSurj_comp {C D E : Type*}
    [Category* C] [Category* D] [Category* E] (F : C ⥤ D) (G : D ⥤ E) (I : Type*)
    [HasProductsOfShape I C] [F.EssSurj] [PreservesLimitsOfShape (Discrete I) F]
    [PreservesLimitsOfShape (Discrete I) (F ⋙ G)] :
    PreservesLimitsOfShape (Discrete I) G where
  preservesLimit {K} := by
    let L : Discrete I ⥤ C := Discrete.functor fun i ↦ F.objPreimage (K.obj ⟨i⟩)
    have : PreservesLimit (L ⋙ F) G := preservesLimit_of_preserves_limit_cone
      (isLimitOfPreserves F (limit.isLimit L)) (isLimitOfPreserves (F ⋙ G) (limit.isLimit L))
    exact preservesLimit_of_iso_diagram G
      (Discrete.natIso fun i ↦ F.objObjPreimageIso (K.obj i) : L ⋙ F ≅ K)

variable {A : Type*} [Category* A] [Abelian A]

section Homology

variable {J : Type*} [Category* J] [HasLimitsOfShape J A] [HasExactLimitsOfShape J A]

/-- The homology of short complexes commutes with limits of shape `J` if these are exact. -/
theorem CategoryTheory.ShortComplex.preservesLimitsOfShape_homologyFunctor :
    PreservesLimitsOfShape J (ShortComplex.homologyFunctor A) where
  preservesLimit {E} := by
    refine preservesLimit_of_preserves_limit_cone (ShortComplex.isLimitLimitCone E) ?_
    set T := (ShortComplex.FunctorEquivalence.inverse J A).obj E
    refine IsLimit.ofIsoLimit
      ((IsLimit.postcomposeHomEquiv (DCAG.HomologyColimit.compHomologyFunctorIso E).symm
        (limit.cone T.homology)).symm (limit.isLimit _))
      (Cone.ext (T.mapHomologyIso (lim : (J ⥤ A) ⥤ A)).symm fun j ↦ ?_)
    let π : (lim : (J ⥤ A) ⥤ A) ⟶ (evaluation J A).obj j :=
      { app X := limit.π X j
        naturality X Y f := by simp }
    change π.app T.homology ≫ (T.mapHomologyIso ((evaluation J A).obj j)).inv =
      (T.mapHomologyIso (lim : (J ⥤ A) ⥤ A)).inv ≫ ShortComplex.homologyMap (T.mapNatTrans π)
    simp [NatTrans.app_homology π T]

/-- The cohomology of cochain complexes commutes with limits of shape `J` if these are exact. -/
theorem CochainComplex.preservesLimitsOfShape_homologyFunctor (n : ℤ) :
    PreservesLimitsOfShape J (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n) := by
  have : PreservesLimitsOfShape J
      (HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) n) :=
    ⟨fun {_} ↦ ⟨fun hs ↦
      have h k := isLimitOfPreserves (HomologicalComplex.eval A (ComplexShape.up ℤ) k) hs
      ⟨ShortComplex.isLimitOfIsLimitπ _ (h _) (h _) (h _)⟩⟩⟩
  have := CategoryTheory.ShortComplex.preservesLimitsOfShape_homologyFunctor (A := A) (J := J)
  exact preservesLimitsOfShape_of_natIso
    (HomologicalComplex.homologyFunctorIso A (ComplexShape.up ℤ) n).symm

end Homology

section HomotopyCategory

variable [HasProductsOfShape I A]

/-- In degree `n`, the product of complexes `∏ Kᵢ` with its projections is a product in `A`. -/
noncomputable def CochainComplex.isLimitProductEval (K : I → CochainComplex A ℤ) (n : ℤ) :
    IsLimit (Fan.mk ((∏ᶜ K).X n) fun i ↦ (Pi.π K i).f n) :=
  isLimitFanMkObjOfIsLimit (HomologicalComplex.eval A (ComplexShape.up ℤ) n) _ _
    (productIsProduct K)

/-- Two morphisms into a product of complexes are homotopic if their components are. -/
noncomputable def CochainComplex.homotopyPiOfComponents {M : CochainComplex A ℤ}
    {K : I → CochainComplex A ℤ} {f g : M ⟶ ∏ᶜ K}
    (H : ∀ i, Homotopy (f ≫ Pi.π K i) (g ≫ Pi.π K i)) :
    Homotopy f g where
  hom p q := Fan.IsLimit.lift (CochainComplex.isLimitProductEval K q) fun i ↦ (H i).hom p q
  zero p q hpq := Fan.IsLimit.hom_ext (CochainComplex.isLimitProductEval K q) _ _ fun i ↦
    (Fan.IsLimit.fac (CochainComplex.isLimitProductEval K q) _ i).trans
      (((H i).zero p q hpq).trans zero_comp.symm)
  comm n := Fan.IsLimit.hom_ext (CochainComplex.isLimitProductEval K n) _ _ fun i ↦ by
    have h (p q : ℤ) : Fan.IsLimit.lift (CochainComplex.isLimitProductEval K q)
        (fun i ↦ (H i).hom p q) ≫ (Pi.π K i).f q = (H i).hom p q :=
      Fan.IsLimit.fac (CochainComplex.isLimitProductEval K q) _ i
    have := (H i).comm n
    simp only [HomologicalComplex.comp_f] at this
    simp only [Fan.mk_pt, Fan.proj, Fan.mk_π_app, Preadditive.add_comp, ← dNext_comp_right,
      ← prevD_comp_right, h, this]

/-- The product of complexes is a product in the homotopy category. -/
noncomputable def HomotopyCategory.isLimitQuotientProductFan (K : I → CochainComplex A ℤ) :
    IsLimit (Fan.mk ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj (∏ᶜ K))
      fun i ↦ (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map (Pi.π K i)) :=
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  have h (s : Fan fun i ↦ q.obj (K i)) (i : I) : q.map (Pi.lift fun i ↦
      q.preimage (X := s.pt.as) (s.proj i)) ≫ q.map (Pi.π K i) = s.proj i :=
    (q.map_comp _ _).symm.trans ((congrArg q.map (Pi.lift_comp_π _ _)).trans
      (q.map_preimage (X := s.pt.as) _))
  Fan.IsLimit.mk _ (fun s ↦ q.map (Pi.lift fun i ↦ q.preimage (X := s.pt.as) (s.proj i))) h
    fun s m hm ↦ by
      obtain ⟨m, rfl⟩ := q.map_surjective (X := s.pt.as) m
      refine HomotopyCategory.eq_of_homotopy _ _ (CochainComplex.homotopyPiOfComponents fun i ↦
        HomotopyCategory.homotopyOfEq _ _ ?_)
      rw [Functor.map_comp, Functor.map_comp]
      exact (hm i).trans (h s i).symm

/-- The functor from complexes to the homotopy category preserves products. -/
instance HomotopyCategory.preservesLimitsOfShape_discrete_quotient :
    PreservesLimitsOfShape (Discrete I) (HomotopyCategory.quotient A (ComplexShape.up ℤ)) :=
  have (K : I → CochainComplex A ℤ) :
      PreservesLimit (Discrete.functor K) (HomotopyCategory.quotient A (ComplexShape.up ℤ)) :=
    preservesLimit_of_preserves_limit_cone (productIsProduct K)
      ((isLimitMapConeFanMkEquiv _ K (Pi.π K)).symm (HomotopyCategory.isLimitQuotientProductFan K))
  preservesLimitsOfShape_of_discrete _

/-- The homotopy category has products if `A` has. -/
instance HomotopyCategory.hasProductsOfShape :
    HasProductsOfShape I (HomotopyCategory A (ComplexShape.up ℤ)) where
  has_limit F :=
    have : HasLimit (Discrete.functor fun i ↦ F.obj ⟨i⟩) :=
      ⟨⟨_, HomotopyCategory.isLimitQuotientProductFan fun i ↦ (F.obj ⟨i⟩).as⟩⟩
    hasLimit_of_iso (F := Discrete.functor fun i ↦ F.obj ⟨i⟩) Discrete.natIsoFunctor.symm

end HomotopyCategory

section DerivedCategory

variable [HasProductsOfShape I A] [HasExactLimitsOfShape (Discrete I) A]

/-- The cohomology of objects of the homotopy category commutes with products. -/
theorem HomotopyCategory.preservesLimitsOfShape_discrete_homologyFunctor (n : ℤ) :
    PreservesLimitsOfShape (Discrete I)
      (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n) :=
  have := CochainComplex.preservesLimitsOfShape_homologyFunctor (A := A) (J := Discrete I) n
  have : PreservesLimitsOfShape (Discrete I) (HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n) :=
    preservesLimitsOfShape_of_natIso
      (HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) n).symm
  preservesLimitsOfShape_discrete_of_essSurj_comp (HomotopyCategory.quotient A _) _ I

/-- A product of quasi-isomorphisms in the homotopy category is a quasi-isomorphism. -/
theorem HomotopyCategory.quasiIso_isStableUnderProductsOfShape :
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).IsStableUnderProductsOfShape I := by
  refine .mk _ _ fun X Y _ _ f hf ↦ (HomotopyCategory.mem_quasiIso_iff _).2 fun n ↦ ?_
  have := HomotopyCategory.preservesLimitsOfShape_discrete_homologyFunctor (A := A) (I := I) n
  set H := HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n
  have (i : I) : IsIso (H.map (f i)) := (HomotopyCategory.mem_quasiIso_iff _).1 (hf i) n
  have h : H.map (Limits.Pi.map f) ≫ piComparison H Y =
      piComparison H X ≫ Limits.Pi.map fun i ↦ H.map (f i) := by
    ext i
    rw [Category.assoc, piComparison_comp_π, ← H.map_comp, Pi.map_π, H.map_comp, Category.assoc,
      Pi.map_π, piComparison_comp_π_assoc]
  exact IsIso.of_isIso_fac_right h

variable [HasDerivedCategory A]

/-- The localization functor `K(A) ⥤ D(A)` preserves products. -/
theorem DerivedCategory.preservesLimitsOfShape_discrete_Qh :
    PreservesLimitsOfShape (Discrete I) (DerivedCategory.Qh (C := A)) :=
  have := HomotopyCategory.quasiIso_isStableUnderProductsOfShape (A := A) (I := I)
  Localization.preservesProductsOfShape_of_hasLeftCalculusOfFractions DerivedCategory.Qh
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) I

/-- The localization functor from complexes to `D(A)` preserves products. -/
theorem DerivedCategory.preservesLimitsOfShape_discrete_Q :
    PreservesLimitsOfShape (Discrete I) (DerivedCategory.Q (C := A)) :=
  have := DerivedCategory.preservesLimitsOfShape_discrete_Qh (A := A) (I := I)
  preservesLimitsOfShape_of_natIso (DerivedCategory.quotientCompQhIso A)

/-- The derived category of an abelian category with exact products indexed by `I` has products
indexed by `I`. -/
@[stacks 07KC "(1)"]
theorem DerivedCategory.hasProductsOfShape : HasProductsOfShape I (DerivedCategory A) where
  has_limit X :=
    have := DerivedCategory.preservesLimitsOfShape_discrete_Q (A := A) (I := I)
    let K : Discrete I ⥤ CochainComplex A ℤ :=
      Discrete.functor fun i ↦ DerivedCategory.Q.objPreimage (X.obj ⟨i⟩)
    have : HasLimit (K ⋙ DerivedCategory.Q) :=
      ⟨⟨_, isLimitOfPreserves DerivedCategory.Q (limit.isLimit K)⟩⟩
    hasLimit_of_iso (Discrete.natIso fun i ↦ DerivedCategory.Q.objObjPreimageIso (X.obj i) :
      K ⋙ DerivedCategory.Q ≅ X)

universe u v in
/-- The derived category of an abelian category with exact countable products has products of
sequences.  Its universe parameters are those of `A`. -/
theorem DerivedCategory.hasProductsOfShape_nat {A : Type u} [Category.{v, u} A] [Abelian A]
    [HasDerivedCategory A] [HasProductsOfShape ℕ A] [HasExactLimitsOfShape (Discrete ℕ) A] :
    HasProductsOfShape ℕ (DerivedCategory A) :=
  DerivedCategory.hasProductsOfShape

omit [HasExactLimitsOfShape (Discrete I) A] in
/-- The product of the complexes `Kᵢ` with its projections, in the derived category. -/
noncomputable def DerivedCategory.productFan (K : I → CochainComplex A ℤ) :
    Fan fun i ↦ DerivedCategory.Q.obj (K i) :=
  Fan.mk (DerivedCategory.Q.obj (∏ᶜ K)) fun i ↦ DerivedCategory.Q.map (Pi.π K i)

/-- The product of the complexes `Kᵢ` is their product in the derived category. -/
@[stacks 07KC "(2)"]
theorem DerivedCategory.nonempty_isLimit_productFan (K : I → CochainComplex A ℤ) :
    Nonempty (IsLimit (DerivedCategory.productFan K)) :=
  have := DerivedCategory.preservesLimitsOfShape_discrete_Q (A := A) (I := I)
  ⟨isLimitFanMkObjOfIsLimit DerivedCategory.Q _ _ (productIsProduct K)⟩

/-- The canonical morphism `Hᵖ(∏ Xᵢ) ⟶ ∏ Hᵖ(Xᵢ)` is an isomorphism, for objects `Xᵢ` of the derived
category. -/
@[stacks 07KC "(3)"]
theorem DerivedCategory.isIso_piComparison_homologyFunctor
    [HasProductsOfShape I (DerivedCategory A)] (X : I → DerivedCategory A) (p : ℤ) :
    IsIso (piComparison (DerivedCategory.homologyFunctor A p) X) := by
  have := DerivedCategory.preservesLimitsOfShape_discrete_Q (A := A) (I := I)
  have := CochainComplex.preservesLimitsOfShape_homologyFunctor (A := A) (J := Discrete I) p
  have : PreservesLimitsOfShape (Discrete I)
      (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor A p) :=
    preservesLimitsOfShape_of_natIso (DerivedCategory.homologyFunctorFactors A p).symm
  have := preservesLimitsOfShape_discrete_of_essSurj_comp DerivedCategory.Q
    (DerivedCategory.homologyFunctor A p) I
  infer_instance

end DerivedCategory
