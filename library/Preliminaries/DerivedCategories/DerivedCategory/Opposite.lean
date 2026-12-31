/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/Opposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

/-!
# The opposite of the derived category

Let `𝒜` be an abelian category. The equivalence of the opposite of the category of complexes of `𝒜`
with the category of complexes of `𝒜ᵒᵖ` (`CochainComplex.opEquivalence`), which turns the degree `i`
into `-i`, gives an equivalence `D(𝒜)ᵒᵖ ≌ D(𝒜ᵒᵖ)`.

## Main definitions

* `CochainComplex.homologyOpNatIso`: `Hᵐ(Kᵒᵖ) ≅ H⁻ᵐ(K)ᵒᵖ`.
* `DerivedCategory.derivedOpEquivalence`: the equivalence `D(𝒜)ᵒᵖ ≌ D(𝒜ᵒᵖ)`.
* `DerivedCategory.derivedHomologyOpNatIso`: `Hᵐ(Xᵒᵖ) ≅ H⁻ᵐ(X)ᵒᵖ` for `X` in `D(𝒜)`.

## Main results

* `CochainComplex.quasiIso_opEquivalence_functor_map_iff`: a morphism of complexes is a
  quasi-isomorphism if and only if the opposite morphism is.
* `DerivedCategory.isLE_derivedOpEquivalence_functor_obj_iff`: `Xᵒᵖ` lies in degrees `≤ -m` if and
  only if `X` lies in degrees `≥ m`.
* `CategoryTheory.Functor.isLeftKanExtension_op`: the opposite of a right Kan extension is a left
  Kan extension.
-/

@[expose] public section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits

namespace CochainComplex

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]

/-- A morphism of complexes is a quasi-isomorphism in degree `n` if and only if the opposite
morphism is one in degree `m = -n`. -/
lemma quasiIsoAt_opEquivalence_functor_map_iff {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (n m : ℤ) (hm : n + m = 0) :
    QuasiIsoAt ((CochainComplex.opEquivalence C).functor.map f.op) m ↔ QuasiIsoAt f n := by
  obtain rfl : n = -m := by lia
  rw [quasiIsoAt_iff' _ (m - 1) m (m + 1) (by simp) (by simp),
    quasiIsoAt_iff' f (-(m + 1)) (-m) (-(m - 1))
      (by grind [CochainComplex.prev]) (by grind [CochainComplex.next]),
    ← ShortComplex.quasiIso_opMap_iff ((HomologicalComplex.shortComplexFunctor' C
      (ComplexShape.up ℤ) (-(m + 1)) (-m) (-(m - 1))).map f)]
  exact ShortComplex.quasiIso_iff_of_arrow_mk_iso _ _ (Iso.refl _)

/-- A morphism of complexes is a quasi-isomorphism if and only if the opposite morphism is. -/
lemma quasiIso_opEquivalence_functor_map_iff {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    QuasiIso ((CochainComplex.opEquivalence C).functor.map f.op) ↔ QuasiIso f := by
  rw [quasiIso_iff, quasiIso_iff]
  exact ⟨fun h n ↦ (quasiIsoAt_opEquivalence_functor_map_iff f n (-n) (by lia)).1 (h (-n)),
    fun h m ↦ (quasiIsoAt_opEquivalence_functor_map_iff f (-m) m (by lia)).2 (h (-m))⟩

/-- The short complex around degree `m` of the opposite of a complex is the opposite of the one
around degree `-m` of the complex. -/
def shortComplexOpBridge (m : ℤ) :
    (CochainComplex.opEquivalence C).functor ⋙
        HomologicalComplex.shortComplexFunctor' Cᵒᵖ (ComplexShape.up ℤ) (m - 1) m (m + 1) ≅
      (HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ)
          (-(m + 1)) (-m) (-(m - 1))).op ⋙ ShortComplex.opFunctor C :=
  Iso.refl _

/-- The cohomology in degree `m` of the opposite of a complex is the opposite of the cohomology in
degree `-m` of the complex, naturally in the complex. -/
noncomputable def homologyOpNatIso (m : ℤ) :
    (CochainComplex.opEquivalence C).functor ⋙
        HomologicalComplex.homologyFunctor Cᵒᵖ (ComplexShape.up ℤ) m ≅
      (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (-m)).op :=
  Functor.isoWhiskerLeft (CochainComplex.opEquivalence C).functor
      (Functor.isoWhiskerRight
        (HomologicalComplex.natIsoSc' Cᵒᵖ (ComplexShape.up ℤ) (m - 1) m (m + 1)
          (by simp) (by simp)) (ShortComplex.homologyFunctor Cᵒᵖ)) ≪≫
    Functor.isoWhiskerRight (shortComplexOpBridge m) (ShortComplex.homologyFunctor Cᵒᵖ) ≪≫
    Functor.isoWhiskerLeft
      ((HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ)
        (-(m + 1)) (-m) (-(m - 1))).op) (ShortComplex.homologyFunctorOpNatIso C).symm ≪≫
    NatIso.op (Functor.isoWhiskerRight
      (HomologicalComplex.natIsoSc' C (ComplexShape.up ℤ) (-(m + 1)) (-m) (-(m - 1))
        (by simp; ring) (by simp; ring)) (ShortComplex.homologyFunctor C))

/-- The cohomology in degree `m` of a complex of `𝒞ᵒᵖ` is the opposite of the cohomology in degree
`-m` of the corresponding complex of `𝒞`. -/
noncomputable def homologyOpNatIso' (m : ℤ) :
    HomologicalComplex.homologyFunctor Cᵒᵖ (ComplexShape.up ℤ) m ≅
      (CochainComplex.opEquivalence C).inverse ⋙
        (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (-m)).op :=
  ((CochainComplex.opEquivalence C).invFunIdAssoc
      (HomologicalComplex.homologyFunctor Cᵒᵖ (ComplexShape.up ℤ) m)).symm ≪≫
    Functor.isoWhiskerLeft _ (homologyOpNatIso m)

/-- Let `L` be a localization functor of the category of complexes of `𝒞` with respect to `W`. Then
`Lᵒᵖ` gives a localization functor of the category of complexes of `𝒞ᵒᵖ` with respect to `W'`, if a
morphism belongs to `W` if and only if the opposite morphism belongs to `W'`. -/
private lemma isLocalization_inverse_comp_op {D : Type u₂} [Category.{v₂} D]
    (L : CochainComplex C ℤ ⥤ D) (W : MorphismProperty (CochainComplex C ℤ))
    (W' : MorphismProperty (CochainComplex Cᵒᵖ ℤ)) [L.IsLocalization W] [W'.RespectsIso]
    (h : ∀ {K L : CochainComplex C ℤ} (f : K ⟶ L),
      W' ((CochainComplex.opEquivalence C).functor.map f.op) ↔ W f) :
    ((CochainComplex.opEquivalence C).inverse ⋙ L.op).IsLocalization W' := by
  refine Functor.IsLocalization.of_equivalence_source L.op W.op _ _
    (CochainComplex.opEquivalence C) ?_ ?_ ?_
  · rintro ⟨K⟩ ⟨L⟩ f hf
    exact MorphismProperty.le_isoClosure _ _ ((h f.unop).2 hf)
  · rintro K L' g hg
    have hW : W ((CochainComplex.opEquivalence C).inverse.map g).unop := by
      rw [← h]
      have key : (CochainComplex.opEquivalence C).functor.map
          (((CochainComplex.opEquivalence C).inverse.map g).unop).op =
          (CochainComplex.opEquivalence C).counitIso.hom.app K ≫ g ≫
            (CochainComplex.opEquivalence C).counitIso.inv.app L' := by
        simp
      rw [key]
      exact (MorphismProperty.arrow_mk_iso_iff _
        (Arrow.isoMk ((CochainComplex.opEquivalence C).counitIso.app K)
          ((CochainComplex.opEquivalence C).counitIso.app L') (by simp))).2 hg
    have := Localization.inverts L W _ hW
    exact (inferInstance : IsIso (L.map ((CochainComplex.opEquivalence C).inverse.map g).unop).op)
  · exact (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (CochainComplex.opEquivalence C).unitIso.symm _ ≪≫
      Functor.leftUnitor _

end CochainComplex

namespace DerivedCategory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory C]

/-- The functor from complexes of `𝒜ᵒᵖ` to `D(𝒜)ᵒᵖ` given by the opposite of `Q`. -/
noncomputable def opQ : CochainComplex Cᵒᵖ ℤ ⥤ (DerivedCategory C)ᵒᵖ :=
  (CochainComplex.opEquivalence C).inverse ⋙ (DerivedCategory.Q (C := C)).op

/-- The functor `opQ` is a localization functor with respect to the quasi-isomorphisms. -/
lemma isLocalization_opQ :
    (opQ (C := C)).IsLocalization (HomologicalComplex.quasiIso Cᵒᵖ (ComplexShape.up ℤ)) :=
  CochainComplex.isLocalization_inverse_comp_op DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) _
    fun f ↦ CochainComplex.quasiIso_opEquivalence_functor_map_iff f

attribute [local instance] isLocalization_opQ

variable [HasDerivedCategory Cᵒᵖ]

/-- The equivalence `D(𝒜)ᵒᵖ ≌ D(𝒜ᵒᵖ)`. -/
noncomputable def derivedOpEquivalence :
    (DerivedCategory C)ᵒᵖ ≌ DerivedCategory Cᵒᵖ :=
  Localization.uniq opQ DerivedCategory.Q (HomologicalComplex.quasiIso Cᵒᵖ (ComplexShape.up ℤ))

/-- The equivalence `D(𝒜)ᵒᵖ ≌ D(𝒜ᵒᵖ)` carries `opQ` to `Q`. -/
noncomputable def opQCompDerivedOpEquivalenceFunctorIso :
    opQ ⋙ (derivedOpEquivalence (C := C)).functor ≅ DerivedCategory.Q :=
  Localization.compUniqFunctor _ _ _

/-- The functor `opQ` followed by the opposite of `H⁻ᵐ` is the opposite of `Q ⋙ H⁻ᵐ` on the
corresponding complexes of `𝒜`. -/
noncomputable def opQHomologyBridge (m : ℤ) :
    (CochainComplex.opEquivalence C).inverse ⋙
        (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor C (-m)).op ≅
      opQ ⋙ (DerivedCategory.homologyFunctor C (-m)).op :=
  Iso.refl _

/-- The cohomology in degree `m` of the object of `D(𝒜ᵒᵖ)` given by `X` in `D(𝒜)` is the opposite of
the cohomology of `X` in degree `-m`, naturally in `X`. -/
noncomputable def derivedHomologyOpNatIso (m : ℤ) :
    (derivedOpEquivalence (C := C)).functor ⋙ DerivedCategory.homologyFunctor Cᵒᵖ m ≅
      (DerivedCategory.homologyFunctor C (-m)).op :=
  Localization.liftNatIso (opQ (C := C))
    (HomologicalComplex.quasiIso Cᵒᵖ (ComplexShape.up ℤ))
    (opQ ⋙ ((derivedOpEquivalence (C := C)).functor ⋙ DerivedCategory.homologyFunctor Cᵒᵖ m))
    (opQ ⋙ (DerivedCategory.homologyFunctor C (-m)).op) _ _
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (opQCompDerivedOpEquivalenceFunctorIso (C := C))
        (DerivedCategory.homologyFunctor Cᵒᵖ m) ≪≫
      DerivedCategory.homologyFunctorFactors Cᵒᵖ m ≪≫
      CochainComplex.homologyOpNatIso' m ≪≫
      Functor.isoWhiskerLeft (CochainComplex.opEquivalence C).inverse
        (NatIso.op (DerivedCategory.homologyFunctorFactors C (-m))) ≪≫
      opQHomologyBridge m)

/-- The isomorphism `derivedHomologyOpNatIso` at an object, for degrees with `m + n = 0`. -/
noncomputable def derivedHomologyOpObjIso (m n : ℤ) (hmn : m + n = 0)
    (X : DerivedCategory C) :
    (DerivedCategory.homologyFunctor Cᵒᵖ m).obj
        ((derivedOpEquivalence (C := C)).functor.obj (Opposite.op X)) ≅
      Opposite.op ((DerivedCategory.homologyFunctor C n).obj X) := by
  obtain rfl : n = -m := by lia
  exact (derivedHomologyOpNatIso m).app (Opposite.op X)

/-- The object of `D(𝒜ᵒᵖ)` given by `X` in `D(𝒜)` lies in degrees `≤ -m` if and only if `X` lies in
degrees `≥ m`. -/
lemma isLE_derivedOpEquivalence_functor_obj_iff (X : DerivedCategory C) (m : ℤ) :
    ((derivedOpEquivalence (C := C)).functor.obj (Opposite.op X)).IsLE (-m) ↔ X.IsGE m := by
  rw [DerivedCategory.isLE_iff, DerivedCategory.isGE_iff]
  constructor
  · intro h i hi
    exact ((h (-i) (by lia)).of_iso (derivedHomologyOpObjIso (-i) i (by lia) X).symm).unop
  · intro h i hi
    exact ((h (-i) (by lia)).op).of_iso (derivedHomologyOpObjIso i (-i) (by lia) X)

end DerivedCategory

namespace CategoryTheory.Functor

section Op

variable {C : Type u₁} {D : Type u₂} {H : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} H]

/-- The natural transformation `F.op ⟶ L.op ⋙ LF.op` given by `α : L ⋙ LF ⟶ F`. -/
def opCounit {L : C ⥤ D} {F : C ⥤ H} (LF : D ⥤ H) (α : L ⋙ LF ⟶ F) :
    F.op ⟶ L.op ⋙ LF.op := NatTrans.op α

/-- The components of `opCounit`. -/
lemma opCounit_app {L : C ⥤ D} {F : C ⥤ H} (LF : D ⥤ H) (α : L ⋙ LF ⟶ F) (X : Cᵒᵖ) :
    (opCounit LF α).app X = (α.app X.unop).op := rfl

attribute [local simp] opCounit_app

/-- The natural transformation `L ⋙ G.unop ⟶ F` given by `β : F.op ⟶ L.op ⋙ G`. -/
def unopUnit {L : C ⥤ D} {F : C ⥤ H} (G : Dᵒᵖ ⥤ Hᵒᵖ) (β : F.op ⟶ L.op ⋙ G) :
    L ⋙ G.unop ⟶ F :=
  NatTrans.removeOp (β ≫ whiskerLeft L.op G.unopOpIso.inv)

/-- If `LF` is a right Kan extension of `F` along `L`, then `LF.op` is a left Kan extension of
`F.op` along `L.op`. -/
lemma isLeftKanExtension_op {L : C ⥤ D} {F : C ⥤ H} (LF : D ⥤ H) (α : L ⋙ LF ⟶ F)
    [LF.IsRightKanExtension α] : LF.op.IsLeftKanExtension (opCounit LF α) where
  nonempty_isUniversal := ⟨IsInitial.ofUniqueHom
    (fun e ↦ StructuredArrow.homMk
      (NatTrans.op (LF.liftOfIsRightKanExtension α e.right.unop (unopUnit e.right e.hom)) ≫
        e.right.unopOpIso.hom) (by
        ext X
        have h := LF.liftOfIsRightKanExtension_fac_app α e.right.unop
          (unopUnit e.right e.hom) X.unop
        dsimp [unopUnit] at h ⊢
        simp only [unopOpIso_hom_app, unopOpIso_inv_app, Category.id_comp,
          unop_id] at h ⊢
        exact h))
    (fun e m ↦ by
      ext1
      have hm := StructuredArrow.w m
      have key : NatTrans.removeOp (m.right ≫ e.right.unopOpIso.inv) =
          LF.liftOfIsRightKanExtension α e.right.unop (unopUnit e.right e.hom) := by
        refine LF.hom_ext_of_isRightKanExtension α _ _ ?_
        rw [LF.liftOfIsRightKanExtension_fac α _ _]
        ext x
        have h2 := NatTrans.congr_app hm (Opposite.op x)
        dsimp [unopUnit] at h2 ⊢
        simp only [unopOpIso_inv_app, unop_id, Category.id_comp] at h2 ⊢
        rw [← h2]
        exact rfl
      ext X
      have h3 := NatTrans.congr_app key X.unop
      dsimp at h3 ⊢
      simp only [unopOpIso_inv_app, unopOpIso_hom_app, unop_id, Category.id_comp] at h3 ⊢
      rw [← h3])⟩

end Op

end CategoryTheory.Functor

end
