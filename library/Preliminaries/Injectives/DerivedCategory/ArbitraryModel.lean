/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/DerivedCategory/ArbitraryModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.Injectives.GabrielPopescu
public import Preliminaries.Injectives.Spaltenstein.RightDerivedFunctor

/-!
# Derived functors for an arbitrary localization of complexes

Let `A` be an abelian category and `Q : C(A) ⥤ D(A)` any localization of the category of complexes
at the quasi-isomorphisms.

## Main definitions

* `DCAG.DerivedModel.homotopyLocalization`: the localization `K(A) ⥤ D(A)` of the homotopy category
  given by `Q`.
* `DCAG.DerivedModel.homotopyUnit`: the unit of a right derived functor, as a natural transformation
  of functors on the homotopy category.
* `DCAG.DerivedModel.derivedFunctorOfExact`: the functor of derived categories given by an exact
  functor.
* `DCAG.DerivedModel.adjunctionOfExact`: the adjunction between the functor given by an exact left
  adjoint and the right derived functor of the right adjoint.

## Main results

* `DCAG.DerivedModel.exists_isRightDerivedValueAt_homotopy`: K-injective complexes compute the right
  derived functor on the homotopy category.

## References

* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.DerivedModel

variable {A : Type*} {B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  [Category* B] [Abelian B] [HasDerivedCategory B]

section Factorization

variable (Q : CochainComplex A ℤ ⥤ DerivedCategory A)
  [Q.IsLocalization (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))]

/-- The functor `K(A) ⥤ D(A)` through which a localization `Q : C(A) ⥤ D(A)` of the category of
complexes at the quasi-isomorphisms factors. -/
def homotopyLocalization : HomotopyCategory A (ComplexShape.up ℤ) ⥤ DerivedCategory A :=
  DerivedCategory.Qh ⋙
    (Localization.uniq (DerivedCategory.Q (C := A)) Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor

/-- The functor `homotopyLocalization Q` is a localization of the homotopy category at the
quasi-isomorphisms. -/
instance homotopyLocalization_isLocalization :
    (homotopyLocalization Q).IsLocalization
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) :=
  Functor.IsLocalization.of_equivalence_target
    (DerivedCategory.Qh (C := A))
    (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    (homotopyLocalization Q)
    (Localization.uniq (DerivedCategory.Q (C := A)) Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)))
    (Iso.refl _)

/-- The composition of `C(A) ⥤ K(A)` and `homotopyLocalization Q` is isomorphic to `Q`. -/
def homotopyLocalizationQuotientIso :
    HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ homotopyLocalization Q ≅ Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DerivedCategory.quotientCompQhIso A)
      (Localization.uniq (DerivedCategory.Q (C := A)) Q
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor ≪≫
    Localization.compUniqFunctor (DerivedCategory.Q (C := A)) Q
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))

variable {E : Type*} [Category* E]

/-- The isomorphism `homotopyLocalizationQuotientIso Q` composed with a functor on the derived
category. -/
def homotopyLocalizationCompIso (R : DerivedCategory A ⥤ E) :
    HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ (homotopyLocalization Q ⋙ R) ≅ Q ⋙ R :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (homotopyLocalizationQuotientIso Q) R

end Factorization

section Unit

variable [CategoryWithHomology A] [CategoryWithHomology B]

/-- For an additive functor `F`, the functors `C(A) ⥤ D(B)` given by `F` through the homotopy
category and through the category of complexes are isomorphic. -/
def mapHomotopyCategoryCompQhIso (F : A ⥤ B) [F.Additive] :
    HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
        (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ≅
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (F.mapHomotopyCategoryFactors (ComplexShape.up ℤ))
      DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (DerivedCategory.quotientCompQhIso B)

variable (F : A ⥤ B) [F.Additive]
  (Q : CochainComplex B ℤ ⥤ DerivedCategory B)
  [Q.IsLocalization (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))]

/-- For an additive functor `F` and a localization `Q` of `C(B)`, the functors `C(A) ⥤ D(B)` given
by `F` and `Q` through the homotopy category and through the category of complexes are isomorphic.
-/
def mapHomotopyCategoryCompLocalizationIso :
    HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
        (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ homotopyLocalization Q) ≅
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (mapHomotopyCategoryCompQhIso F)
      (Localization.uniq (DerivedCategory.Q (C := B)) Q
        (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))).functor ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Localization.compUniqFunctor (DerivedCategory.Q (C := B)) Q
      (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)))

variable (QSource : CochainComplex A ℤ ⥤ DerivedCategory A)
  [QSource.IsLocalization (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))]
  (R : DerivedCategory A ⥤ DerivedCategory B)
  (α : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q ⟶ QSource ⋙ R)

/-- The unit `α : F ⋙ Q ⟶ QSource ⋙ R` of a right derived functor on complexes, as a natural
transformation of functors on the homotopy category. -/
def homotopyUnit :
    F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ homotopyLocalization Q ⟶
      homotopyLocalization QSource ⋙ R :=
  Quotient.natTransLift _
    ((mapHomotopyCategoryCompLocalizationIso F Q).hom ≫ α ≫
      (homotopyLocalizationCompIso QSource R).inv)

/-- At a complex, `homotopyUnit` is the composition of `α` with the comparison isomorphisms. -/
lemma homotopyUnit_app_quotient (K : CochainComplex A ℤ) :
    (homotopyUnit F Q QSource R α).app
        ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj K) =
      (mapHomotopyCategoryCompLocalizationIso F Q).hom.app K ≫ α.app K ≫
        (homotopyLocalizationCompIso QSource R).inv.app K := rfl

end Unit

section Pointwise

section Value

variable {H D E : Type*} [Category* H] [Category* D] [Category* E] (W : MorphismProperty H)
  [W.ContainsIdentities]

omit [W.ContainsIdentities] in
/-- Let `β : G ⟶ R` be a natural transformation such that `R` inverts `W`. If `K ⟶ T` is a terminal
object of the category of morphisms of `W` from `K` and `β` is an isomorphism at `T`, then `R(K)` is
the value of the right derived functor of `G` at `K`. -/
private lemma exists_isRightDerivedValueAt_of_isTerminal {G R : H ⥤ E} (β : G ⟶ R)
    (hR : W.IsInvertedBy R) {K : H} {T : W.Under ⊤ K} (hT : Limits.IsTerminal T)
    [IsIso (β.app T.right)] :
    ∃ (c : Cocone (MorphismProperty.Under.forget W ⊤ K ⋙ Under.forget K ⋙ G))
      (_ : G.IsRightDerivedValueAt W K c) (e : c.pt ≅ R.obj K),
      ∀ s : W.Under ⊤ K, c.ι.app s ≫ e.hom ≫ R.map s.hom = β.app s.right := by
  have := hR T.hom T.prop
  let e : G.obj T.right ≅ R.obj T.right := asIso (β.app T.right)
  refine ⟨_, Injectives.coconeOfTerminalUnder_isRightDerivedValueAt G W K T hT,
    e ≪≫ (asIso (R.map T.hom)).symm, fun s ↦ ?_⟩
  have := hR s.hom s.prop
  have h : R.map s.hom ≫ R.map (hT.from s).right = R.map T.hom := by
    rw [← R.map_comp, MorphismProperty.Under.w (hT.from s)]
  have h' : R.map (hT.from s).right ≫ inv (R.map T.hom) ≫ R.map s.hom = 𝟙 _ := by
    rw [← cancel_epi (R.map s.hom), reassoc_of% h, IsIso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  refine (congrArg (G.map (hT.from s).right ≫ ·) (Category.assoc _ _ _)).trans
    ((β.naturality_assoc (hT.from s).right _).trans ?_)
  exact (congrArg (β.app s.right ≫ ·) h').trans (Category.comp_id _)

/-- If `G` inverts `W` and factors as `Q ⋙ L`, then `L(Q(M))` is the value of the left derived
functor of `G` at `M`. -/
lemma exists_isLeftDerivedValueAt_of_isInvertedBy {Q : H ⥤ D} {L : D ⥤ E} {G : H ⥤ E}
    (hG : W.IsInvertedBy G) (α : Q ⋙ L ≅ G) (M : H) :
    ∃ (d : Cone (MorphismProperty.Over.forget W ⊤ M ⋙ Over.forget M ⋙ G))
      (_ : G.IsLeftDerivedValueAt W M d) (e : L.obj (Q.obj M) ≅ d.pt),
      ∀ t : W.Over ⊤ M, L.map (Q.map t.hom) ≫ e.hom ≫ d.π.app t = α.hom.app t.left := by
  refine ⟨_, Injectives.coneOfInvertedMorphisms_isLeftDerivedValueAt G W hG M, α.app M,
    fun t ↦ ?_⟩
  have := hG t.hom t.prop
  exact (α.hom.naturality_assoc t.hom (inv (G.map t.hom))).trans
    ((congrArg (α.hom.app t.left ≫ ·) (IsIso.hom_inv_id _)).trans (Category.comp_id _))

end Value

variable [CategoryWithHomology A] [CategoryWithHomology B] [IsGrothendieckAbelian A]
  (F : A ⥤ B) [F.Additive]
  (QSource : CochainComplex A ℤ ⥤ DerivedCategory A)
  [QSource.IsLocalization (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))]
  (QTarget : CochainComplex B ℤ ⥤ DerivedCategory B)
  [QTarget.IsLocalization (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))]
  (R : DerivedCategory A ⥤ DerivedCategory B)
  (α : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ QTarget ⟶ QSource ⋙ R)

variable [R.IsRightDerivedFunctor α (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))]

/-- The unit on the homotopy category is an isomorphism at every K-injective complex. -/
lemma isIso_homotopyUnit_app_quotient (I : CochainComplex A ℤ) [I.IsKInjective] :
    IsIso ((homotopyUnit F QTarget QSource R α).app
      ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) := by
  have hInv : Injectives.KInjectiveResolution.InvertsQuasiIsoOfIsKInjective
      (F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ QTarget) := by
    intro K L f hK hL hf
    exact Localization.inverts QTarget (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)) _
      ((HomologicalComplex.mem_quasiIso_iff _).2
        (Injectives.KInjectiveResolution.quasiIso_mapHomologicalComplex_map_of_isKInjective
          F f hK hL hf))
  have hα : IsIso (α.app I) :=
    Injectives.KInjectiveResolution.isIso_app_of_isKInjective QSource R α hInv I inferInstance
  rw [homotopyUnit_app_quotient]
  infer_instance

/-- For every object `K` of the homotopy category there is a cocone over the quasi-isomorphisms
from `K` that computes the right derived functor of `F` at `K`, and an isomorphism of its vertex
with `R(K)` compatible with `homotopyUnit`. -/
theorem exists_isRightDerivedValueAt_homotopy :
    ∀ K : HomotopyCategory A (ComplexShape.up ℤ),
    ∃ (c : Cocone (MorphismProperty.Under.forget
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ⊤ K ⋙
          Under.forget K ⋙ F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
            homotopyLocalization QTarget))
      (_ : (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        homotopyLocalization QTarget).IsRightDerivedValueAt
          (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) K c)
      (e : c.pt ≅ R.obj ((homotopyLocalization QSource).obj K)),
      ∀ s : (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).Under ⊤ K,
        c.ι.app s ≫ e.hom ≫ R.map ((homotopyLocalization QSource).map s.hom) =
          (homotopyUnit F QTarget QSource R α).app s.right := by
  intro K
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  let Qs := homotopyLocalization QSource
  let T : W.Under ⊤ _ := MorphismProperty.Under.mk ⊤ _
    ((HomotopyCategory.quotient_map_mem_quasiIso_iff
      ((Injectives.kInjectiveResolutionInclusion A).app K)).2
        ((HomologicalComplex.mem_quasiIso_iff _).2 inferInstance))
  let hT : Limits.IsTerminal T := Injectives.isTerminalUnderKInjective _ _ T.prop
  have : IsIso ((homotopyUnit F QTarget QSource R α).app T.right) :=
    isIso_homotopyUnit_app_quotient F QSource QTarget R α _
  exact exists_isRightDerivedValueAt_of_isTerminal W (homotopyUnit F QTarget QSource R α)
    (MorphismProperty.IsInvertedBy.of_comp _ _ (Localization.inverts Qs W) R)
    hT

end Pointwise

section Exact

variable [CategoryWithHomology A] [CategoryWithHomology B]
  (G : B ⥤ A) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (QSource : CochainComplex A ℤ ⥤ DerivedCategory A)
  [QSource.IsLocalization (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))]
  (QTarget : CochainComplex B ℤ ⥤ DerivedCategory B)
  [QTarget.IsLocalization (HomologicalComplex.quasiIso B (ComplexShape.up ℤ))]

/-- The functor `K(B) ⥤ D(A)` given by an exact functor and a localization of `C(A)` inverts the
quasi-isomorphisms. -/
lemma isInvertedBy_mapHomotopyCategory_comp_homotopyLocalization :
    (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)).IsInvertedBy
      (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ homotopyLocalization QSource) := by
  have hInv₀ : (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)).IsInvertedBy
      (DerivedCategory.Qh ⋙ G.mapDerivedCategory) :=
    MorphismProperty.IsInvertedBy.of_comp _ _
      (Localization.inverts DerivedCategory.Qh
        (HomotopyCategory.quasiIso B (ComplexShape.up ℤ))) G.mapDerivedCategory
  have hInv₁ : (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)).IsInvertedBy
      (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) := by
    rw [← MorphismProperty.IsInvertedBy.iff_of_iso _ G.mapDerivedCategoryFactorsh]
    exact hInv₀
  exact MorphismProperty.IsInvertedBy.of_comp _ _ hInv₁
    (Localization.uniq (DerivedCategory.Q (C := A)) QSource
      (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).functor

/-- The functor `D(B) ⥤ D(A)` given by an exact functor `B ⥤ A` and localizations of `C(A)` and
`C(B)`. -/
def derivedFunctorOfExact : DerivedCategory B ⥤ DerivedCategory A :=
  Localization.lift (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ homotopyLocalization QSource)
    (isInvertedBy_mapHomotopyCategory_comp_homotopyLocalization G QSource)
    (homotopyLocalization QTarget)

/-- The composition of the localization of `K(B)` and `derivedFunctorOfExact` is the functor given
by `G` and the localization of `K(A)`. -/
def derivedFunctorOfExactFac :
    homotopyLocalization QTarget ⋙ derivedFunctorOfExact G QSource QTarget ≅
      G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ homotopyLocalization QSource :=
  Localization.fac (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ homotopyLocalization QSource)
    (isInvertedBy_mapHomotopyCategory_comp_homotopyLocalization G QSource)
    (homotopyLocalization QTarget)

variable [IsGrothendieckAbelian A] {F : A ⥤ B} [F.Additive]
  (adj : G ⊣ F)
  (R : DerivedCategory A ⥤ DerivedCategory B)
  (α : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ QTarget ⟶ QSource ⋙ R)
  [R.IsRightDerivedFunctor α (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))]

/-- Let `G ⊣ F` be additive functors with `G` exact, and let `(R, α)` be the right derived functor
of `F` for localizations of the categories of complexes. Then the functor of derived categories
given by `G` is left adjoint to `R`. -/
def adjunctionOfExact : derivedFunctorOfExact G QSource QTarget ⊣ R := by
  let Qt := homotopyLocalization QTarget
  have hG := isInvertedBy_mapHomotopyCategory_comp_homotopyLocalization G QSource
  exact Classical.choose
    (CategoryTheory.Adjunction.exists_derived_of_isRightDerivedValueAt_of_isLeftDerivedValueAt
      (CategoryTheory.Adjunction.mapHomotopyCategoryAdjunction adj (ComplexShape.up ℤ)) _ _
      (homotopyLocalization QSource) Qt R (homotopyUnit F QTarget QSource R α)
      (derivedFunctorOfExact G QSource QTarget) (Localization.fac _ hG Qt).hom
      (exists_isRightDerivedValueAt_homotopy F QSource QTarget R α)
      (exists_isLeftDerivedValueAt_of_isInvertedBy _ hG (Localization.fac _ hG Qt)))

end Exact

end DCAG.DerivedModel
