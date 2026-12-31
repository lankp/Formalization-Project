/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/MayerVietoris/ExtSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.MayerVietorisTriangle
import Preliminaries.Tags.StacksAttribute

/-!
# The unbounded Mayer–Vietoris sequence of Ext groups

Let `X` be a ringed space that is the union of two open subspaces `U` and `V`, and let `E` and `F`
be objects of `D(𝒪_X)`. The Mayer–Vietoris sequence

`⋯ ⟶ Ext⁻¹(E|_{U∩V}, F|_{U∩V}) ⟶ Hom(E, F) ⟶ Hom(E|_U, F|_U) ⊕ Hom(E|_V, F|_V) ⟶
  Hom(E|_{U∩V}, F|_{U∩V}) ⟶ ⋯`

is exact in every integer degree ([Stacks, Tag 08BW]). It is `Hom(-, F⟦n⟧)` applied to the
distinguished triangle `j_! E|_{U∩V} ⟶ j_! E|_U ⊕ j_! E|_V ⟶ E ⟶` of extensions by zero.

## Main definitions

* `CategoryTheory.Pretriangulated.biprodTriangleShiftedHomδ`: the connecting homomorphism of the
  contravariant long exact sequence of a triangle whose middle term is a binary biproduct.
* `DCAG.ExtensionByZero.derivedRestriction`, `DCAG.ExtensionByZero.derivedExtensionRestriction`:
  `D(j^*)` and `D(j_!) ∘ D(j^*)` on unbounded derived categories.
* `DCAG.ExtensionByZero.extensionRestrictionExtEquiv`: the isomorphism
  `Ext^n_X(j_{U!}(E|_U), F) ≃ Ext^n_U(E|_U, F|_U)` of [Stacks, Tag 08BT].

## Main results

* `exact_shiftedHomRestriction_shiftedHomDifference`,
  `exact_shiftedHomDifference_biprodTriangleShiftedHomδ`,
  `exact_biprodTriangleShiftedHomδ_shiftedHomRestriction` in `CategoryTheory.Pretriangulated`: the
  contravariant long exact sequence of a triangle whose middle term is a binary biproduct.
* `DCAG.ExtensionByZero.exists_mayerVietoris_ext_longExactSequence`: the Mayer–Vietoris sequence.

## References

* [Stacks Project, Tag 08BW](https://stacks.math.columbia.edu/tag/08BW)
* [Stacks Project, Tag 08BU](https://stacks.math.columbia.edu/tag/08BU)
* [Stacks Project, Tag 08BT](https://stacks.math.columbia.edu/tag/08BT)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open ExtensionByZeroModules

universe u

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]

/-- Precomposition with `f : X ⟶ Y`, as a homomorphism of the groups of morphisms into a
shift of `F`: the map `Ext^n(Y, F) ⟶ Ext^n(X, F)` induced by `f`. -/
def shiftedHomPrecomp {X Y : C} (f : X ⟶ Y) (F : C) (n : ℤ) :
    (Y ⟶ F⟦n⟧) →+ (X ⟶ F⟦n⟧) :=
  AddMonoidHom.mk' (fun x ↦ f ≫ x) fun _ _ ↦ by simp

/-- `shiftedHomPrecomp f F n` sends `x` to `f ≫ x`. -/
@[simp]
lemma shiftedHomPrecomp_apply {X Y : C} (f : X ⟶ Y) (F : C) (n : ℤ) (x : Y ⟶ F⟦n⟧) :
    shiftedHomPrecomp f F n x = f ≫ x := rfl

/-- The group of morphisms out of a binary biproduct is the product of the groups of
morphisms out of the two summands. -/
def shiftedHomBiprodEquiv (A B Z : C) [HasBinaryBiproduct A B] :
    (A ⊞ B ⟶ Z) ≃+ ((A ⟶ Z) × (B ⟶ Z)) where
  toFun z := (biprod.inl ≫ z, biprod.inr ≫ z)
  invFun w := biprod.desc w.1 w.2
  left_inv _ := by apply biprod.hom_ext' <;> simp
  right_inv _ := by simp
  map_add' _ _ := by simp

/-- The pair of the two restrictions `Ext^n(Z, F) ⟶ Ext^n(A, F) × Ext^n(B, F)` along
`r : A ⟶ Z` and `s : B ⟶ Z`. -/
def shiftedHomRestriction {A B Z : C} (r : A ⟶ Z) (s : B ⟶ Z) (F : C) (n : ℤ) :
    (Z ⟶ F⟦n⟧) →+ ((A ⟶ F⟦n⟧) × (B ⟶ F⟦n⟧)) :=
  AddMonoidHom.mk' (fun x ↦ (r ≫ x, s ≫ x)) fun _ _ ↦ by simp

/-- `shiftedHomRestriction r s F n` sends `x` to the pair `(r ≫ x, s ≫ x)`. -/
@[simp]
lemma shiftedHomRestriction_apply {A B Z : C} (r : A ⟶ Z) (s : B ⟶ Z) (F : C) (n : ℤ)
    (x : Z ⟶ F⟦n⟧) : shiftedHomRestriction r s F n x = (r ≫ x, s ≫ x) := rfl

/-- The sum `Ext^n(A, F) × Ext^n(B, F) ⟶ Ext^n(Y, F)` of the maps induced by `p : Y ⟶ A` and
`q : Y ⟶ B`; it is the difference of the Mayer–Vietoris sequence when `q` carries a sign. -/
def shiftedHomDifference {A B Y : C} (p : Y ⟶ A) (q : Y ⟶ B) (F : C) (n : ℤ) :
    ((A ⟶ F⟦n⟧) × (B ⟶ F⟦n⟧)) →+ (Y ⟶ F⟦n⟧) :=
  AddMonoidHom.mk' (fun w ↦ p ≫ w.1 + q ≫ w.2) fun _ _ ↦ by
    simp only [Prod.fst_add, Prod.snd_add, Preadditive.comp_add]
    abel

/-- `shiftedHomDifference p q F n` sends a pair `w` to `p ≫ w.1 + q ≫ w.2`. -/
@[simp]
lemma shiftedHomDifference_apply {A B Y : C} (p : Y ⟶ A) (q : Y ⟶ B) (F : C) (n : ℤ)
    (w : (A ⟶ F⟦n⟧) × (B ⟶ F⟦n⟧)) :
    shiftedHomDifference p q F n w = p ≫ w.1 + q ≫ w.2 := rfl

private lemma shiftedHomRestriction_ladder {A B Z : C} [HasBinaryBiproduct A B]
    (r : A ⟶ Z) (s : B ⟶ Z) (F : C) (n : ℤ) :
    (shiftedHomPrecomp (biprod.desc r s) F n).comp (AddEquiv.refl (Z ⟶ F⟦n⟧)) =
      ((shiftedHomBiprodEquiv A B (F⟦n⟧)).symm : _ →+ _).comp (shiftedHomRestriction r s F n) := by
  refine AddMonoidHom.ext fun _ ↦ ?_
  apply biprod.hom_ext' <;> simp [shiftedHomRestriction, shiftedHomBiprodEquiv]

private lemma shiftedHomDifference_ladder {A B Y : C} [HasBinaryBiproduct A B]
    (p : Y ⟶ A) (q : Y ⟶ B) (F : C) (n : ℤ) :
    (shiftedHomPrecomp (biprod.lift p q) F n).comp
        ((shiftedHomBiprodEquiv A B (F⟦n⟧)).symm : _ →+ _) =
      (AddEquiv.refl (Y ⟶ F⟦n⟧) : _ →+ _).comp (shiftedHomDifference p q F n) := by
  refine AddMonoidHom.ext fun _ ↦ ?_
  simp [shiftedHomDifference, shiftedHomBiprodEquiv]

section

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- The connecting homomorphism `Ext^{n₀}(T.obj₁, F) ⟶ Ext^{n₁}(T.obj₃, F)` of the
contravariant long exact sequence of shifted morphism groups attached to a triangle `T`. -/
def triangleShiftedHomδ (T : Triangle C) (F : C) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    (T.obj₁ ⟶ F⟦n₀⟧) →+ (T.obj₃ ⟶ F⟦n₁⟧) :=
  ((preadditiveYoneda.obj F).homologySequenceδ
    ((triangleOpEquivalence C).functor.obj (op T)) n₀ n₁ h).hom

/-- The connecting homomorphism `Ext^{n₀}(Y, F) ⟶ Ext^{n₁}(Z, F)` of the contravariant
sequence attached to a triangle `Y ⟶ A ⊞ B ⟶ Z ⟶ Y⟦1⟧` whose middle term is a binary
biproduct and whose first two maps are a lift and a description. -/
def biprodTriangleShiftedHomδ {A B Y Z : C} [HasBinaryBiproduct A B]
    (p : Y ⟶ A) (q : Y ⟶ B) (r : A ⟶ Z) (s : B ⟶ Z) (d : Z ⟶ Y⟦(1 : ℤ)⟧)
    (F : C) (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) : (Y ⟶ F⟦n₀⟧) →+ (Z ⟶ F⟦n₁⟧) :=
  triangleShiftedHomδ (Triangle.mk (biprod.lift p q) (biprod.desc r s) d) F n₀ n₁ h

variable [HasZeroObject C] [Pretriangulated C]

section Hom

variable {A B Y Z : C} [HasBinaryBiproduct A B] (p : Y ⟶ A) (q : Y ⟶ B) (r : A ⟶ Z)
  (s : B ⟶ Z) (d : Z ⟶ Y⟦(1 : ℤ)⟧)
  (hT : Triangle.mk (biprod.lift p q) (biprod.desc r s) d ∈ distTriang C) (F : C)

include hT

/-- The contravariant long exact sequence of a distinguished triangle `Y ⟶ A ⊞ B ⟶ Z ⟶ Y⟦1⟧` is
exact at `Ext^n(A, F) × Ext^n(B, F)`. -/
lemma exact_shiftedHomRestriction_shiftedHomDifference (n : ℤ) :
    Function.Exact (shiftedHomRestriction r s F n) (shiftedHomDifference p q F n) := by
  have h := (preadditiveYoneda.obj F).homologySequence_exact₂
    ((triangleOpEquivalence C).functor.obj (op _)) (op_distinguished _ hT) n
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  exact Function.Exact.of_ladder_addEquiv_of_exact' (AddEquiv.refl _)
    (shiftedHomBiprodEquiv A B (F⟦n⟧)).symm (AddEquiv.refl _)
    (f₁₂ := shiftedHomRestriction r s F n) (f₂₃ := shiftedHomDifference p q F n)
    (shiftedHomRestriction_ladder r s F n) (shiftedHomDifference_ladder p q F n) h

/-- The contravariant long exact sequence of a distinguished triangle `Y ⟶ A ⊞ B ⟶ Z ⟶ Y⟦1⟧` is
exact at `Ext^n(Y, F)`. -/
lemma exact_shiftedHomDifference_biprodTriangleShiftedHomδ (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    Function.Exact (shiftedHomDifference p q F n₀)
      (biprodTriangleShiftedHomδ p q r s d F n₀ n₁ h) := by
  have hh := (preadditiveYoneda.obj F).homologySequence_exact₃
    ((triangleOpEquivalence C).functor.obj (op _)) (op_distinguished _ hT) n₀ n₁ h
  rw [ShortComplex.ab_exact_iff_function_exact] at hh
  exact Function.Exact.of_ladder_addEquiv_of_exact'
    (shiftedHomBiprodEquiv A B (F⟦n₀⟧)).symm (AddEquiv.refl _) (AddEquiv.refl _)
    (f₁₂ := shiftedHomDifference p q F n₀)
    (f₂₃ := biprodTriangleShiftedHomδ p q r s d F n₀ n₁ h)
    (shiftedHomDifference_ladder p q F n₀) rfl hh

/-- The contravariant long exact sequence of a distinguished triangle `Y ⟶ A ⊞ B ⟶ Z ⟶ Y⟦1⟧` is
exact at `Ext^n(Z, F)`. -/
lemma exact_biprodTriangleShiftedHomδ_shiftedHomRestriction (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    Function.Exact (biprodTriangleShiftedHomδ p q r s d F n₀ n₁ h)
      (shiftedHomRestriction r s F n₁) := by
  have hh := (preadditiveYoneda.obj F).homologySequence_exact₁
    ((triangleOpEquivalence C).functor.obj (op _)) (op_distinguished _ hT) n₀ n₁ h
  rw [ShortComplex.ab_exact_iff_function_exact] at hh
  exact Function.Exact.of_ladder_addEquiv_of_exact' (AddEquiv.refl _) (AddEquiv.refl _)
    (shiftedHomBiprodEquiv A B (F⟦n₁⟧)).symm
    (f₁₂ := biprodTriangleShiftedHomδ p q r s d F n₀ n₁ h)
    (f₂₃ := shiftedHomRestriction r s F n₁) rfl (shiftedHomRestriction_ladder r s F n₁) hh

end Hom

end

end CategoryTheory.Pretriangulated

namespace DCAG.ExtensionByZero

attribute [local instance] HasDerivedCategory.standard

/-- Postcomposition with an isomorphism, as an additive equivalence of morphism groups. -/
def postcompAddEquiv {C : Type*} [Category* C] [Preadditive C] {A B : C} (Z : C)
    (i : A ≅ B) : (Z ⟶ A) ≃+ (Z ⟶ B) where
  toFun f := f ≫ i.hom
  invFun g := g ≫ i.inv
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by simp

section Restriction

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)

/-- Restriction of unbounded derived modules to an open subspace, `D(j^*)`. -/
abbrev derivedRestriction : DerivedCategory (SheafOfModules.{u} O) ⥤
    DerivedCategory (SheafOfModules.{u} (resRing U O)) :=
  (jStar U O).mapDerivedCategory

/-- Extension by zero of the restriction to an open subspace, `D(j_!) ∘ D(j^*)`, on the
unbounded derived category. -/
abbrev derivedExtensionRestriction : DerivedCategory (SheafOfModules.{u} O) ⥤
    DerivedCategory (SheafOfModules.{u} O) :=
  derivedRestriction O U ⋙ (jShriek U O).mapDerivedCategory

/-- The isomorphism `Ext^n_X(j_{U!}(E|_U), F) ≃ Ext^n_U(E|_U, F|_U)` of the derived adjunction
`D(j_!) ⊣ D(j^*)` ([Stacks, Tag 08BT]). -/
def extensionRestrictionExtEquiv
    (E F : DerivedCategory (SheafOfModules.{u} O)) (n : ℤ) :
    ((derivedExtensionRestriction O U).obj E ⟶ F⟦n⟧) ≃+
      ((derivedRestriction O U).obj E ⟶ ((derivedRestriction O U).obj F)⟦n⟧) :=
  ((jShriekAdjunction U O).mapDerivedCategory.homAddEquiv
      ((derivedRestriction O U).obj E) (F⟦n⟧)).trans
    (postcompAddEquiv _ (((derivedRestriction O U).commShiftIso n).app F))

/-- The functor `D(j_!) ∘ D(j^*)` is induced by the degreewise functor `j_! j^*` on the homotopy
category. -/
def derivedExtensionRestrictionFactorsh :
    DerivedCategory.Qh ⋙ derivedExtensionRestriction O U ≅
      homotopyExtensionRestriction O U :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (jStar U O).mapDerivedCategoryFactorsh
      (jShriek U O).mapDerivedCategory ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ((jStar U O).mapHomotopyCategory (ComplexShape.up ℤ))
      (jShriek U O).mapDerivedCategoryFactorsh ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (jStar U O ⋙ jShriek U O))
        (ComplexShape.up ℤ)) DerivedCategory.Qh

/-- The functor `D(j_!) ∘ D(j^*)` is a right derived functor of the degreewise functor `j_! j^*`
on the homotopy category along the quasi-isomorphisms. -/
instance derivedExtensionRestriction_isRightDerivedFunctor :
    (derivedExtensionRestriction O U).IsRightDerivedFunctor
      (derivedExtensionRestrictionFactorsh O U).inv
      (HomotopyCategory.quasiIso (SheafOfModules.{u} O) (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ _ (derivedExtensionRestrictionFactorsh O U)

/-- The counit `D(j_!) D(j^*) ⟶ 𝟭` of the adjunction between extension by zero and restriction, for
`derivedExtensionRestriction`. -/
def derivedExtensionRestrictionCanonicalCounit :
    derivedExtensionRestriction O U ⟶ 𝟭 (DerivedCategory (SheafOfModules.{u} O)) :=
  derivedExtensionRestrictionCounit O U (derivedExtensionRestriction O U)
    (derivedExtensionRestrictionFactorsh O U).inv

end Restriction

/-- The adjunction isomorphisms `Hom(j_! E|_U, F⟦n⟧) ≃ Hom(E|_U, F|_U⟦n⟧)` for `U` and for `V`,
taken together. -/
private def extensionRestrictionExtPairEquiv {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U V : Opens X)
    (E F : DerivedCategory (SheafOfModules.{u} O)) (n : ℤ) :
    (((derivedExtensionRestriction O U).obj E ⟶ F⟦n⟧) ×
        ((derivedExtensionRestriction O V).obj E ⟶ F⟦n⟧)) ≃+
      (((derivedRestriction O U).obj E ⟶ ((derivedRestriction O U).obj F)⟦n⟧) ×
        ((derivedRestriction O V).obj E ⟶ ((derivedRestriction O V).obj F)⟦n⟧)) :=
  (extensionRestrictionExtEquiv O U E F n).prodCongr (extensionRestrictionExtEquiv O V E F n)

/-- The homomorphism `A' ⟶ B'` that corresponds to `f : A ⟶ B` under isomorphisms `A ≃ A'` and
`B ≃ B'`. -/
private def conjAddHom {A B A' B' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup A']
    [AddCommGroup B'] (a : A ≃+ A') (b : B ≃+ B') (f : A →+ B) : A' →+ B' :=
  (b : B →+ B').comp (f.comp (a.symm : A' →+ A))

private lemma exact_conjAddHom {A B C A' B' C' : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] (a : A ≃+ A')
    (b : B ≃+ B') (c : C ≃+ C') {f : A →+ B} {g : B →+ C} (h : Function.Exact f g) :
    Function.Exact (conjAddHom a b f) (conjAddHom b c g) :=
  Function.Exact.of_ladder_addEquiv_of_exact' a.symm b.symm c.symm
    (AddMonoidHom.ext fun _ ↦ by simp [conjAddHom])
    (AddMonoidHom.ext fun _ ↦ by simp [conjAddHom]) h

/-- The Mayer–Vietoris triangle `j_! E|_{U∩V} ⟶ j_! E|_U ⊕ j_! E|_V ⟶ E ⟶` at `E`, for
`derivedExtensionRestriction` ([Stacks, Tag 08BU]). -/
private lemma exists_mayerVietoris_triangle {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (E : DerivedCategory (SheafOfModules.{u} O)) :
    ∃ (a : (derivedExtensionRestriction O (U ⊓ V)).obj E ⟶ (derivedExtensionRestriction O U).obj E)
      (b : (derivedExtensionRestriction O (U ⊓ V)).obj E ⟶ (derivedExtensionRestriction O V).obj E)
      (d : E ⟶ ((derivedExtensionRestriction O (U ⊓ V)).obj E)⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.lift a b)
        (biprod.desc ((derivedExtensionRestrictionCanonicalCounit O U).app E)
          ((derivedExtensionRestrictionCanonicalCounit O V).app E)) d ∈ distTriang _ := by
  obtain ⟨iU, iV, δ, -, -, h⟩ := distinguished_extensionRestriction_triangle O U V hUV
    (derivedExtensionRestriction O U) (derivedExtensionRestriction O V)
    (derivedExtensionRestriction O (U ⊓ V))
    (derivedExtensionRestrictionFactorsh O U).inv (derivedExtensionRestrictionFactorsh O V).inv
    (derivedExtensionRestrictionFactorsh O (U ⊓ V)).inv
  exact ⟨iU.app E, iV.app E, δ.app E, h E⟩

/-- **The Mayer–Vietoris sequence of Ext groups.** Let `X` be a ringed space covered by two open
subspaces `U` and `V`, and let `E` and `F` be objects of `D(𝒪_X)`. There are homomorphisms such
that the sequence

`⋯ ⟶ Ext^{n-1}(E|_{U∩V}, F|_{U∩V}) ⟶ Ext^n(E, F) ⟶
  Ext^n(E|_U, F|_U) × Ext^n(E|_V, F|_V) ⟶ Ext^n(E|_{U∩V}, F|_{U∩V}) ⟶ ⋯`

is exact in every integer degree. -/
@[stacks 08BW "long exact sequence of the Ext groups on the two opens and their intersection"]
theorem exists_mayerVietoris_ext_longExactSequence {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U V : Opens X) (hUV : U ⊔ V = ⊤)
    (E F : DerivedCategory (SheafOfModules.{u} O)) :
    ∃ (restriction : ∀ n : ℤ, (E ⟶ F⟦n⟧) →+
          (((derivedRestriction O U).obj E ⟶ ((derivedRestriction O U).obj F)⟦n⟧) ×
            ((derivedRestriction O V).obj E ⟶ ((derivedRestriction O V).obj F)⟦n⟧)))
      (difference : ∀ n : ℤ,
        (((derivedRestriction O U).obj E ⟶ ((derivedRestriction O U).obj F)⟦n⟧) ×
            ((derivedRestriction O V).obj E ⟶ ((derivedRestriction O V).obj F)⟦n⟧)) →+
          ((derivedRestriction O (U ⊓ V)).obj E ⟶
            ((derivedRestriction O (U ⊓ V)).obj F)⟦n⟧))
      (boundary : ∀ n : ℤ,
        ((derivedRestriction O (U ⊓ V)).obj E ⟶
          ((derivedRestriction O (U ⊓ V)).obj F)⟦n⟧) →+ (E ⟶ F⟦n + 1⟧)),
      ∀ n : ℤ, Function.Exact (restriction n) (difference n) ∧
        Function.Exact (difference n) (boundary n) ∧
        Function.Exact (boundary n) (restriction (n + 1)) := by
  let e := extensionRestrictionExtPairEquiv O U V E F
  let g := extensionRestrictionExtEquiv O (U ⊓ V) E F
  -- `obtain` checks the statement again for each witness, which takes too long.
  exact (exists_mayerVietoris_triangle O U V hUV E).elim fun a h ↦ h.elim fun b h ↦ h.elim
    fun d hE ↦ ⟨fun n ↦ conjAddHom (AddEquiv.refl _) (e n) (shiftedHomRestriction _ _ F n),
    fun n ↦ conjAddHom (e n) (g n) (shiftedHomDifference a b F n),
    fun n ↦ conjAddHom (g n) (AddEquiv.refl _)
      (biprodTriangleShiftedHomδ a b _ _ d F n (n + 1) rfl),
    fun n ↦ ⟨
      exact_conjAddHom _ _ _ (exact_shiftedHomRestriction_shiftedHomDifference _ _ _ _ _ hE F n),
      exact_conjAddHom _ _ _
        (exact_shiftedHomDifference_biprodTriangleShiftedHomδ _ _ _ _ _ hE F n _ rfl),
      exact_conjAddHom _ _ _
        (exact_biprodTriangleShiftedHomδ_shiftedHomRestriction _ _ _ _ _ hE F n _ rfl)⟩⟩

end DCAG.ExtensionByZero

end
