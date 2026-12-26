/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Limits.DirectedColimitResolution
public import FourierMukai.ForStacks.CategoryTheory.Triangulated.VanishingHomotopyColimit
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import StacksFrontier.Algebra.Homology.DerivedCategory.IsIsoAppOfTermwiseColimit
public import StacksFrontier.Homology.DerivedCategory.IsZero

/-!
# Localizing subcategories of a derived category and directed colimits

Let `A` be a Grothendieck abelian category and `P` a triangulated subcategory of `D(A)` closed
under coproducts.  If `F` is a directed system of complexes that lie in `P`,
then the colimit of `F` lies in `P`.

## Main results

* `DerivedCategory.prop_Q_obj_colimit_of_isDirectedOrder`

## References

* [Nee92] A. Neeman, *The chromatic tower for `D(R)`*, Topology 31 (1992), Section 2.

## Tags

derived category, localizing subcategory, directed colimit
-/

public section

universe w w' v u

open CategoryTheory Limits Pretriangulated

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  [HasDerivedCategory.{w'} A] (P : ObjectProperty (DerivedCategory A)) [P.IsTriangulated]
  [P.IsClosedUnderIsomorphisms]

omit [IsGrothendieckAbelian.{w} A] in
/-- The shifts of a map that is zero on cohomology are zero on cohomology. -/
theorem homologyFunctor_map_shift_eq_zero {K L : DerivedCategory A} (f : K ⟶ L)
    (h : ∀ i, (homologyFunctor A i).map f = 0) (n i : ℤ) : (homologyFunctor A i).map (f⟦n⟧') = 0 :=
  (cancel_mono (((homologyFunctor A 0).shiftIso n i (n + i) rfl).hom.app L)).1
    ((((homologyFunctor A 0).shiftIso n i (n + i) rfl).hom.naturality f).trans
      ((congrArg _ (h (n + i))).trans (comp_zero.trans zero_comp.symm)))

/-- A homotopy colimit of a sequence whose maps vanish on `Hⁱ` has zero `Hⁱ`. -/
private theorem isZero_homology_of_isHomotopyColimit
    [HasColimitsOfShape (Discrete ℕ) (DerivedCategory A)] (F : ℕ ⥤ DerivedCategory A) (i : ℤ)
    (h : ∀ n, (homologyFunctor A i).map (F.map (homOfLE (Nat.le_succ n))) = 0)
    {K : DerivedCategory A} (p : ∐ F.obj ⟶ K) (q : K ⟶ (∐ F.obj)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (Sigma.desc fun n ↦ Sigma.ι F.obj n -
      F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1)) p q ∈ distTriang _) :
    IsZero ((homologyFunctor A i).obj K) := by
  have := Stacks.DerivedCategoryColimit.preservesColimitsOfShape_discrete_nat_homologyFunctor
    (B := A) i
  have := hasColimitsOfSizeShrink.{0, 0, w, w} A
  have : HasExactColimitsOfShape ℕ A :=
    HasExactColimitsOfShape.of_domain_equivalence A
      (ULiftHomULiftCategory.equiv.{w, w} ℕ).symm
  obtain ⟨e, -⟩ := exists_iso_colimit_of_isHomotopyColimit F (homologyFunctor A i) p q hT
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (colimit.hom_ext fun n ↦ ?_)) e.symm
  rw [← colimit.w (F ⋙ homologyFunctor A i) (homOfLE (Nat.le_succ n)), Functor.comp_map, h,
    zero_comp, zero_comp, zero_comp]

/-- Let `S` be a class of objects of `D(A)` such that every `X` in `S` has a map to an object of `S`
that is zero on cohomology and has its cone in `P`.  Then `S` is contained in `P`. -/
theorem le_of_forall_exists_homologyFunctor_map_eq_zero
    [P.IsClosedUnderColimitsOfShape (Discrete ℕ)] (S : ObjectProperty (DerivedCategory A))
    (hS : ∀ X, S X → ∃ (Y : DerivedCategory A) (f : X ⟶ Y), S Y ∧ P.trW f ∧
      ∀ i, (homologyFunctor A i).map f = 0) : S ≤ P := by
  intro X hX
  choose Y f hY hf h0 using fun X : S.FullSubcategory ↦ hS X.1 X.2
  let Z : ℕ → S.FullSubcategory := fun n ↦ (fun X ↦ ⟨Y X, hY X⟩)^[n] ⟨X, hX⟩
  have hZ (n : ℕ) : (Z (n + 1)).1 = Y (Z n) :=
    congrArg ObjectProperty.FullSubcategory.obj (Function.iterate_succ_apply' _ n _)
  let g (n : ℕ) : (Z n).1 ⟶ (Z (n + 1)).1 := f (Z n) ≫ (eqToIso (hZ n).symm).hom
  have hg0 (n : ℕ) (i : ℤ) : (homologyFunctor A i).map (g n) = 0 :=
    (Functor.map_comp _ _ _).trans ((congrArg (· ≫ _) (h0 _ i)).trans zero_comp)
  have hg (n : ℕ) : P.trW (g n) := P.trW.comp_mem _ _ (hf _) (P.trW.of_isIso _)
  let F : ℕ ⥤ DerivedCategory A := Functor.ofSequence g
  have hF (n : ℕ) : F.map (homOfLE (Nat.le_succ n)) = g n := Functor.ofSequence_map_homOfLE_succ g n
  have := Stacks.DerivedCategoryColimit.preservesColimitsOfShape_discrete_nat_Q (A := A)
  have := derivedCategory_hasCountableCoproducts A
    Stacks.DerivedCategoryColimit.hasExactCountableDirectSums
  have : HasColimitsOfShape (Discrete ℕ) (DerivedCategory A) := inferInstance
  obtain ⟨K, p, q, hT⟩ := distinguished_cocone_triangle
    (Sigma.desc fun n ↦ Sigma.ι F.obj n - F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι F.obj (n + 1))
  refine prop_of_isHomotopyColimit_of_isZero P F (fun n ↦ ?_) (K := K) ⟨p, q, hT⟩
    ((isZero_iff_forall_isZero_homology _).2 fun i ↦ ?_)
  · exact (hF n).symm ▸ hg n
  · exact isZero_homology_of_isHomotopyColimit F i (fun n ↦
      (congrArg (homologyFunctor A i).map (hF n)).trans (hg0 n i)) p q hT

section

variable [∀ J : Type w, P.IsClosedUnderColimitsOfShape (Discrete J)]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (Q (C := A))]
  {I : Type w} [Preorder I]

omit [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] in
/-- The coproduct of a family of complexes in `P` is in `P`. -/
theorem prop_Q_obj_sigma {J : Type w} (F : J → CochainComplex A ℤ) (hF : ∀ j, P (Q.obj (F j))) :
    P (Q.obj (∐ F)) :=
  P.prop_of_isColimit (isColimitOfPreserves Q (colimit.isColimit (Discrete.functor F)))
    fun j ↦ hF j.as

omit [HasDerivedCategory.{w'} A] [∀ J : Type w, PreservesColimitsOfShape (Discrete J)
  (Q (C := A))] in
/-- The short exact sequence `0 ⟶ K ⟶ (β ↦ ∐_{α ≤ β} F α) ⟶ F ⟶ 0` of functors. -/
theorem shortExact_initialSigma (F : I ⥤ CochainComplex A ℤ) :
    (ShortComplex.mk (kernel.ι (initialSigmaπ F)) (initialSigmaπ F)
      (kernel.condition _)).ShortExact where
  exact := ShortComplex.exact_kernel _
  mono_f := inferInstanceAs (Mono (kernel.ι _))
  epi_g :=
    have (β : I) : Epi ((initialSigmaπ F).app β) :=
      have := isSplitEpi_initialSigmaπ_app F β
      inferInstance
    NatTrans.epi_of_epi_app _

omit [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (Q (C := A))] in
/-- A map out of the colimit of a directed system of complexes is zero on cohomology if its
restrictions to the members of the system are zero. -/
theorem homologyFunctor_map_eq_zero_of_comp_eq_zero [IsDirectedOrder I] [Nonempty I]
    (F : I ⥤ CochainComplex A ℤ) {K : DerivedCategory A} (δ : Q.obj (colimit F) ⟶ K) (i : ℤ)
    (h : ∀ α, Q.map (colimit.ι F α) ≫ δ = 0) : (homologyFunctor A i).map δ = 0 := by
  have := Stacks.HomologyColimit.preservesColimitsOfShape_homologyFunctor (A := A) (J := I)
    (ComplexShape.up ℤ) i
  have : PreservesColimitsOfShape I (Q ⋙ homologyFunctor A i) :=
    preservesColimitsOfShape_of_natIso (homologyFunctorFactors A i).symm
  refine (isColimitOfPreserves (Q ⋙ homologyFunctor A i) (colimit.isColimit F)).hom_ext fun α ↦ ?_
  exact ((homologyFunctor A i).map_comp _ _).symm.trans
    ((congrArg _ (h α)).trans (((homologyFunctor A i).map_zero _ _).trans comp_zero.symm))

/-- The colimit `U` of a directed system of complexes in `P` has a map to `U'[1]` that is zero on
cohomology and has its cone in `P`, where `U'` is the colimit of a directed system of complexes in
`P`. -/
theorem exists_directedSystem [IsDirectedOrder I] [Nonempty I] (F : I ⥤ CochainComplex A ℤ)
    (hF : ∀ α, P (Q.obj (F.obj α))) :
    ∃ (F' : I ⥤ CochainComplex A ℤ) (δ : Q.obj (colimit F) ⟶ (Q.obj (colimit F'))⟦(1 : ℤ)⟧),
      (∀ α, P (Q.obj (F'.obj α))) ∧ P.trW δ ∧ ∀ i, (homologyFunctor A i).map δ = 0 := by
  have hS := shortExact_initialSigma F
  have hG (β : I) : P (Q.obj ((initialSigma F).obj β)) := prop_Q_obj_sigma P _ fun α ↦ hF α.1
  have hC := hS.map_of_exact colim
  have hT := triangleOfSES_distinguished hC
  refine ⟨kernel (initialSigmaπ F), triangleOfSESδ hC, fun β ↦ ?_, ?_, fun i ↦ ?_⟩
  · exact P.ext_of_isTriangulatedClosed₁ _ (triangleOfSES_distinguished
      (hS.map_of_exact ((evaluation _ _).obj β))) (hG β) (hF β)
  · refine (P.trW_iff' _).2 ⟨_, _, _, rot_of_distTriang _ hT, ?_⟩
    exact P.prop_of_iso (Q.mapIso ((colimit.isColimit _).coconePointUniqueUpToIso
      (initialSigmaCoconeIsColimit F))).symm (prop_Q_obj_sigma P _ hF)
  · exact homologyFunctor_map_eq_zero_of_comp_eq_zero F _ i fun α ↦ by
      have h : colimit.ι F α = (initialSigmaι F (le_refl α) ≫ colimit.ι (initialSigma F) α) ≫
          colimMap (initialSigmaπ F) := by simp
      rw [h, Q.map_comp, Category.assoc]
      exact (congrArg _ (comp_distTriang_mor_zero₂₃ _ hT)).trans comp_zero

/-- **Localizing subcategories are closed under directed colimits**: the colimit of a directed
system of complexes in `P` is in `P`, for a triangulated subcategory `P` of `D(A)` closed under
coproducts. -/
theorem prop_Q_obj_colimit_of_isDirectedOrder [IsDirectedOrder I]
    [Nonempty I] (F : I ⥤ CochainComplex A ℤ) (hF : ∀ α, P (Q.obj (F.obj α))) :
    P (Q.obj (colimit F)) := by
  have : P.IsClosedUnderColimitsOfShape (Discrete ℕ) :=
    .of_equivalence (Discrete.equivalence Equiv.ulift.{w})
  let S : ObjectProperty (DerivedCategory A) := fun X ↦ ∃ (F : I ⥤ CochainComplex A ℤ) (n : ℤ),
    (∀ α, P (Q.obj (F.obj α))) ∧ Nonempty (X ≅ (Q.obj (colimit F))⟦n⟧)
  refine le_of_forall_exists_homologyFunctor_map_eq_zero P S ?_ _
    ⟨F, 0, hF, ⟨((shiftFunctorZero _ ℤ).app _).symm⟩⟩
  rintro X ⟨F, n, hF, ⟨e⟩⟩
  obtain ⟨F', δ, hF', hδ, h0⟩ := exists_directedSystem P F hF
  refine ⟨_, e.hom ≫ δ⟦n⟧', ⟨F', 1 + n, hF', ⟨((shiftFunctorAdd _ 1 n).app _).symm⟩⟩,
    P.trW.comp_mem _ _ (P.trW.of_isIso _) (P.trW.shift hδ n),
    fun i ↦ ?_⟩
  rw [Functor.map_comp, homologyFunctor_map_shift_eq_zero δ h0, comp_zero]

end

end DerivedCategory
