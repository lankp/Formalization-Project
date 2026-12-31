/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/ConstantOnIntegral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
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
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.SheavesOnSpaces.Sheaf.Constant
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient

/-!
# Meromorphic functions on an integral scheme

## Main results

* `AlgebraicGeometry.nonempty_totalQuotientSheafIsoConstant`,
  `AlgebraicGeometry.totalQuotientSheafIsoConstant`: the sheaf of meromorphic functions on an
  integral scheme is the constant sheaf on the function field. A regular function is mapped to its
  germ at the generic point.

## References

* [Stacks Project, Tag 01X5](https://stacks.math.columbia.edu/tag/01X5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped nonZeroDivisors

universe u

namespace AlgebraicGeometry

/-! ### The total quotient presheaf of an integral scheme -/

/-- The denominators of the total quotient presheaf on an open set: the sections whose germ at
every point of that open set is a nonzerodivisor. -/
private noncomputable abbrev totalQuotientDenominators (X : Scheme.{u})
    (U : X.Opens) : Submonoid Γ(X, U) :=
  (X.presheaf.submonoidPresheafOfStalk
    (fun x ↦ (X.presheaf.stalk x)⁰)).obj (Opposite.op U)

/-- A nonempty open subset of an irreducible scheme contains the generic point. -/
private lemma genericPoint_mem_of_nonempty (X : Scheme.{u}) [IsIntegral X] (U : X.Opens)
    [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

/-- The germs at the generic point of the denominators are units in the function field. -/
private lemma isUnit_germToFunctionField_denominator (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) [Nonempty U] (y : totalQuotientDenominators X U) :
    IsUnit ((X.germToFunctionField U).hom y) :=
  isUnit_iff_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp
    ((Submonoid.mem_iInf.mp y.2) ⟨genericPoint X, genericPoint_mem_of_nonempty X U⟩))

private lemma totalQuotientDenominators_eq_nonZeroDivisors (X : Scheme.{u})
    [IsIntegral X] (U : X.Opens) [Nonempty U] :
    totalQuotientDenominators X U = nonZeroDivisors Γ(X, U) := by
  classical
  ext s
  change s ∈ (X.presheaf.submonoidPresheafOfStalk
    (fun x ↦ (X.presheaf.stalk x)⁰)).obj (Opposite.op U) ↔
      s ∈ nonZeroDivisors Γ(X, U)
  simp only [TopCat.Presheaf.submonoidPresheafOfStalk_obj,
    Submonoid.mem_iInf, Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  constructor
  · intro hs hzero
    exact hs ⟨genericPoint X, genericPoint_mem_of_nonempty X U⟩ (by simp [hzero])
  · intro hs x
    exact fun hx ↦ hs (AlgebraicGeometry.germ_injective_of_isIntegral X x.1 x.2
      (by simpa using hx))

private noncomputable def totalQuotientOpenFunctionFieldEquiv (X : Scheme.{u})
    [IsIntegral X] (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    Localization (totalQuotientDenominators X U) ≃ₐ[Γ(X, U)] X.functionField := by
  let M := totalQuotientDenominators X U
  have hM : M = nonZeroDivisors Γ(X, U) := totalQuotientDenominators_eq_nonZeroDivisors X U
  letI : Algebra Γ(X, U) (Localization M) := inferInstance
  letI : IsLocalization M (Localization M) := inferInstance
  letI : Algebra Γ(X, U) X.functionField := (X.germToFunctionField U).hom.toAlgebra
  have hK : IsLocalization M X.functionField := by
    rw [hM]
    exact AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X U hU
  letI : IsLocalization M X.functionField := hK
  exact IsLocalization.algEquiv M (Localization M) X.functionField

private noncomputable def totalQuotientOpenToFunctionFieldRingHom (X : Scheme.{u})
    [IsIntegral X] (U : X.Opens) [Nonempty U] :
    Localization (totalQuotientDenominators X U) →+* X.functionField := by
  let M := totalQuotientDenominators X U
  letI : Algebra Γ(X, U) (Localization M) := inferInstance
  letI : IsLocalization M (Localization M) := inferInstance
  letI : Algebra Γ(X, U) X.functionField := (X.germToFunctionField U).hom.toAlgebra
  let g : Γ(X, U) →+* X.functionField := (X.germToFunctionField U).hom
  have hg : ∀ y : M, IsUnit (g y) := isUnit_germToFunctionField_denominator X U
  exact IsLocalization.lift (M := M) (g := g) hg

private noncomputable def totalQuotientOpenToFunctionField (X : Scheme.{u})
    [IsIntegral X] (U : X.Opens) [Nonempty U] :
    CommRingCat.Hom ((X.presheaf.totalQuotientPresheaf).obj (Opposite.op U))
      X.functionField :=
  CommRingCat.ofHom (totalQuotientOpenToFunctionFieldRingHom X U)

private lemma totalQuotientOpenToFunctionField_algebraMap_localization (X : Scheme.{u})
    [IsIntegral X] (U : X.Opens) [Nonempty U] (s : Γ(X, U)) :
    (totalQuotientOpenToFunctionField X U).hom
        (algebraMap Γ(X, U) (Localization (totalQuotientDenominators X U)) s) =
      (X.germToFunctionField U).hom s := by
  let M := totalQuotientDenominators X U
  let : Algebra Γ(X, U) (Localization M) := inferInstance
  let : IsLocalization M (Localization M) := Localization.isLocalization
  let : Algebra Γ(X, U) X.functionField := (X.germToFunctionField U).hom.toAlgebra
  let g : Γ(X, U) →+* X.functionField := (X.germToFunctionField U).hom
  have hg : ∀ y : M, IsUnit (g y) := isUnit_germToFunctionField_denominator X U
  change (IsLocalization.lift (M := M) (g := g) hg)
      (algebraMap Γ(X, U) (Localization M) s) = g s
  exact IsLocalization.lift_eq hg s

private lemma totalQuotientOpenToFunctionFieldRingHom_bijective (X : Scheme.{u})
    [IsIntegral X] (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    Function.Bijective (totalQuotientOpenToFunctionFieldRingHom X U) := by
  let e := totalQuotientOpenFunctionFieldEquiv X U hU
  have he : totalQuotientOpenToFunctionFieldRingHom X U = e.toRingEquiv.toRingHom := by
    apply IsLocalization.ringHom_ext (totalQuotientDenominators X U)
    ext s
    change (totalQuotientOpenToFunctionField X U).hom
        (algebraMap Γ(X, U) (Localization (totalQuotientDenominators X U)) s) = _
    rw [totalQuotientOpenToFunctionField_algebraMap_localization]
    simp [e, totalQuotientOpenFunctionFieldEquiv, RingHom.algebraMap_toAlgebra]
  rw [he]
  exact e.toRingEquiv.bijective

private lemma totalQuotientOpenToFunctionField_naturality (X : Scheme.{u})
    [IsIntegral X] {U V : X.Opens} (hUV : U ≤ V) [Nonempty U] [Nonempty V] :
    (totalQuotientOpenToFunctionFieldRingHom X U).comp
        (IsLocalization.map (Localization (totalQuotientDenominators X U))
          (X.presheaf.map (homOfLE hUV).op).hom
          ((X.presheaf.submonoidPresheafOfStalk
            (fun x ↦ (X.presheaf.stalk x)⁰)).map (homOfLE hUV).op)) =
      totalQuotientOpenToFunctionFieldRingHom X V := by
  let G := X.presheaf.submonoidPresheafOfStalk
    (fun x ↦ (X.presheaf.stalk x)⁰)
  let Mv := G.obj (Opposite.op V)
  let Mu := G.obj (Opposite.op U)
  have hG := G.map (homOfLE hUV).op
  apply IsLocalization.ringHom_ext Mv
  ext s
  rw [RingHom.comp_assoc, IsLocalization.map_comp]
  change (totalQuotientOpenToFunctionFieldRingHom X U)
      (algebraMap Γ(X, U) (Localization Mu)
        ((X.presheaf.map (homOfLE hUV).op).hom s)) =
    (totalQuotientOpenToFunctionFieldRingHom X V)
      (algebraMap Γ(X, V) (Localization Mv) s)
  change (totalQuotientOpenToFunctionField X U).hom _ =
    (totalQuotientOpenToFunctionField X V).hom _
  rw [totalQuotientOpenToFunctionField_algebraMap_localization,
    totalQuotientOpenToFunctionField_algebraMap_localization]
  simp [Scheme.germToFunctionField, X.presheaf.germ_res_apply]

private noncomputable def totalQuotientGenericStalkCocone (X : Scheme.{u})
    [IsIntegral X] :
    Cocone ((OpenNhds.inclusion (genericPoint X)).op ⋙ X.presheaf.totalQuotientPresheaf) := by
  let P := X.presheaf.totalQuotientPresheaf
  exact {
    pt := X.functionField
    ι := {
      app := fun U ↦ by
        letI : Nonempty U.unop.1 := by
          simpa using ((genericPoint_spec X).mem_open_set_iff U.unop.1.2).mp U.unop.2
        exact totalQuotientOpenToFunctionField X U.unop.1
      naturality := fun U V inc ↦ by
        let : Nonempty U.unop.1 := by
          simpa using ((genericPoint_spec X).mem_open_set_iff U.unop.1.2).mp U.unop.2
        let : Nonempty V.unop.1 := by
          simpa using ((genericPoint_spec X).mem_open_set_iff V.unop.1.2).mp V.unop.2
        apply CommRingCat.hom_ext
        exact totalQuotientOpenToFunctionField_naturality X inc.unop.le
    }
  }

private noncomputable def totalQuotientGenericStalkHom (X : Scheme.{u}) [IsIntegral X] :
    (X.presheaf.totalQuotientPresheaf).stalk (genericPoint X) ⟶ X.functionField :=
  colimit.desc _ (totalQuotientGenericStalkCocone X)

private lemma totalQuotientGenericStalkHom_germ (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) [Nonempty U] (hU : genericPoint X ∈ U) :
    (X.presheaf.totalQuotientPresheaf).germ U (genericPoint X) hU ≫
      totalQuotientGenericStalkHom X = totalQuotientOpenToFunctionField X U :=
  colimit.ι_desc (totalQuotientGenericStalkCocone X) (op ⟨U, hU⟩)

private noncomputable def totalQuotientToGenericSkyscraperPresheaf (X : Scheme.{u})
    [IsIntegral X] [∀ U : Opens X, Decidable (genericPoint X ∈ U)] :
    X.presheaf.totalQuotientPresheaf ⟶
      skyscraperPresheaf (genericPoint X) X.functionField :=
  StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf
    (genericPoint X) (totalQuotientGenericStalkHom X)

private lemma totalQuotientToGenericSkyscraperPresheaf_app (X : Scheme.{u})
    [IsIntegral X] [∀ U : Opens X, Decidable (genericPoint X ∈ U)]
    (U : X.Opens) [Nonempty U] (hU : genericPoint X ∈ U) :
    (totalQuotientToGenericSkyscraperPresheaf X).app (op U) ≫
        eqToHom (ite_eq_left hU) = totalQuotientOpenToFunctionField X U := by
  calc
    (totalQuotientToGenericSkyscraperPresheaf X).app (op U) ≫ eqToHom (ite_eq_left hU) =
        (X.presheaf.totalQuotientPresheaf).germ U (genericPoint X) hU ≫
          StalkSkyscraperPresheafAdjunctionAuxs.fromStalk (genericPoint X)
            (totalQuotientToGenericSkyscraperPresheaf X) :=
      (StalkSkyscraperPresheafAdjunctionAuxs.germ_fromStalk
        (genericPoint X) (totalQuotientToGenericSkyscraperPresheaf X) U hU).symm
    _ = (X.presheaf.totalQuotientPresheaf).germ U (genericPoint X) hU ≫
          totalQuotientGenericStalkHom X := by
      rw [totalQuotientToGenericSkyscraperPresheaf,
        StalkSkyscraperPresheafAdjunctionAuxs.fromStalk_to_skyscraper]
    _ = totalQuotientOpenToFunctionField X U := totalQuotientGenericStalkHom_germ X U hU

private lemma totalQuotientToGenericSkyscraperPresheaf_app_isIso (X : Scheme.{u})
    [IsIntegral X] [∀ U : Opens X, Decidable (genericPoint X ∈ U)]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    IsIso ((totalQuotientToGenericSkyscraperPresheaf X).app (op U)) := by
  have hη := genericPoint_mem_of_nonempty X U
  have hcomp := totalQuotientToGenericSkyscraperPresheaf_app X U hη
  have hcompIso : IsIso ((totalQuotientToGenericSkyscraperPresheaf X).app (op U) ≫
      eqToHom (ite_eq_left hη)) := by
    rw [hcomp]
    exact (ConcreteCategory.isIso_iff_bijective _).2
      (totalQuotientOpenToFunctionFieldRingHom_bijective X U hU)
  have hcast : IsIso (eqToHom (ite_eq_left hη) :
      (skyscraperPresheaf (genericPoint X) X.functionField).obj (op U) ⟶
        CommRingCat.of X.functionField) := (eqToIso (ite_eq_left hη)).isIso_hom
  let := hcast
  exact IsIso.of_isIso_comp_right
    ((totalQuotientToGenericSkyscraperPresheaf X).app (op U))
    (eqToHom (ite_eq_left hη))

/-- A morphism from a presheaf to the skyscraper presheaf at the generic point of an integral
scheme is bijective on stalks if it is an isomorphism over every nonempty affine open. -/
private lemma stalk_map_bijective_of_isIso_app_nonempty_affineOpen (X : Scheme.{u})
    [IsIntegral X] [∀ U : Opens X, Decidable (genericPoint X ∈ U)]
    (F : TopCat.Presheaf CommRingCat X)
    (α : F ⟶ skyscraperPresheaf (genericPoint X) X.functionField)
    (hα : ∀ U : X.Opens, IsAffineOpen U → Nonempty U → IsIso (α.app (op U))) (x : X) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor CommRingCat x).map α) := by
  classical
  let B : Set (Opens X) := {U | U ∈ X.affineOpens ∧ Nonempty U}
  have hB : Opens.IsBasis B := by
    rw [Opens.isBasis_iff_nbhd]
    rintro U y hy
    obtain ⟨V, hV, hyV, hVU⟩ :=
      (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) hy
    exact ⟨V, ⟨hV, ⟨⟨y, hyV⟩⟩⟩, hyV, hVU⟩
  refine ⟨TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis hB (fun U hUB ↦ ?_) x, ?_⟩
  · have := hα U hUB.1 hUB.2
    exact (ConcreteCategory.bijective_of_isIso (α.app (op U))).1
  · intro t
    obtain ⟨U, hxU, hUB, tU, ht⟩ :=
      TopCat.Presheaf.exists_mem_germ_eq_of_isBasis hB
        (skyscraperPresheaf (genericPoint X) X.functionField) x t
    have := hα U hUB.1 hUB.2
    obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso (α.app (op U))).2 tU
    refine ⟨(TopCat.Presheaf.germ (C := CommRingCat) (X := X) F U x hxU).hom s, ?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hs, ht]

private lemma totalQuotientToGenericSkyscraperPresheaf_stalk_bijective (X : Scheme.{u})
    [IsIntegral X] [∀ U : Opens X, Decidable (genericPoint X ∈ U)] (x : X) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
      (totalQuotientToGenericSkyscraperPresheaf X)) :=
  stalk_map_bijective_of_isIso_app_nonempty_affineOpen X _ _
    (fun U hU _ ↦ totalQuotientToGenericSkyscraperPresheaf_app_isIso X U hU) x

/-- The morphism of sheaves given by a morphism from a presheaf to a sheaf. -/
private noncomputable def sheafLift {X : TopCat.{u}} {F : TopCat.Presheaf CommRingCat.{u} X}
    {G : TopCat.Sheaf CommRingCat.{u} X} (α : F ⟶ G.obj) :
    (presheafToSheaf (Opens.grothendieckTopology X) CommRingCat).obj F ⟶ G :=
  ⟨sheafifyLift (Opens.grothendieckTopology X) α G.property⟩

private lemma toSheafify_sheafLift {X : TopCat.{u}} {F : TopCat.Presheaf CommRingCat.{u} X}
    {G : TopCat.Sheaf CommRingCat.{u} X} (α : F ⟶ G.obj) :
    toSheafify (Opens.grothendieckTopology X) F ≫ (sheafLift α).hom = α :=
  toSheafify_sheafifyLift _ α G.property

private lemma sheafLift_app_toSheafify_app {X : TopCat.{u}} {F : TopCat.Presheaf CommRingCat.{u} X}
    {G : TopCat.Sheaf CommRingCat.{u} X} (α : F ⟶ G.obj) (U : (Opens X)ᵒᵖ) (a : F.obj U) :
    (sheafLift α).hom.app U ((toSheafify (Opens.grothendieckTopology X) F).app U a) = α.app U a :=
  ConcreteCategory.congr_hom (congrArg (fun q ↦ q.app U) (toSheafify_sheafLift α)) a

/-- A morphism from a presheaf to a sheaf that is bijective on stalks identifies the
sheafification with that sheaf. -/
private lemma isIso_sheafLift {X : TopCat.{u}} {F : TopCat.Presheaf CommRingCat.{u} X}
    {G : TopCat.Sheaf CommRingCat.{u} X} (α : F ⟶ G.obj)
    (hα : ∀ x, Function.Bijective ((TopCat.Presheaf.stalkFunctor CommRingCat x).map α)) :
    IsIso (sheafLift α) := by
  refine (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).2 fun x ↦ ?_
  have : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
      (toSheafify (Opens.grothendieckTopology X) F)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat F
  have : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
      (toSheafify (Opens.grothendieckTopology X) F) ≫
        (TopCat.Presheaf.stalkFunctor CommRingCat x).map (sheafLift α).hom) := by
    rw [← Functor.map_comp, toSheafify_sheafLift]
    exact (ConcreteCategory.isIso_iff_bijective _).2 (hα x)
  exact IsIso.of_isIso_comp_left ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
    (toSheafify (Opens.grothendieckTopology X) F)) _

/-- Two presheaves with morphisms to one sheaf that are bijective on stalks have isomorphic
sheafifications, and sections with the same image correspond to each other. -/
private lemma exists_sheafify_iso {X : TopCat.{u}} {F F' : TopCat.Presheaf CommRingCat.{u} X}
    {G : TopCat.Sheaf CommRingCat.{u} X} (α : F ⟶ G.obj) (γ : F' ⟶ G.obj)
    (hα : ∀ x, Function.Bijective ((TopCat.Presheaf.stalkFunctor CommRingCat x).map α))
    (hγ : ∀ x, Function.Bijective ((TopCat.Presheaf.stalkFunctor CommRingCat x).map γ)) :
    ∃ e : (presheafToSheaf (Opens.grothendieckTopology X) CommRingCat).obj F ≅
        (presheafToSheaf (Opens.grothendieckTopology X) CommRingCat).obj F',
      ∀ (U : (Opens X)ᵒᵖ) (a : F.obj U) (b : F'.obj U), α.app U a = γ.app U b →
        e.hom.hom.app U ((toSheafify (Opens.grothendieckTopology X) F).app U a) =
          (toSheafify (Opens.grothendieckTopology X) F').app U b := by
  have := isIso_sheafLift α hα
  have := isIso_sheafLift γ hγ
  have : IsIso (sheafLift γ).hom :=
    Functor.map_isIso (sheafToPresheaf (Opens.grothendieckTopology X) CommRingCat) (sheafLift γ)
  refine ⟨asIso (sheafLift α) ≪≫ (asIso (sheafLift γ)).symm, fun U a b hab ↦ ?_⟩
  apply (ConcreteCategory.bijective_of_isIso ((sheafLift γ).hom.app U)).1
  have h : (sheafLift α ≫ inv (sheafLift γ)) ≫ sheafLift γ = sheafLift α :=
    (Category.assoc _ _ _).trans
      ((congrArg (sheafLift α ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))
  exact (ConcreteCategory.congr_hom (congrArg (fun q ↦ q.hom.app U) h) _).trans
    ((sheafLift_app_toSheafify_app α U a).trans
      (hab.trans (sheafLift_app_toSheafify_app γ U b).symm))

/-! ### The constant presheaf on the function field -/

private noncomputable def constantGenericStalkCocone (X : Scheme.{u}) [IsIntegral X] :
    Cocone ((OpenNhds.inclusion (genericPoint X)).op ⋙
      (Functor.const (Opens X)ᵒᵖ).obj X.functionField) := by
  refine { pt := X.functionField, ι := ?_ }
  refine { app := fun _ ↦ 𝟙 X.functionField, naturality := ?_ }
  intro U V f
  simp

private noncomputable def constantGenericStalkHom (X : Scheme.{u}) [IsIntegral X] :
    TopCat.Presheaf.stalk (C := CommRingCat) (X := X)
      ((Functor.const (Opens X)ᵒᵖ).obj X.functionField) (genericPoint X) ⟶
      X.functionField :=
  colimit.desc _ (constantGenericStalkCocone X)

private lemma constantGenericStalkHom_germ (X : Scheme.{u}) [IsIntegral X]
    (U : X.Opens) (hU : genericPoint X ∈ U) :
    TopCat.Presheaf.germ (C := CommRingCat) (X := X)
      ((Functor.const (Opens X)ᵒᵖ).obj X.functionField) U
      (genericPoint X) hU ≫ constantGenericStalkHom X = 𝟙 X.functionField :=
  colimit.ι_desc (constantGenericStalkCocone X) (op ⟨U, hU⟩)

private noncomputable def constantToGenericSkyscraperPresheaf (X : Scheme.{u})
    [IsIntegral X] [∀ U : Opens X, Decidable (genericPoint X ∈ U)] :
    (Functor.const (Opens X)ᵒᵖ).obj X.functionField ⟶
      skyscraperPresheaf (genericPoint X) X.functionField :=
  StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf
    (genericPoint X) (constantGenericStalkHom X)

private lemma constantToGenericSkyscraperPresheaf_app (X : Scheme.{u}) [IsIntegral X]
    [∀ U : Opens X, Decidable (genericPoint X ∈ U)] (U : X.Opens)
    (hU : genericPoint X ∈ U) :
    (constantToGenericSkyscraperPresheaf X).app (op U) ≫ eqToHom (ite_eq_left hU) =
      TopCat.Presheaf.germ (C := CommRingCat) (X := X)
        ((Functor.const (Opens X)ᵒᵖ).obj X.functionField) U
        (genericPoint X) hU ≫ constantGenericStalkHom X := by
  calc
    _ = TopCat.Presheaf.germ (C := CommRingCat) (X := X)
          ((Functor.const (Opens X)ᵒᵖ).obj X.functionField) U (genericPoint X) hU ≫
        StalkSkyscraperPresheafAdjunctionAuxs.fromStalk (genericPoint X)
          (constantToGenericSkyscraperPresheaf X) :=
      (StalkSkyscraperPresheafAdjunctionAuxs.germ_fromStalk
        (genericPoint X) (constantToGenericSkyscraperPresheaf X) U hU).symm
    _ = TopCat.Presheaf.germ (C := CommRingCat) (X := X)
          ((Functor.const (Opens X)ᵒᵖ).obj X.functionField) U (genericPoint X) hU ≫
          constantGenericStalkHom X := by
      rw [constantToGenericSkyscraperPresheaf,
        StalkSkyscraperPresheafAdjunctionAuxs.fromStalk_to_skyscraper]

private lemma constantToGenericSkyscraperPresheaf_app_eqToHom (X : Scheme.{u})
    [IsIntegral X] [∀ U : Opens X, Decidable (genericPoint X ∈ U)]
    (U : X.Opens) (hU : genericPoint X ∈ U) :
    (constantToGenericSkyscraperPresheaf X).app (op U) ≫ eqToHom (ite_eq_left hU) =
      𝟙 X.functionField :=
  (constantToGenericSkyscraperPresheaf_app X U hU).trans (constantGenericStalkHom_germ X U hU)

private lemma constantToGenericSkyscraperPresheaf_app_isIso (X : Scheme.{u})
    [IsIntegral X] [∀ U : Opens X, Decidable (genericPoint X ∈ U)]
    (U : X.Opens) (hU : genericPoint X ∈ U) :
    IsIso ((constantToGenericSkyscraperPresheaf X).app (op U)) := by
  have hcomp := constantToGenericSkyscraperPresheaf_app_eqToHom X U hU
  have hcast : IsIso (eqToHom (ite_eq_left hU) :
      (skyscraperPresheaf (genericPoint X) X.functionField).obj (op U) ⟶
        X.functionField) := (eqToIso (ite_eq_left hU)).isIso_hom
  let : IsIso (𝟙 X.functionField) := (Iso.refl _).isIso_hom
  let : IsIso ((constantToGenericSkyscraperPresheaf X).app (op U) ≫
      eqToHom (ite_eq_left hU)) := by rw [hcomp]; infer_instance
  let := hcast
  exact IsIso.of_isIso_comp_right
    ((constantToGenericSkyscraperPresheaf X).app (op U)) (eqToHom (ite_eq_left hU))

private lemma constantToGenericSkyscraperPresheaf_stalk_bijective (X : Scheme.{u})
    [IsIntegral X] [∀ U : Opens X, Decidable (genericPoint X ∈ U)] (x : X) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
      (constantToGenericSkyscraperPresheaf X)) :=
  stalk_map_bijective_of_isIso_app_nonempty_affineOpen X _ _
    (fun U _ _ ↦ constantToGenericSkyscraperPresheaf_app_isIso X U
      (genericPoint_mem_of_nonempty X U)) x

/-! ### The comparison isomorphism -/

/-- On an integral scheme the sheaf of meromorphic functions — the sheaf of total quotient rings
of the structure sheaf — is isomorphic to the constant sheaf on the function field, by an
isomorphism carrying a regular section to the constant section determined by its germ at the
generic point. -/
theorem nonempty_totalQuotientSheafIsoConstant (X : Scheme.{u}) [IsIntegral X] :
    Nonempty { e : totalQuotientSheaf X.sheaf ≅
        constantSheafOnSpace X CommRingCat.{u} X.functionField //
      ∀ (U : X.Opens) (s : X.presheaf.obj (Opposite.op U))
        (h : genericPoint X ∈ U),
        (e.hom.hom.app (Opposite.op U)).hom
          ((toTotalQuotientSheaf X.sheaf).hom.app (Opposite.op U) s) =
        (toSheafify (Opens.grothendieckTopology X)
          ((Functor.const (Opens X)ᵒᵖ).obj X.functionField)).app (Opposite.op U)
            (X.presheaf.germ U (genericPoint X) h s) } := by
  classical
  obtain ⟨e, he⟩ := exists_sheafify_iso (G := skyscraperSheaf (genericPoint X) X.functionField)
    (totalQuotientToGenericSkyscraperPresheaf X) (constantToGenericSkyscraperPresheaf X)
    (totalQuotientToGenericSkyscraperPresheaf_stalk_bijective X)
    (constantToGenericSkyscraperPresheaf_stalk_bijective X)
  refine ⟨⟨e, fun U s h ↦ he (op U) (X.presheaf.toTotalQuotientPresheaf.app (op U) s)
    (X.presheaf.germ U (genericPoint X) h s) ?_⟩⟩
  have : Nonempty U := ⟨genericPoint X, h⟩
  have : IsIso (eqToHom (ite_eq_left h) : (skyscraperPresheaf (genericPoint X)
      X.functionField).obj (op U) ⟶ X.functionField) := (eqToIso (ite_eq_left h)).isIso_hom
  apply (ConcreteCategory.bijective_of_isIso (eqToHom (ite_eq_left h) : (skyscraperPresheaf
    (genericPoint X) X.functionField).obj (op U) ⟶ X.functionField)).1
  exact ((ConcreteCategory.congr_hom (totalQuotientToGenericSkyscraperPresheaf_app X U h) _).trans
      (totalQuotientOpenToFunctionField_algebraMap_localization X U s)).trans
    (ConcreteCategory.congr_hom (constantToGenericSkyscraperPresheaf_app_eqToHom X U h) _).symm

/-- An isomorphism between the sheaf of meromorphic functions on an integral scheme and the
constant sheaf on its function field, carrying a regular section to the constant section
determined by its germ at the generic point. -/
@[stacks 01X5 "part (1)", ega "I 7.3.6" "F = O_X, integral"]
noncomputable def totalQuotientSheafIsoConstant (X : Scheme.{u}) [IsIntegral X] :
    { e : totalQuotientSheaf X.sheaf ≅
        constantSheafOnSpace X CommRingCat.{u} X.functionField //
      ∀ (U : X.Opens) (s : X.presheaf.obj (Opposite.op U))
        (h : genericPoint X ∈ U),
        (e.hom.hom.app (Opposite.op U)).hom
          ((toTotalQuotientSheaf X.sheaf).hom.app (Opposite.op U) s) =
        (toSheafify (Opens.grothendieckTopology X)
          ((Functor.const (Opens X)ᵒᵖ).obj X.functionField)).app (Opposite.op U)
            (X.presheaf.germ U (genericPoint X) h s) } :=
  Classical.choice (nonempty_totalQuotientSheafIsoConstant X)

end AlgebraicGeometry

end
