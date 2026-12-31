/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesComapAlgebraSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.DirectSumSeparated
public import SchemeTheory.CohomologyOfSchemes.SpecReesRelativeSpec

/-!
# Rees algebras and inverse images

Let `g : Z ⟶ Y` be a morphism of schemes with `Y` affine and `K` a quasi-coherent sheaf of ideals on
`Y`.  The inverse image of sections gives a homomorphism `β : ⨁ₙ Kⁿ ⟶ g_* (⨁ₙ (K 𝒪_Z)ⁿ)` of sheaves
of algebras on `Y`, and by adjunction `ψ : g^* (⨁ₙ Kⁿ) ⟶ ⨁ₙ (K 𝒪_Z)ⁿ`.

## Main definitions

* `DCAG.GradedAlgebra.totalRingHomOfPieces`: a homomorphism on a graded ring given by its values on
  homogeneous elements.
* `DCAG.Blowup.reesComapAlgebraHom`: the homomorphism `β`.
* `DCAG.Blowup.reesComapPullbackHom`: the homomorphism `ψ`.
* `baseReesComapPullbackHom`: the case of an ideal of a ring `A` and a scheme over `Spec A`.

## Main results

* `DCAG.Blowup.reesComapPullbackHom_app_unit`: the values of `ψ` on the inverse images of global
  sections.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01OG, 0897
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Blowup DCAG.RelativeSpec DCAG.AffineAlgebraEquivalence
open DCAG.AlgebraicGeometry.GradedProperCohomology

universe w v u

namespace DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}} {ι : Type} [DecidableEq ι]
  [AddMonoid ι] {P : ι → PresheafOfModules.{w} R}

/-- The additive map on the sections of a graded algebra given by additive maps on the homogeneous
sections. -/
def totalAddHomOfPieces (A : GradedAlgebra P) (X : Cᵒᵖ) {S : Type*} [AddCommMonoid S]
    (f : ∀ n : ι, (P n).obj X →+ S) : A.Total X →+ S :=
  DirectSum.toAddMonoid f

/-- The value of this map on a homogeneous section. -/
theorem totalAddHomOfPieces_incl (A : GradedAlgebra P) (X : Cᵒᵖ) {S : Type*} [AddCommMonoid S]
    (f : ∀ n : ι, (P n).obj X →+ S) (n : ι) (x : (P n).obj X) :
    totalAddHomOfPieces A X f (A.incl n x) = f n x :=
  DirectSum.toAddMonoid_of f n x

/-- The ring homomorphism on the sections of a graded algebra given by additive maps on the
homogeneous sections that are compatible with products and one. -/
def totalRingHomOfPieces (A : GradedAlgebra P) (X : Cᵒᵖ) {S : Type*} [Ring S]
    (f : ∀ n : ι, (P n).obj X →+ S) (hone : f 0 (A.one.eval X) = 1)
    (hmul : ∀ (i j : ι) (x : (P i).obj X) (y : (P j).obj X),
      f (i + j) ((A.mul i j).app X x y) = f i x * f j y) :
    A.Total X →+* S where
  toFun := totalAddHomOfPieces A X f
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    rw [A.one_eq_incl X, totalAddHomOfPieces_incl]
    exact hone
  map_mul' a b := by
    induction a using A.incl_induction with
    | zero => rw [zero_mul, map_zero, zero_mul]
    | incl i x =>
        induction b using A.incl_induction with
        | zero => rw [mul_zero, map_zero, mul_zero]
        | incl j y =>
            rw [A.incl_mul_incl, totalAddHomOfPieces_incl, totalAddHomOfPieces_incl,
              totalAddHomOfPieces_incl]
            exact hmul i j x y
        | add b b' hb hb' => rw [mul_add, map_add, map_add, mul_add, hb, hb']
    | add a a' ha ha' => rw [add_mul, map_add, map_add, add_mul, ha, ha']

end DCAG.GradedAlgebra

namespace DCAG.Blowup

variable {Z Y : Scheme.{u}} (g : Z ⟶ Y) (K : Y.IdealSheafData)

/-- The inverse image `Γ(V, Kⁿ) ⟶ Γ(g⁻¹(V), ⨁ₙ (K 𝒪_Z)ⁿ)`. -/
def reesComapInclAddHom (n : ℤ) (V : Y.Opens) :
    (reesPiece K n).val.obj (op V) →+
      (reesGradedAlgebra (K.comap g)).ungradedSheaf.obj.obj (op (g ⁻¹ᵁ V)) where
  toFun x := (reesGradedAlgebra (K.comap g)).ungradedIncl n
    ((reesPieceComap g K n).val.app (op V) x)
  map_zero' := by
    rw [map_zero]
    exact DCAG.GradedAlgebra.inclSheaf_zero _ _ n
  map_add' x y := by
    rw [map_add]
    exact (reesGradedAlgebra (K.comap g)).ungradedIncl_add n _ _ _

/-- The inverse image `⨁ₙ Γ(V, Kⁿ) ⟶ Γ(g⁻¹(V), ⨁ₙ (K 𝒪_Z)ⁿ)` as a ring homomorphism. -/
def reesComapTotalHom (V : Y.Opens) :
    (reesGradedAlgebra K).toPresheafGradedAlgebra.Total (op V) →+*
      (reesGradedAlgebra (K.comap g)).ungradedSheaf.obj.obj (op (g ⁻¹ᵁ V)) :=
  DCAG.GradedAlgebra.totalRingHomOfPieces _ _ (fun n ↦ reesComapInclAddHom g K n V)
    ((congrArg ((reesGradedAlgebra (K.comap g)).ungradedIncl 0) (reesPieceComap_one g K V)).trans
      ((reesGradedAlgebra (K.comap g)).ungradedIncl_one _))
    fun i j x y ↦
      (congrArg ((reesGradedAlgebra (K.comap g)).ungradedIncl (i + j))
          (reesPieceComap_mul g K i j V x y)).trans
        ((reesGradedAlgebra (K.comap g)).ungradedIncl_mul i j _ _).symm

/-- The inverse image of a homogeneous section. -/
theorem reesComapTotalHom_incl (V : Y.Opens) (n : ℤ) (x : (reesPiece K n).val.obj (op V)) :
    reesComapTotalHom g K V ((reesGradedAlgebra K).toPresheafGradedAlgebra.incl n x) =
      (reesGradedAlgebra (K.comap g)).ungradedIncl n
        ((reesPieceComap g K n).val.app (op V) x) :=
  DirectSum.toAddMonoid_of (fun n ↦ reesComapInclAddHom g K n V) n x

/-- The inverse image of a multiple of `1` is the multiple of `1` by the inverse image of the
function. -/
theorem reesPieceComap_smul_one (V : Y.Opens) (r : Y.ringCatSheaf.obj.obj (op V)) :
    (reesPieceComap g K 0).val.app (op V) (r • (reesUnit K).eval (op V)) =
      (show Z.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ V)) from (g.app V).hom (ringSectionToGamma r)) •
        (reesUnit (K.comap g)).eval (op (g ⁻¹ᵁ V)) := by
  refine reesPieceAmbient_injective (K.comap g) 0 le_rfl (g ⁻¹ᵁ V) ?_
  refine (reesPieceAmbient_comap g K 0 V _).trans ?_
  refine Eq.trans (congrArg (fun t ↦ ConcreteCategory.hom (g.app V) t)
    ((reesPieceAmbient_smul K 0 V r _).trans
      (congrArg (fun t ↦ ringSectionToGamma r * t) (reesUnit_ambient K (op V))))) ?_
  refine Eq.trans (congrArg (fun t ↦ ConcreteCategory.hom (g.app V) t)
    (mul_one (ringSectionToGamma r))) ?_
  refine Eq.trans ?_ ((reesPieceAmbient_smul (K.comap g) 0 (g ⁻¹ᵁ V) _ _).trans
    (congrArg (fun t ↦ ringSectionToGamma
        (show Z.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ V)) from (g.app V).hom (ringSectionToGamma r)) * t)
      (reesUnit_ambient (K.comap g) (op (g ⁻¹ᵁ V))))).symm
  exact (mul_one _).symm

/-- The inverse image is compatible with the functions on `V`. -/
theorem reesComapTotalHom_structureMap (V : Y.Opens) (r : Y.ringCatSheaf.obj.obj (op V)) :
    reesComapTotalHom g K V
        ((reesGradedAlgebra K).toPresheafGradedAlgebra.structureMap (op V) r) =
      ((reesGradedAlgebra (K.comap g)).ungradedStructureMap.hom.app
          (op (g ⁻¹ᵁ V))).hom ((g.app V).hom (ringSectionToGamma r)) := by
  have h1 : (reesGradedAlgebra K).toPresheafGradedAlgebra.structureMap (op V) r =
      (reesGradedAlgebra K).toPresheafGradedAlgebra.incl 0 (r • (reesUnit K).eval (op V)) :=
    (congrArg (fun t ↦ r • t)
        ((reesGradedAlgebra K).toPresheafGradedAlgebra.one_eq_incl (op V))).trans
      ((reesGradedAlgebra K).toPresheafGradedAlgebra.incl_smul 0 r _).symm
  refine Eq.trans (congrArg (reesComapTotalHom g K V) h1) ?_
  refine Eq.trans (reesComapTotalHom_incl g K V 0 _) ?_
  refine Eq.trans (congrArg ((reesGradedAlgebra (K.comap g)).ungradedIncl 0)
    (reesPieceComap_smul_one g K V r)) ?_
  exact (reesGradedAlgebra (K.comap g)).ungradedIncl_smul_one _ _

section Affine

variable [IsAffine Y]

/-- The inverse image of global sections of `⨁ₙ Kⁿ` as a homomorphism of rings. -/
def reesComapSectionsRingCatHom :
    (reesGradedAlgebra K).ungradedSheaf.obj.obj (op (⊤ : Y.Opens)) ⟶
      (reesGradedAlgebra (K.comap g)).ungradedSheaf.obj.obj (op (g ⁻¹ᵁ (⊤ : Y.Opens))) :=
  RingCat.ofHom
    ((reesComapTotalHom g K ⊤).comp
      (DCAG.RelativeSpec.totalSectionsRingEquiv Y (reesGradedAlgebra K)
        (fun i j W a b ↦ reesMultiplication_comm K i j W a b)
        (isAffineOpen_top Y)).symm.toRingHom)

/-- The inverse image of global sections of `⨁ₙ Kⁿ` as a homomorphism of commutative rings. -/
def reesComapSections :
    AlgebraSheaf.sections (reesAlgebraSheaf K) ⊤ ⟶
      AlgebraSheaf.sections ((algebraPushforward g).obj (reesAlgebraSheaf (K.comap g))) ⊤ :=
  DCAG.CommRingSheaf.ofRingCatHom
    ((reesGradedAlgebra K).mul_comm_ungradedSheaf
      (fun i j W a b ↦ reesMultiplication_comm K i j W a b) (op (⊤ : Y.Opens)))
    ((reesGradedAlgebra (K.comap g)).mul_comm_ungradedSheaf
      (fun i j W a b ↦ reesMultiplication_comm (K.comap g) i j W a b)
      (op (g ⁻¹ᵁ (⊤ : Y.Opens))))
    (reesComapSectionsRingCatHom g K)

/-- The inverse image of global sections is compatible with the functions on `Y`. -/
theorem reesComapSections_unitTop :
    (reesAlgebraSheaf K).unitTop ≫ reesComapSections g K =
      ((algebraPushforward g).obj (reesAlgebraSheaf (K.comap g))).unitTop := by
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
  exact (congrArg (reesComapTotalHom g K ⊤)
    ((DCAG.RelativeSpec.totalSectionsRingEquiv Y (reesGradedAlgebra K)
        (fun i j W a b ↦ reesMultiplication_comm K i j W a b)
        (isAffineOpen_top Y)).symm_apply_apply
      ((reesGradedAlgebra K).toPresheafGradedAlgebra.structureMap (op ⊤) r))).trans
    (reesComapTotalHom_structureMap g K ⊤ r)

/-- The homomorphism `β : ⨁ₙ Kⁿ ⟶ g_* (⨁ₙ (K 𝒪_Z)ⁿ)` of sheaves of algebras. -/
def reesComapAlgebraHom :
    reesAlgebraSheaf K ⟶ (algebraPushforward g).obj (reesAlgebraSheaf (K.comap g)) :=
  AlgebraSheaf.algebraHom _ _ (reesComapSections_unitTop g K)

/-- The homomorphism `ψ : g^* (⨁ₙ Kⁿ) ⟶ ⨁ₙ (K 𝒪_Z)ⁿ` of sheaves of algebras. -/
def reesComapPullbackHom :
    (algebraPullback g).obj (reesAlgebraSheaf K) ⟶ reesAlgebraSheaf (K.comap g) :=
  ((algebraPullbackPushforwardAdjunction g).homEquiv _ _).symm (reesComapAlgebraHom g K)

/-- On global sections `β` is the inverse image. -/
theorem reesComapAlgebraHom_right_app_top :
    (reesComapAlgebraHom g K).right.hom.app (op ⊤) = reesComapSections g K :=
  AlgebraSheaf.algebraHom_right_app_top (reesAlgebraSheaf K)
    ((algebraPushforward g).obj (reesAlgebraSheaf (K.comap g))) (reesComapSections_unitTop g K)

/-- The unit of the adjunction followed by `g_* ψ` is `β`. -/
theorem unit_comp_map_reesComapPullbackHom :
    (algebraPullbackPushforwardAdjunction g).unit.app (reesAlgebraSheaf K) ≫
        (algebraPushforward g).map (reesComapPullbackHom g K) =
      reesComapAlgebraHom g K :=
  (Adjunction.homEquiv_unit (algebraPullbackPushforwardAdjunction g) (reesAlgebraSheaf K)
      (reesAlgebraSheaf (K.comap g)) (reesComapPullbackHom g K)).symm.trans
    (Equiv.apply_symm_apply
      ((algebraPullbackPushforwardAdjunction g).homEquiv (reesAlgebraSheaf K)
        (reesAlgebraSheaf (K.comap g))) _)

/-- On the inverse image of a global section `b` of `⨁ₙ Kⁿ` the value of `ψ` is `β(b)`. -/
theorem reesComapPullbackHom_app_unit (b : AlgebraSheaf.sections (reesAlgebraSheaf K) ⊤) :
    (reesComapPullbackHom g K).right.hom.app (op (g ⁻¹ᵁ (⊤ : Y.Opens)))
        (((algebraPullbackPushforwardAdjunction g).unit.app
          (reesAlgebraSheaf K)).right.hom.app (op ⊤) b) =
      reesComapSections g K b := by
  refine Eq.trans (show _ = (ConcreteCategory.hom
      ((((algebraPullbackPushforwardAdjunction g).unit.app (reesAlgebraSheaf K) ≫
        (algebraPushforward g).map (reesComapPullbackHom g K)).right).hom.app (op ⊤))) b
      from rfl) ?_
  refine Eq.trans (congrArg (fun t : reesAlgebraSheaf K ⟶
      (algebraPushforward g).obj (reesAlgebraSheaf (K.comap g)) ↦
    (ConcreteCategory.hom (t.right.hom.app (op ⊤))) b)
    (unit_comp_map_reesComapPullbackHom g K)) ?_
  exact congrArg (fun φ : AlgebraSheaf.sections (reesAlgebraSheaf K) ⊤ ⟶
      AlgebraSheaf.sections ((algebraPushforward g).obj (reesAlgebraSheaf (K.comap g))) ⊤ ↦
    ConcreteCategory.hom φ b) (reesComapAlgebraHom_right_app_top g K)

end Affine

end DCAG.Blowup

namespace DCAG.Cohomology.FormalFunctions

variable {A : Type u} [CommRing A] (I : Ideal A) (X : Over (Spec (.of A)))

/-- The homomorphism `f^* (⨁ₙ Ĩⁿ) ⟶ ⨁ₙ (I 𝒪_X)ⁿ` for an ideal `I` of `A` and `f : X ⟶ Spec A`. -/
def baseReesComapPullbackHom :
    (algebraPullback X.hom).obj (specReesAlgebraSheaf I) ⟶
      reesAlgebraSheaf (baseIdealSheaf A I X.hom) :=
  baseIdealSheaf_eq_comap_specIdealSheaf I X ▸ reesComapPullbackHom X.hom (specIdealSheaf I)

end DCAG.Cohomology.FormalFunctions
