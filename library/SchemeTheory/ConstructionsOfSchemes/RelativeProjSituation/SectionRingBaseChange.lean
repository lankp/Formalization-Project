/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/SectionRingBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.ExteriorAlgebraPullback
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import SchemeTheory.ConstructionsOfSchemes.Constructions.RelativeProjSectionRings
public import SchemeTheory.Divisors.ConormalAlgebra.GradedPullback
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.LimitsOfSchemes.AffineHom
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.HomGlue
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk

/-!
# Base change of the graded rings of sections

Let `𝒜` and `𝒜'` be quasi-coherent graded algebras on `S` and `S'`, let `g : S' ⟶ S` be a morphism
and `Φ : g^* 𝒜 ⟶ 𝒜'` a homomorphism of graded algebras. For opens `W` of `S` and `W' ≤ g⁻¹ W` of
`S'` this gives a homomorphism `𝒜(W) ⟶ 𝒜'(W')` of the graded rings of sections.

## Main definitions

* `pieceSectionHom`: the map `𝒜_n(W) ⟶ 𝒜'_n(W')`: pullback of sections along `g` followed by `Φ`.
* `sectionRingBaseChange`: the ring homomorphism `𝒜(W) ⟶ 𝒜'(W')` between the rings of sections, for
  `W' ≤ g⁻¹W`.

## Main results

* `pullbackSection_algebra_mul`: the pullback of a product of homogeneous sections is the product of
  the pullbacks.
* `pullbackSection_algebra_one`: the pullback of the unit of the graded algebra is the unit of its
  pullback.
* `pieceSectionHom_mul`: the maps `pieceSectionHom` are multiplicative.
* `pieceSectionHom_one`: the map `pieceSectionHom` in degree zero preserves the unit.
* `gmul_eq_algebra_mul`: the product of two homogeneous sections in the ring of sections is their
  product in the graded algebra.
* `gone_eq_algebra_one`: the unit of the ring of sections is the unit of the graded algebra.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite DirectSum
open HomogeneousIdeal

universe u

namespace DCAG.RelativeProj.Situation

/-! ### Products and the unit in the section ring -/

/-- The product of two homogeneous sections in the ring of sections is their product in the graded
algebra. -/
theorem gmul_eq_algebra_mul (r : Situation.{u}) (U : r.base.Opens) (n m : ℕ)
    (a : r.sectionPieces U n) (b : r.sectionPieces U m) :
    (GradedMonoid.GMul.mul a b : r.sectionPieces U (n + m)) =
      (r.algebra.mul (n : ℤ) (m : ℤ)).app (op U) a b :=
  eq_of_heq ((sectionRingStructure r).mul_homogeneous U n m a b)

/-- The unit of the ring of sections is the unit of the graded algebra. -/
theorem gone_eq_algebra_one (r : Situation.{u}) (U : r.base.Opens) :
    (GradedMonoid.GOne.one : r.sectionPieces U 0) = r.algebra.one.eval (op U) :=
  (sectionRingStructure r).one_homogeneous U

/-! ### Pulling homogeneous sections back to a pair of opens -/

variable {s s' : Situation.{u}} (g : s'.base ⟶ s.base)

/-- The restriction to `W' ≤ g⁻¹W` of the pullback of a section is its pullback to `W'`. -/
private theorem map_pullbackSection_homOfLE (M : s.base.Modules) (W : s.base.Opens)
    (W' : s'.base.Opens) (h : W' ≤ g ⁻¹ᵁ W) (a : M.val.obj (op W)) :
    ((Scheme.Modules.pullback g).obj M).val.map (homOfLE h).op
        (Scheme.Modules.pullbackSection g M W (g ⁻¹ᵁ W) le_rfl a) =
      Scheme.Modules.pullbackSection g M W W' h a :=
  DCAG.AlgebraicGeometry.ModuleLimits.pullbackSection_shrink g M W (g ⁻¹ᵁ W) W' le_rfl h h a

/-- The pullback of a product of homogeneous sections is the product of the pullbacks. -/
theorem pullbackSection_algebra_mul (i j : ℤ) (W : s.base.Opens) (W' : s'.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) (a : (s.algebra.piece i).val.obj (op W))
    (b : (s.algebra.piece j).val.obj (op W)) :
    Scheme.Modules.pullbackSection g (s.algebra.piece (i + j)) W W' h
        ((s.algebra.mul i j).app (op W) a b) =
      ((DCAG.Conormal.gradedPullback g s.algebra).mul i j).app (op W')
        (Scheme.Modules.pullbackSection g (s.algebra.piece i) W W' h a)
        (Scheme.Modules.pullbackSection g (s.algebra.piece j) W W' h b) := by
  have h1 := DCAG.Conormal.gradedPullback_mul_pullbackSection g s.algebra i j W a b
  have h2 := ((DCAG.Conormal.gradedPullback g s.algebra).mul i j).naturality (homOfLE h).op
      (Scheme.Modules.pullbackSection g (s.algebra.piece i) W (g ⁻¹ᵁ W) le_rfl a)
      (Scheme.Modules.pullbackSection g (s.algebra.piece j) W (g ⁻¹ᵁ W) le_rfl b)
  rw [h1] at h2
  rwa [← map_pullbackSection_homOfLE g (s.algebra.piece (i + j)) W W' h,
    ← map_pullbackSection_homOfLE g (s.algebra.piece i) W W' h,
    ← map_pullbackSection_homOfLE g (s.algebra.piece j) W W' h]

/-- The pullback of the unit of the graded algebra is the unit of its pullback. -/
theorem pullbackSection_algebra_one (W : s.base.Opens) (W' : s'.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) :
    Scheme.Modules.pullbackSection g (s.algebra.piece 0) W W' h (s.algebra.one.eval (op W)) =
      (DCAG.Conormal.gradedPullback g s.algebra).one.eval (op W') := by
  rw [← map_pullbackSection_homOfLE g (s.algebra.piece 0) W W' h,
    ← DCAG.Conormal.gradedPullback_one_eval g s.algebra W]
  exact (DCAG.Conormal.gradedPullback g s.algebra).one.property (homOfLE h).op

/-! ### The base change of the graded section rings -/

variable (Φ : SheafOfModules.GradedAlgebra.UnitalHom
  (DCAG.Conormal.gradedPullback g s.algebra) s'.algebra)

/-- The map `𝒜_n(W) ⟶ 𝒜'_n(W')`: pullback of sections along `g` followed by `Φ`. -/
def pieceSectionHom (n : ℕ) (W : s.base.Opens) (W' : s'.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) : s.sectionPieces W n →+ s'.sectionPieces W' n :=
  ((Φ.app (n : ℤ)).val.app (op W')).hom.toAddMonoidHom.comp
    ((((Scheme.Modules.pullback g).obj (s.algebra.piece (n : ℤ))).val.map
          (homOfLE h).op).hom.toAddMonoidHom.comp
      ((((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
          (s.algebra.piece (n : ℤ))).val.app (op W)).hom.toAddMonoidHom))

/-- The map `pieceSectionHom` pulls a section back along `g` and applies `Φ`. -/
theorem pieceSectionHom_apply (n : ℕ) (W : s.base.Opens) (W' : s'.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) (a : s.sectionPieces W n) :
    pieceSectionHom g Φ n W W' h a =
      (Φ.app (n : ℤ)).val.app (op W')
        (Scheme.Modules.pullbackSection g (s.algebra.piece (n : ℤ)) W W' h a) := rfl

/-- The maps `pieceSectionHom` are multiplicative. -/
theorem pieceSectionHom_mul (n m : ℕ) (W : s.base.Opens) (W' : s'.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) (a : s.sectionPieces W n) (b : s.sectionPieces W m) :
    pieceSectionHom g Φ (n + m) W W' h ((s.algebra.mul (n : ℤ) (m : ℤ)).app (op W) a b) =
      (s'.algebra.mul (n : ℤ) (m : ℤ)).app (op W')
        (pieceSectionHom g Φ n W W' h a) (pieceSectionHom g Φ m W W' h b) :=
  (congrArg (fun z ↦ (Φ.app ((n : ℤ) + (m : ℤ))).val.app (op W') z)
    (pullbackSection_algebra_mul g (n : ℤ) (m : ℤ) W W' h a b)).trans
      (Φ.map_mul (n : ℤ) (m : ℤ) (op W') _ _)

/-- The map `pieceSectionHom` in degree zero preserves the unit. -/
theorem pieceSectionHom_one (W : s.base.Opens) (W' : s'.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) :
    pieceSectionHom g Φ 0 W W' h (s.algebra.one.eval (op W)) = s'.algebra.one.eval (op W') :=
  (congrArg (fun z ↦ (Φ.app 0).val.app (op W') z)
    (pullbackSection_algebra_one g W W' h)).trans (Φ.map_one (op W'))

/-- The additive map `𝒜(W) ⟶ 𝒜'(W')` between the rings of sections. -/
def sectionRingBaseChangeAddHom (W : s.base.Opens) (W' : s'.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) : s.sectionRing W →+ s'.sectionRing W' :=
  DirectSum.toAddMonoid fun n ↦
    (DirectSum.of (s'.sectionPieces W') n).comp (pieceSectionHom g Φ n W W' h)

/-- On homogeneous sections, `sectionRingBaseChangeAddHom` is `pieceSectionHom`. -/
@[simp] theorem sectionRingBaseChangeAddHom_of (W : s.base.Opens) (W' : s'.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) (n : ℕ) (a : s.sectionPieces W n) :
    sectionRingBaseChangeAddHom g Φ W W' h (DirectSum.of (s.sectionPieces W) n a) =
      DirectSum.of (s'.sectionPieces W') n (pieceSectionHom g Φ n W W' h a) := by
  simp [sectionRingBaseChangeAddHom]

/-- The ring homomorphism `𝒜(W) ⟶ 𝒜'(W')` between the rings of sections, for `W' ≤ g⁻¹W`. -/
def sectionRingBaseChange (W : s.base.Opens) (W' : s'.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) : s.sectionRing W →+* s'.sectionRing W' where
  toFun := sectionRingBaseChangeAddHom g Φ W W' h
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by
    rw [DirectSum.one_def, sectionRingBaseChangeAddHom_of, DirectSum.one_def]
    refine congrArg (DirectSum.of (s'.sectionPieces W') 0) ?_
    rw [gone_eq_algebra_one s W, pieceSectionHom_one, gone_eq_algebra_one s' W']
  map_mul' := by
    rw [(sectionRingBaseChangeAddHom g Φ W W' h).map_mul_iff]
    refine DirectSum.addHom_ext' (fun n ↦ AddMonoidHom.ext (fun a ↦ ?_))
    refine DirectSum.addHom_ext' (fun m ↦ AddMonoidHom.ext (fun b ↦ ?_))
    change sectionRingBaseChangeAddHom g Φ W W' h
        (DirectSum.of (s.sectionPieces W) n a * DirectSum.of (s.sectionPieces W) m b) =
      sectionRingBaseChangeAddHom g Φ W W' h (DirectSum.of (s.sectionPieces W) n a) *
        sectionRingBaseChangeAddHom g Φ W W' h (DirectSum.of (s.sectionPieces W) m b)
    rw [DirectSum.of_mul_of, sectionRingBaseChangeAddHom_of, sectionRingBaseChangeAddHom_of,
      sectionRingBaseChangeAddHom_of, DirectSum.of_mul_of]
    refine congrArg (DirectSum.of (s'.sectionPieces W') (n + m)) ?_
    rw [gmul_eq_algebra_mul s W n m a b, gmul_eq_algebra_mul s' W' n m _ _,
      pieceSectionHom_mul]

/-- On homogeneous sections, `sectionRingBaseChange` is `pieceSectionHom`. -/
@[simp] theorem sectionRingBaseChange_of (W : s.base.Opens) (W' : s'.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) (n : ℕ) (a : s.sectionPieces W n) :
    sectionRingBaseChange g Φ W W' h (DirectSum.of (s.sectionPieces W) n a) =
      DirectSum.of (s'.sectionPieces W') n (pieceSectionHom g Φ n W W' h a) :=
  sectionRingBaseChangeAddHom_of g Φ W W' h n a

/-- The homomorphism of graded rings `𝒜(W) ⟶ 𝒜'(W')`, for `W' ≤ g⁻¹W`. -/
def gradedBaseChange (W : s.base.Opens) (W' : s'.base.Opens) (h : W' ≤ g ⁻¹ᵁ W) :
    s.sectionRingGrading W →+*ᵍ s'.sectionRingGrading W' where
  toRingHom := sectionRingBaseChange g Φ W W' h
  map_mem := by
    rintro n x ⟨a, rfl⟩
    exact ⟨_, (sectionRingBaseChange_of g Φ W W' h n a).symm⟩

/-- The homomorphism `gradedBaseChange` is `sectionRingBaseChange` as a function. -/
@[simp] theorem gradedBaseChange_apply (W : s.base.Opens) (W' : s'.base.Opens)
    (h : W' ≤ g ⁻¹ᵁ W) (x : s.sectionRing W) :
    gradedBaseChange g Φ W W' h x = sectionRingBaseChange g Φ W W' h x := rfl

end DCAG.RelativeProj.Situation

end
