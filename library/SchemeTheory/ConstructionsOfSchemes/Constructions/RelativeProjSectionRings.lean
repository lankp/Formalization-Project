/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/RelativeProjSectionRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits

/-!
# The relative `Proj` situation and its graded rings of local sections

Let `𝒜 = ⨁_{n ≥ 0} 𝒜ₙ` be a quasi-coherent graded algebra over a scheme `S`. For every open `U` of
`S` its homogeneous sections over `U` form a graded ring `⨁_{n ≥ 0} 𝒜ₙ(U)`, with a map from `𝒪_S(U)`
and with restriction maps.

## Main definitions

* `DCAG.RelativeProj.Situation`: A scheme with a commutative graded algebra over its structure
  sheaf, in nonnegative degrees, with quasi-coherent homogeneous parts ([Stacks, Tag 01NN]).
* `DCAG.RelativeProj.Situation.sectionPieces` and `DCAG.RelativeProj.Situation.sectionRing`: the
  homogeneous local sections over an open and their direct sum.
* `DCAG.RelativeProj.Situation.SectionRingStructure`: The operations on the graded section rings:
  multiplication, the map from the structure sheaf and restriction, given on homogeneous sections.
* `DCAG.RelativeProj.Situation.sectionRingStructure`,
  `DCAG.RelativeProj.Situation.sectionRingBaseMap`,
  `DCAG.RelativeProj.Situation.sectionRingRestrict` and
  `DCAG.RelativeProj.Situation.sectionRingGrading`: the structure on the section rings and its
  parts.

## Main results

* `DCAG.RelativeProj.Situation.sectionRingStructure_exists`: The canonical nonnegatively graded
  rings of local sections of a quasi-coherent graded algebra, with their structure-sheaf maps and
  restriction maps.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite DirectSum

universe u

namespace DCAG.RelativeProj

/-- A scheme with a commutative graded algebra over its structure sheaf, in nonnegative degrees,
with quasi-coherent homogeneous parts ([Stacks, Tag 01NN]). See also [EGA, II 8.3.1]. -/
@[stacks 01NN "the situation datum, on the SheafOfModules.GradedAlgebra substrate"]
structure Situation where
  /-- The base scheme. -/
  base : Scheme.{u}
  /-- The graded algebra over the structure sheaf of the base scheme. -/
  algebra : SheafOfModules.GradedAlgebra base.ringCatSheaf
  /-- Homogeneous multiplication is commutative. -/
  mul_comm (i j : ℤ) (U : (Opens base)ᵒᵖ)
      (a : (algebra.piece i).val.obj U) (b : (algebra.piece j).val.obj U) :
    HEq ((algebra.mul i j).app U a b) ((algebra.mul j i).app U b a)
  /-- Negative homogeneous pieces vanish. -/
  negative_isZero (n : ℤ) (hn : n < 0) : IsZero (algebra.piece n)
  /-- Every homogeneous piece of the graded algebra is quasi-coherent. -/
  isQuasicoherent (n : ℤ) : (algebra.piece n).IsQuasicoherent

namespace Situation

attribute [instance] isQuasicoherent

/-- The homogeneous sections of degree `n` of a relative `Proj` algebra over an open. -/
abbrev sectionPieces (s : Situation.{u}) (U : s.base.Opens) (n : ℕ) : Type u :=
  (s.algebra.piece (n : ℤ)).val.obj (op U)

/-- The underlying additive group of the graded ring of local sections. -/
abbrev sectionRing (s : Situation.{u}) (U : s.base.Opens) : Type u :=
  (⨁ n : ℕ, s.sectionPieces U n)

/-- The direct sum of the homogeneous section groups, decomposed by its summands. -/
@[instance_reducible]
noncomputable def sectionRingDecomposition (s : Situation.{u}) (U : s.base.Opens) :
    DirectSum.Decomposition (fun n : ℕ ↦ (DirectSum.of (s.sectionPieces U) n).range) := by
  let d : s.sectionRing U →+ ⨁ n : ℕ, (DirectSum.of (s.sectionPieces U) n).range :=
    DirectSum.toAddMonoid fun n ↦
      (DirectSum.of (fun n ↦ (DirectSum.of (s.sectionPieces U) n).range) n).comp
        (DirectSum.of (s.sectionPieces U) n).rangeRestrict
  refine DirectSum.Decomposition.ofAddHom _ d ?_ ?_
  · apply DirectSum.addHom_ext
    intro n x
    simp [d]
  · apply DirectSum.addHom_ext
    intro n ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := hx
    rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
    exact DirectSum.toAddMonoid_of _ n a

/-- The operations on the graded section rings: multiplication, the map from the structure sheaf and
restriction, given on homogeneous sections. -/
structure SectionRingStructure (s : Situation.{u}) where
  /-- The graded-ring structure on the homogeneous section groups. -/
  gradedRing (U : s.base.Opens) : DirectSum.GCommRing (s.sectionPieces U)
  /-- The product of homogeneous sections is their product in the graded algebra. -/
  mul_homogeneous (U : s.base.Opens) (n m : ℕ)
      (a : s.sectionPieces U n) (b : s.sectionPieces U m) :
    letI := gradedRing U
    HEq (GradedMonoid.GMul.mul a b) ((s.algebra.mul (n : ℤ) (m : ℤ)).app (op U) a b)
  /-- The unit is the unit of the graded algebra. -/
  one_homogeneous (U : s.base.Opens) :
    letI := gradedRing U
    (GradedMonoid.GOne.one : s.sectionPieces U 0) = s.algebra.one.eval (op U)
  /-- The canonical map from the sections of the structure sheaf. -/
  baseMap (U : s.base.Opens) :
    letI := gradedRing U
    s.base.ringCatSheaf.obj.obj (op U) →+* s.sectionRing U
  /-- That map multiplies the unit section by the given function. -/
  baseMap_apply (U : s.base.Opens) (r : s.base.ringCatSheaf.obj.obj (op U)) :
    letI := gradedRing U
    baseMap U r = DirectSum.of (s.sectionPieces U) 0 (r • s.algebra.one.eval (op U))
  /-- Restriction of graded sections along an inclusion of opens. -/
  restrict (U V : s.base.Opens) (h : U ≤ V) :
    letI := gradedRing U
    letI := gradedRing V
    s.sectionRing V →+* s.sectionRing U
  /-- On a homogeneous section, restriction is the restriction in that homogeneous piece. -/
  restrict_of (U V : s.base.Opens) (h : U ≤ V) (n : ℕ) (a : s.sectionPieces V n) :
    letI := gradedRing U
    letI := gradedRing V
    restrict U V h (DirectSum.of (s.sectionPieces V) n a) =
      DirectSum.of (s.sectionPieces U) n
        ((s.algebra.piece (n : ℤ)).val.map (homOfLE h).op a)
  /-- Restriction along the identity is the identity. -/
  restrict_id (U : s.base.Opens) :
    letI := gradedRing U
    restrict U U le_rfl = RingHom.id _
  /-- Restriction is functorial. -/
  restrict_comp (U V W : s.base.Opens) (hUV : U ≤ V) (hVW : V ≤ W) :
    letI := gradedRing U
    letI := gradedRing V
    letI := gradedRing W
    restrict U W (le_trans hUV hVW) = (restrict U V hUV).comp (restrict V W hVW)
  /-- Restriction is compatible with the map from the structure sheaf. -/
  restrict_baseMap (U V : s.base.Opens) (h : U ≤ V)
      (r : s.base.ringCatSheaf.obj.obj (op V)) :
    letI := gradedRing U
    letI := gradedRing V
    restrict U V h (baseMap V r) =
      baseMap U (s.base.ringCatSheaf.obj.map (homOfLE h).op r)

/-- The product of two homogeneous local sections, as a section of the sum degree. -/
private def sectionMul (s : Situation.{u}) (U : s.base.Opens) {n m : ℕ}
    (a : s.sectionPieces U n) (b : s.sectionPieces U m) : s.sectionPieces U (n + m) :=
  cast (by simp [sectionPieces]) ((s.algebra.mul (n : ℤ) (m : ℤ)).app (op U) a b)

/-- The graded-ring structure on the homogeneous local sections over one open. -/
@[instance_reducible] private noncomputable def sectionGCommRing (s : Situation.{u})
    (U : s.base.Opens) : DirectSum.GCommRing (s.sectionPieces U) := by
  letI : GradedMonoid.GOne (s.sectionPieces U) := ⟨s.algebra.one.eval (op U)⟩
  letI : GradedMonoid.GMul (s.sectionPieces U) := ⟨sectionMul s U⟩
  exact {
    mul := sectionMul s U
    mul_zero := by intro n m a; simp [sectionPieces, sectionMul]
    zero_mul := by intro n m b; simp [sectionPieces, sectionMul]
    mul_add := by intro n m a b c; simp [sectionPieces, sectionMul]
    add_mul := by intro n m a b c; simp [sectionPieces, sectionMul]
    one := s.algebra.one.eval (op U)
    one_mul := fun ⟨n, a⟩ ↦ Sigma.ext (zero_add n) <| by
      change HEq (sectionMul s U (s.algebra.one.eval (op U)) a) a
      simpa [sectionPieces, sectionMul] using s.algebra.one_mul (n : ℤ) (op U) a
    mul_one := fun ⟨n, a⟩ ↦ Sigma.ext (add_zero n) <| by
      change HEq (sectionMul s U a (s.algebra.one.eval (op U))) a
      simpa [sectionPieces, sectionMul] using s.algebra.mul_one (n : ℤ) (op U) a
    mul_assoc := fun ⟨n, a⟩ ⟨m, b⟩ ⟨k, c⟩ ↦ Sigma.ext (add_assoc n m k) <| by
      change HEq (sectionMul s U (sectionMul s U a b) c)
        (sectionMul s U a (sectionMul s U b c))
      simpa [sectionPieces, sectionMul]
        using s.algebra.mul_assoc (n : ℤ) (m : ℤ) (k : ℤ) (op U) a b c
    natCast := fun n ↦ n • s.algebra.one.eval (op U)
    natCast_zero := by simp
    natCast_succ := by intro n; simp [AddMonoid.nsmul_succ]
    intCast := fun n ↦ n • s.algebra.one.eval (op U)
    intCast_ofNat := by simp
    intCast_negSucc_ofNat := by simp
    mul_comm := fun ⟨n, a⟩ ⟨m, b⟩ ↦ Sigma.ext (add_comm n m) <| by
      change HEq (sectionMul s U a b) (sectionMul s U b a)
      simpa [sectionPieces, sectionMul] using s.mul_comm (n : ℤ) (m : ℤ) (op U) a b }

/-- Restriction of graded local sections, as an additive homomorphism. -/
private noncomputable def sectionRestrictAddHom (s : Situation.{u}) (U V : s.base.Opens)
    (h : U ≤ V) : s.sectionRing V →+ s.sectionRing U :=
  DirectSum.toAddMonoid fun n ↦
    (DirectSum.of (s.sectionPieces U) n).comp
      { toFun := fun a ↦ (s.algebra.piece (n : ℤ)).val.map (homOfLE h).op a
        map_zero' := map_zero _
        map_add' := fun a b ↦ map_add _ a b }

section

attribute [local instance] sectionGCommRing

/-- The structure-sheaf map into the graded local sections, through the unit in degree zero. -/
private noncomputable def sectionBaseRingHom (s : Situation.{u}) (U : s.base.Opens) :
    s.base.ringCatSheaf.obj.obj (op U) →+* s.sectionRing U := by
  let e : s.sectionPieces U 0 := s.algebra.one.eval (op U)
  have hone (t : s.base.ringCatSheaf.obj.obj (op U)) :
      (s.algebra.mul 0 0).app (op U) e (t • e) = t • e := by
    simpa [e] using eq_of_heq (s.algebra.one_mul 0 (op U) (t • e))
  have hscalar (r t : s.base.ringCatSheaf.obj.obj (op U)) :
      sectionMul s U (r • e) (t • e) = (r * t) • e := by
    change (s.algebra.mul 0 0).app (op U) (r • e) (t • e) = _
    rw [(s.algebra.mul 0 0).map_smul_left, hone, smul_smul]
  exact
    { toFun := fun r ↦ DirectSum.of (s.sectionPieces U) 0 (r • e)
      map_zero' := by simp
      map_add' := by intro r t; simp [add_smul]
      map_one' := by
        change DirectSum.of (s.sectionPieces U) 0 (1 • e) =
          DirectSum.of (s.sectionPieces U) 0 e
        simp
      map_mul' := by
        intro r t
        rw [DirectSum.of_mul_of]
        change DirectSum.of (s.sectionPieces U) 0 ((r * t) • e) =
          DirectSum.of (s.sectionPieces U) 0 (sectionMul s U (r • e) (t • e))
        congr 1
        exact (hscalar r t).symm }

/-- Restriction of graded local sections along an inclusion of opens, as a ring map. -/
private noncomputable def sectionRestrictRingHom (s : Situation.{u}) (U V : s.base.Opens)
    (h : U ≤ V) : s.sectionRing V →+* s.sectionRing U := by
  let : DirectSum.GSemiring (s.sectionPieces U) := (sectionGCommRing s U).toGRing.toGSemiring
  let : DirectSum.GSemiring (s.sectionPieces V) := (sectionGCommRing s V).toGRing.toGSemiring
  let f := sectionRestrictAddHom s U V h
  exact
    { toFun := f
      map_zero' := f.map_zero
      map_add' := f.map_add
      map_one' := by
        simp only [DirectSum.one_def, f, sectionRestrictAddHom, DirectSum.toAddMonoid_of,
          AddMonoidHom.comp_apply, AddMonoidHom.coe_mk]
        exact congrArg (DirectSum.of (s.sectionPieces U) 0)
          (s.algebra.one.property (homOfLE h).op)
      map_mul' := by
        rw [f.map_mul_iff]
        refine DirectSum.addHom_ext' (fun n ↦ AddMonoidHom.ext (fun a ↦ ?_))
        refine DirectSum.addHom_ext' (fun m ↦ AddMonoidHom.ext (fun b ↦ ?_))
        change f (DirectSum.of (s.sectionPieces V) n a *
            DirectSum.of (s.sectionPieces V) m b) =
          f (DirectSum.of (s.sectionPieces V) n a) *
            f (DirectSum.of (s.sectionPieces V) m b)
        simp only [f, sectionRestrictAddHom, DirectSum.toAddMonoid_of,
          AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, DirectSum.of_mul_of]
        apply congrArg (DirectSum.of (s.sectionPieces U) (n + m))
        change (s.algebra.piece ((n + m : ℕ) : ℤ)).val.map (homOfLE h).op
            (sectionMul s V a b) =
          sectionMul s U
            ((s.algebra.piece (n : ℤ)).val.map (homOfLE h).op a)
            ((s.algebra.piece (m : ℤ)).val.map (homOfLE h).op b)
        simpa [sectionPieces, sectionMul] using
          ((s.algebra.mul (n : ℤ) (m : ℤ)).naturality (homOfLE h).op a b) }

/-- On a homogeneous section, restriction is the restriction in that homogeneous piece. -/
private lemma sectionRestrictRingHom_of (s : Situation.{u}) (U V : s.base.Opens) (h : U ≤ V)
    (n : ℕ) (a : s.sectionPieces V n) :
    sectionRestrictRingHom s U V h (DirectSum.of (s.sectionPieces V) n a) =
      DirectSum.of (s.sectionPieces U) n
        ((s.algebra.piece (n : ℤ)).val.map (homOfLE h).op a) := by
  change sectionRestrictAddHom s U V h (DirectSum.of (s.sectionPieces V) n a) =
    DirectSum.of (s.sectionPieces U) n ((s.algebra.piece (n : ℤ)).val.map (homOfLE h).op a)
  exact DirectSum.toAddMonoid_of _ n a

/-- Restriction of graded local sections is compatible with the structure-sheaf maps. -/
private lemma sectionRestrictRingHom_sectionBaseRingHom (s : Situation.{u})
    (U V : s.base.Opens) (h : U ≤ V) (r : s.base.ringCatSheaf.obj.obj (op V)) :
    sectionRestrictRingHom s U V h (sectionBaseRingHom s V r) =
      sectionBaseRingHom s U (s.base.ringCatSheaf.obj.map (homOfLE h).op r) := by
  change sectionRestrictAddHom s U V h
      (DirectSum.of (s.sectionPieces V) 0 (r • s.algebra.one.eval (op V))) =
    DirectSum.of (s.sectionPieces U) 0
      ((s.base.ringCatSheaf.obj.map (homOfLE h).op r) • s.algebra.one.eval (op U))
  simp only [sectionRestrictAddHom, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mk]
  apply congrArg (DirectSum.of (s.sectionPieces U) 0)
  change (s.algebra.piece (0 : ℤ)).val.map (homOfLE h).op
      (r • s.algebra.one.eval (op V)) =
    (s.base.ringCatSheaf.obj.map (homOfLE h).op r) • s.algebra.one.eval (op U)
  have hone : (s.algebra.piece (0 : ℤ)).val.map (homOfLE h).op
      (s.algebra.one.eval (op V)) = s.algebra.one.eval (op U) :=
    s.algebra.one.property (homOfLE h).op
  have hsmul := (s.algebra.piece 0).val.map_smul (homOfLE h).op r
    (s.algebra.one.eval (op V))
  rw [hone] at hsmul
  convert hsmul using 1
  rfl

/-- The canonical nonnegatively graded rings of local sections of a quasi-coherent graded algebra,
with their structure-sheaf maps and restriction maps. -/
@[stacks 01NN "graded rings of local sections"]
theorem sectionRingStructure_exists (s : Situation.{u}) :
    Nonempty (s.SectionRingStructure) := by
  classical
  refine ⟨{
    gradedRing := sectionGCommRing s
    mul_homogeneous := fun _ _ _ _ _ ↦ HEq.rfl
    one_homogeneous := fun _ ↦ rfl
    baseMap := sectionBaseRingHom s
    baseMap_apply := fun _ _ ↦ rfl
    restrict := sectionRestrictRingHom s
    restrict_of := sectionRestrictRingHom_of s
    restrict_id := fun U ↦ by
      let : DirectSum.GSemiring (s.sectionPieces U) := (sectionGCommRing s U).toGRing.toGSemiring
      refine DirectSum.ringHom_ext fun n a ↦ (sectionRestrictRingHom_of s U U le_rfl n a).trans ?_
      exact congrArg _ (congr($((s.algebra.piece (n : ℤ)).val.presheaf.map_id (op U)) a))
    restrict_comp := fun U V W hUV hVW ↦ by
      let : DirectSum.GSemiring (s.sectionPieces U) := (sectionGCommRing s U).toGRing.toGSemiring
      let : DirectSum.GSemiring (s.sectionPieces V) := (sectionGCommRing s V).toGRing.toGSemiring
      let : DirectSum.GSemiring (s.sectionPieces W) := (sectionGCommRing s W).toGRing.toGSemiring
      refine DirectSum.ringHom_ext fun n a ↦ (sectionRestrictRingHom_of s U W _ n a).trans
        (.trans ?_ ((congrArg (sectionRestrictRingHom s U V hUV)
          (sectionRestrictRingHom_of s V W hVW n a)).trans
            (sectionRestrictRingHom_of s U V hUV n _)).symm)
      exact congrArg _ (congr($((s.algebra.piece (n : ℤ)).val.presheaf.map_comp
        (homOfLE hVW).op (homOfLE hUV).op) a))
    restrict_baseMap := sectionRestrictRingHom_sectionBaseRingHom s }⟩

end

/-- The section-ring operations selected by their homogeneous formulas. -/
noncomputable def sectionRingStructure (s : Situation.{u}) : s.SectionRingStructure :=
  Classical.choice (sectionRingStructure_exists s)

/-- The graded commutative ring structure on the homogeneous sections over `U`, taken from
`sectionRingStructure`. -/
noncomputable instance sectionRingGradedRing (s : Situation.{u}) (U : s.base.Opens) :
    DirectSum.GCommRing (s.sectionPieces U) :=
  (sectionRingStructure s).gradedRing U

/-- The canonical map from the structure-sheaf sections to the graded section ring. -/
noncomputable def sectionRingBaseMap (s : Situation.{u}) (U : s.base.Opens) :
    s.base.ringCatSheaf.obj.obj (op U) →+* s.sectionRing U :=
  (sectionRingStructure s).baseMap U

/-- Restriction of graded sections along an inclusion of opens. -/
noncomputable def sectionRingRestrict (s : Situation.{u}) (U V : s.base.Opens)
    (h : U ≤ V) : s.sectionRing V →+* s.sectionRing U :=
  (sectionRingStructure s).restrict U V h

/-- The degree-`n` homogeneous component of a section ring. -/
noncomputable def sectionRingGrading (s : Situation.{u}) (U : s.base.Opens) (n : ℕ) :
    AddSubgroup (s.sectionRing U) :=
  (DirectSum.of (s.sectionPieces U) n).range

/-- The section ring is internally graded by its homogeneous summands. -/
noncomputable instance sectionRingGradingGradedRing (s : Situation.{u})
    (U : s.base.Opens) : GradedRing (s.sectionRingGrading U) where
  toDecomposition := sectionRingDecomposition s U
  one_mem := ⟨_, (DirectSum.one_def _).symm⟩
  mul_mem := by
    rintro n m a b ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨_, (DirectSum.of_mul_of (A := s.sectionPieces U) a b).symm⟩

end Situation

end DCAG.RelativeProj
