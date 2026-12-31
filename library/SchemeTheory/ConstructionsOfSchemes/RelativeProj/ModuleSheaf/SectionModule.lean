/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/ModuleSheaf/SectionModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.ReduceModChar
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjModuleRestriction
public import SchemeTheory.ConstructionsOfSchemes.Constructions.RelativeProjSectionRings
public import SchemeTheory.ConstructionsOfSchemes.GradedLocalization.ModuleMaps

/-!
# The graded module of sections of a graded module

A `DCAG.RelativeProj.Situation` is a scheme `S` with a quasi-coherent commutative graded
algebra `𝒜`.  For an open `U` of `S`, write `𝒜(U)` for its graded ring of sections.  A graded module
`ℳ` over `𝒜` is a `SheafOfModules.LeftGradedModule`.  For an open `U`, the direct sum `ℳ(U)` of the
sections of its pieces is a graded `𝒜(U)`-module, and restriction is semilinear.

## Main definitions

* `DCAG.RelativeProj.Situation.sectionModule`: the module `ℳ(U)`.
* `DCAG.RelativeProj.Situation.sectionModuleGrading`: its grading.
* `DCAG.RelativeProj.Situation.sectionModuleRestrictₛₗ`: the restriction map `ℳ(V) → ℳ(U)`.

## Main results

* `DCAG.RelativeProj.Situation.sectionModuleGmodule`: the pieces form a graded module over those of
  `𝒜(U)`.
* `DCAG.RelativeProj.Situation.sectionModuleRestrict_comp`: restriction is functorial.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 0FQZ](https://stacks.math.columbia.edu/tag/0FQZ)
* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite DirectSum
open scoped DCAG.GradedLocalization

universe u

namespace DCAG.RelativeProj.Situation

variable {s : Situation.{u}} (ℳ : SheafOfModules.LeftGradedModule s.algebra)

section Sections

variable (U : s.base.Opens)

/-- The sections over `U` of the piece of degree `n` of `ℳ`. -/
abbrev sectionModulePieces (n : ℤ) : Type u := (ℳ.piece n).val.obj (op U)

/-- The graded module `ℳ(U)`: the direct sum of the sections over `U` of the pieces of `ℳ`. -/
abbrev sectionModule : Type u := ⨁ n : ℤ, sectionModulePieces ℳ U n

/-- The action of homogeneous sections of `𝒜` on those of `ℳ`. -/
noncomputable instance sectionModuleGSMul :
    GradedMonoid.GSMul (s.sectionPieces U) (sectionModulePieces ℳ U) :=
  ⟨fun {i j} a x ↦ ℳ.smul (i : ℤ) j (op U) a x⟩

/-- The action of homogeneous sections of `𝒜` on those of `ℳ` is `ℳ.smul`. -/
theorem sectionModuleGSMul_def {i : ℕ} {j : ℤ} (a : s.sectionPieces U i)
    (x : sectionModulePieces ℳ U j) :
    (GradedMonoid.GSMul.smul a x : sectionModulePieces ℳ U (i +ᵥ j)) =
      ℳ.smul (i : ℤ) j (op U) a x := rfl

/-- The product of two homogeneous sections in `𝒜(U)` is their product in `𝒜`. -/
private theorem sectionPieces_mul_eq {i j : ℕ} (a : s.sectionPieces U i)
    (b : s.sectionPieces U j) :
    GradedMonoid.GMul.mul a b = (s.algebra.mul (i : ℤ) (j : ℤ)).app (op U) a b :=
  eq_of_heq ((sectionRingStructure s).mul_homogeneous U i j a b)

/-- The homogeneous sections of `ℳ` over `U` form a graded module over those of `𝒜`. -/
noncomputable instance sectionModuleGmodule :
    DirectSum.Gmodule (s.sectionPieces U) (sectionModulePieces ℳ U) :=
  { sectionModuleGSMul ℳ U with
    one_smul := fun x ↦ Sigma.ext (Int.zero_add x.1) (by
      change ℳ.smul ((0 : ℕ) : ℤ) x.1 (op U)
          (GradedMonoid.GOne.one : s.sectionPieces U 0) x.2 ≍ x.2
      rw [(sectionRingStructure s).one_homogeneous U]
      exact ℳ.one_smul x.1 (op U) x.2)
    mul_smul := fun a a' x ↦
      Sigma.ext (show ((a.1 + a'.1 : ℕ) : ℤ) + x.1 = (a.1 : ℤ) + ((a'.1 : ℤ) + x.1) by
        push_cast
        ring) (by
      change ℳ.smul ((a.1 + a'.1 : ℕ) : ℤ) x.1 (op U)
          (GradedMonoid.GMul.mul a.2 a'.2) x.2 ≍
        ℳ.smul (a.1 : ℤ) ((a'.1 : ℤ) + x.1) (op U) a.2
          (ℳ.smul (a'.1 : ℤ) x.1 (op U) a'.2 x.2)
      rw [sectionPieces_mul_eq]
      exact ℳ.mul_smul (a.1 : ℤ) (a'.1 : ℤ) x.1 (op U) a.2 a'.2 x.2)
    smul_add := fun _ _ _ ↦ map_add _ _ _
    smul_zero := fun _ ↦ map_zero _
    add_smul := fun _ _ _ ↦ by rw [sectionModuleGSMul_def, map_add]; rfl
    zero_smul := fun _ ↦ by rw [sectionModuleGSMul_def, map_zero]; rfl }

/-- The direct sum `ℳ(U)` is a module over `𝒜(U)`. -/
noncomputable instance sectionModuleModule :
    Module (s.sectionRing U) (sectionModule ℳ U) :=
  inferInstance

/-- The action of `𝒜(U)` on `ℳ(U)` is `ℳ.smul` on homogeneous sections. -/
theorem sectionModule_of_smul_of {i : ℕ} {j : ℤ} (a : s.sectionPieces U i)
    (x : sectionModulePieces ℳ U j) :
    DirectSum.of (s.sectionPieces U) i a • DirectSum.of (sectionModulePieces ℳ U) j x =
      DirectSum.of (sectionModulePieces ℳ U) ((i : ℤ) + j) (ℳ.smul (i : ℤ) j (op U) a x) :=
  DirectSum.Gmodule.of_smul_of _ _ a x

/-- The elements of degree `n` of `ℳ(U)`, as an additive subgroup. -/
noncomputable abbrev sectionModuleGrading (n : ℤ) : AddSubgroup (sectionModule ℳ U) :=
  (DirectSum.of (sectionModulePieces ℳ U) n).range

/-- A section of the piece of degree `n` has degree `n` in `ℳ(U)`. -/
theorem mem_sectionModuleGrading_of {n : ℤ} (x : sectionModulePieces ℳ U n) :
    DirectSum.of (sectionModulePieces ℳ U) n x ∈ sectionModuleGrading ℳ U n := ⟨x, rfl⟩

/-- The decomposition of `ℳ(U)` into its homogeneous parts. -/
@[instance_reducible]
noncomputable def sectionModuleDecomposition :
    DirectSum.Decomposition (sectionModuleGrading ℳ U) := by
  let d : sectionModule ℳ U →+ ⨁ n : ℤ, sectionModuleGrading ℳ U n :=
    DirectSum.toAddMonoid fun n ↦
      (DirectSum.of (fun n ↦ sectionModuleGrading ℳ U n) n).comp
        (DirectSum.of (sectionModulePieces ℳ U) n).rangeRestrict
  refine DirectSum.Decomposition.ofAddHom _ d ?_ ?_
  · exact DirectSum.addHom_ext fun n x ↦ by simp [d]
  · apply DirectSum.addHom_ext
    rintro n ⟨_, a, rfl⟩
    exact (congrArg d (DirectSum.coeAddMonoidHom_of _ n _)).trans
      (DirectSum.toAddMonoid_of _ n a)

/-- The action of `𝒜(U)` on `ℳ(U)` adds degrees. -/
instance sectionModuleGradedSMul :
    SetLike.GradedSMul (s.sectionRingGrading U) (sectionModuleGrading ℳ U) where
  smul_mem := by
    rintro i j a x ⟨a, rfl⟩ ⟨x, rfl⟩
    exact ⟨_, (DirectSum.Gmodule.of_smul_of _ _ a x).symm⟩

end Sections

section Restriction

variable {U V : s.base.Opens}

/-- Restriction of sections of the piece of degree `n`. -/
noncomputable def sectionModuleRestrictPiece (h : U ≤ V) (n : ℤ) :
    sectionModulePieces ℳ V n →+ sectionModulePieces ℳ U n where
  toFun := (ℳ.piece n).val.map (homOfLE h).op
  map_zero' := map_zero _
  map_add' := map_add _

/-- The map `sectionModuleRestrictPiece ℳ h n` is the restriction map of the piece of degree `n`. -/
theorem sectionModuleRestrictPiece_apply (h : U ≤ V) (n : ℤ)
    (x : sectionModulePieces ℳ V n) :
    sectionModuleRestrictPiece ℳ h n x = (ℳ.piece n).val.map (homOfLE h).op x := rfl

/-- The restriction map `ℳ(V) → ℳ(U)`, as an additive map. -/
noncomputable def sectionModuleRestrict (h : U ≤ V) :
    sectionModule ℳ V →+ sectionModule ℳ U :=
  DirectSum.toAddMonoid fun n ↦
    (DirectSum.of (sectionModulePieces ℳ U) n).comp (sectionModuleRestrictPiece ℳ h n)

/-- On a homogeneous section, the map `ℳ(V) → ℳ(U)` is restriction. -/
theorem sectionModuleRestrict_of (h : U ≤ V) {n : ℤ} (x : sectionModulePieces ℳ V n) :
    sectionModuleRestrict ℳ h (DirectSum.of (sectionModulePieces ℳ V) n x) =
      DirectSum.of (sectionModulePieces ℳ U) n (sectionModuleRestrictPiece ℳ h n x) :=
  DirectSum.toAddMonoid_of _ n x

/-- The map `ℳ(V) → ℳ(U)` preserves degrees. -/
theorem sectionModuleRestrict_mem_grading (h : U ≤ V) {n : ℤ}
    {z : sectionModule ℳ V} (hz : z ∈ sectionModuleGrading ℳ V n) :
    sectionModuleRestrict ℳ h z ∈ sectionModuleGrading ℳ U n := by
  obtain ⟨x, rfl⟩ := hz
  exact ⟨_, (sectionModuleRestrict_of ℳ h x).symm⟩

/-- The map `ℳ(V) → ℳ(U)` is semilinear over `𝒜(V) → 𝒜(U)`. -/
theorem sectionModuleRestrict_smul (h : U ≤ V) (w : s.sectionRing V)
    (z : sectionModule ℳ V) :
    sectionModuleRestrict ℳ h (w • z) =
      s.sectionRingRestrict U V h w • sectionModuleRestrict ℳ h z := by
  induction w using DirectSum.induction_on with
  | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
  | of i a =>
    induction z using DirectSum.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | of j x =>
      refine ((congrArg (sectionModuleRestrict ℳ h)
        (sectionModule_of_smul_of ℳ V a x)).trans
        ((sectionModuleRestrict_of ℳ h (ℳ.smul (i : ℤ) j (op V) a x)).trans
          ((congrArg (DirectSum.of (sectionModulePieces ℳ U) ((i : ℤ) + j))
            (ℳ.smul_naturality (i : ℤ) j (homOfLE h).op a x)).trans
            (sectionModule_of_smul_of ℳ U _ _).symm))).trans ?_
      exact congrArg₂ (· • ·) ((sectionRingStructure s).restrict_of U V h i a).symm
        (sectionModuleRestrict_of ℳ h x).symm
    | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, smul_add]
  | add w w' hw hw' => rw [add_smul, map_add, hw, hw', map_add, add_smul]

/-- The restriction map `ℳ(V) → ℳ(U)`, as a semilinear map over `𝒜(V) → 𝒜(U)`. -/
noncomputable def sectionModuleRestrictₛₗ (h : U ≤ V) :
    sectionModule ℳ V →ₛₗ[s.sectionRingRestrict U V h] sectionModule ℳ U where
  toFun := sectionModuleRestrict ℳ h
  map_add' := map_add _
  map_smul' := sectionModuleRestrict_smul ℳ h

/-- The semilinear restriction map is `sectionModuleRestrict`. -/
theorem sectionModuleRestrictₛₗ_apply (h : U ≤ V) (z : sectionModule ℳ V) :
    sectionModuleRestrictₛₗ ℳ h z = sectionModuleRestrict ℳ h z := rfl

end Restriction

/-- Restriction from `W` to `U` is restriction to `V` followed by restriction to `U`. -/
theorem sectionModuleRestrict_comp {U V W : s.base.Opens} (hUV : U ≤ V) (hVW : V ≤ W) :
    sectionModuleRestrict ℳ (hUV.trans hVW) =
      (sectionModuleRestrict ℳ hUV).comp (sectionModuleRestrict ℳ hVW) := by
  refine DirectSum.addHom_ext fun n x ↦ ?_
  rw [sectionModuleRestrict_of ℳ, AddMonoidHom.coe_comp, Function.comp_apply,
    sectionModuleRestrict_of ℳ, sectionModuleRestrict_of ℳ]
  congr 1
  rw [sectionModuleRestrictPiece_apply ℳ, sectionModuleRestrictPiece_apply ℳ,
    sectionModuleRestrictPiece_apply ℳ, ← PresheafOfModules.map_comp_apply]
  rfl

end DCAG.RelativeProj.Situation
