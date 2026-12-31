/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/InternalHomShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomFunctor
public import Preliminaries.DifferentialGradedAlgebra.Module.InternalHomPresentation
public import Preliminaries.Tags.StacksAttribute

/-!
# The internal hom and shifts

For every pair of presentations of `Hom^•_B(N, P)` and `Hom^•_B(N, P[k])` as right differential
graded `A`-modules there is a unique isomorphism `Hom^•_B(N, P)[k] ≅ Hom^•_B(N, P[k])` under which
corresponding elements are the same homogeneous maps on `N`.

## Main definitions

* `DifferentialGradedModule.HomModuleData.IsShiftComparison`: the property that characterizes the
  isomorphism
* `DifferentialGradedModule.HomModuleData.shiftComparison`: the isomorphism for a pair of
  presentations
* `DifferentialGradedModule.homPresentationShiftIso`: the isomorphism for the internal hom functor

## Main results

* `DifferentialGradedModule.HomModuleData.shiftComparison_unique`: the uniqueness

## References

* [Stacks Project, Tag 0FQR](https://stacks.math.columbia.edu/tag/0FQR)
* [Stacks Project, Tag 0FQQ](https://stacks.math.columbia.edu/tag/0FQQ)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}
  {N P : DifferentialGradedModule B} {L : BimoduleStructure A B N}

namespace HomModuleData

/-- An element of degree `n + k` of `Hom^•_B(N, P)` and its image in `Hom^•_B(N, P[k])` are the same
map on `N`. -/
def IsShiftComparison (k : ℤ) (H : HomModuleData A B N P L)
    (Hk : HomModuleData A B N (shift P k) L) (φ : shift H.module k ⟶ Hk.module) : Prop :=
  ∀ (n p : ℤ) (f : H.module.grading (n + k)) (x : N.grading p),
    ((Hk.homogeneousEquiv n
        ⟨φ.toFun (f : H.module.M), φ.map_grading n _ f.property⟩).1 x : P.M) =
      (H.homogeneousEquiv (n + k) f).1 x

/-- At most one homomorphism compares the shift of a presentation of `Hom^•_B(N, P)` with a
presentation of `Hom^•_B(N, P[k])`. -/
theorem shiftComparison_unique {k : ℤ} {H : HomModuleData A B N P L}
    {Hk : HomModuleData A B N (shift P k) L} {φ ψ : shift H.module k ⟶ Hk.module}
    (hφ : IsShiftComparison k H Hk φ) (hψ : IsShiftComparison k H Hk ψ) : φ = ψ := by
  apply Hom.ext
  apply LinearMap.ext
  intro x
  induction x using DirectSum.Decomposition.inductionOn (shift H.module k).grading with
  | zero => simp
  | @homogeneous n f =>
    let f' : H.module.grading (n + k) := ⟨f.1, f.property⟩
    have h : (⟨φ.toFun (f' : H.module.M), φ.map_grading n _ f'.property⟩ :
          Hk.module.grading n) =
        ⟨ψ.toFun (f' : H.module.M), ψ.map_grading n _ f'.property⟩ := by
      apply (Hk.homogeneousEquiv n).injective
      exact homogeneousMap_ext fun p x ↦ (hφ n p f' x).trans (hψ n p f' x).symm
    exact congrArg Subtype.val h
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Transport of a Tag 0FQR shift comparison onto an arbitrary pair of presentations, along the
canonical comparisons of presentations. -/
def shiftComparisonOf {k : ℤ} {H₀ : HomModuleData A B N P L}
    {Hk₀ : HomModuleData A B N (shift P k) L} (e : shift H₀.module k ≅ Hk₀.module)
    (H : HomModuleData A B N P L) (Hk : HomModuleData A B N (shift P k) L) :
    shift H.module k ≅ Hk.module :=
  (shiftFunctor A k).mapIso (compare H H₀) ≪≫ e ≪≫ compare Hk₀ Hk

/-- A shift comparison between one pair of presentations, transported along the comparisons of
presentations, is a shift comparison between any other pair. -/
theorem isShiftComparison_shiftComparisonOf {k : ℤ} {H₀ : HomModuleData A B N P L}
    {Hk₀ : HomModuleData A B N (shift P k) L} (e : shift H₀.module k ≅ Hk₀.module)
    (he : IsShiftComparison k H₀ Hk₀ e.hom) (H : HomModuleData A B N P L)
    (Hk : HomModuleData A B N (shift P k) L) :
    IsShiftComparison k H Hk (shiftComparisonOf e H Hk).hom := by
  intro n p f x
  have h1 : (⟨(shiftComparisonOf e H Hk).hom.toFun (f : H.module.M),
        (shiftComparisonOf e H Hk).hom.map_grading n _ f.property⟩ : Hk.module.grading n) =
      ⟨(compareHom Hk₀ Hk).toFun
          (e.hom.toFun ((compareGraded H H₀ (n + k) f : H₀.module.M))),
        (compareHom Hk₀ Hk).map_grading n _
          (e.hom.map_grading n _ (compareGraded H H₀ (n + k) f).property)⟩ := by
    apply Subtype.ext
    change (compareHom Hk₀ Hk).toFun
      (e.hom.toFun ((compareHom H H₀).toFun (f : H.module.M))) = _
    rw [compareHom_apply_grading]
  rw [h1, compareHom_homogeneousEquiv Hk₀ Hk n
      ⟨e.hom.toFun ((compareGraded H H₀ (n + k) f : H₀.module.M)),
        e.hom.map_grading n _ (compareGraded H H₀ (n + k) f).property⟩,
    he n p (compareGraded H H₀ (n + k) f) x]
  exact congrArg (fun g : HomogeneousMap B N P (n + k) ↦ (g.1 : N.M →ₗ[R] P.M) (x : N.M))
    (homogeneousEquiv_compareGraded H H₀ (n + k) f)

/-- The comparison between the `k`-shift of any presentation of `Hom^•_B(N, P)` and any
presentation of `Hom^•_B(N, P[k])`. -/
def shiftComparison (k : ℤ) (H : HomModuleData A B N P L)
    (Hk : HomModuleData A B N (shift P k) L) : shift H.module k ≅ Hk.module :=
  shiftComparisonOf (shiftHomModuleIso A B N P L k).choose_spec.choose_spec.choose H Hk

/-- `shiftComparison k H Hk` has the characterizing property of a shift comparison. -/
theorem isShiftComparison_shiftComparison (k : ℤ) (H : HomModuleData A B N P L)
    (Hk : HomModuleData A B N (shift P k) L) :
    IsShiftComparison k H Hk (shiftComparison k H Hk).hom := by
  refine isShiftComparison_shiftComparisonOf _ ?_ H Hk
  intro n p f x
  exact (shiftHomModuleIso A B N P L k).choose_spec.choose_spec.choose_spec n p f x

end HomModuleData

variable (A B) (N) (L)

/-- The shift comparison for the presentations used by the internal hom functor: the `k`-shift
of `Hom^•_B(N, P)` is canonically isomorphic to `Hom^•_B(N, P[k])`. -/
def homPresentationShiftIso (P : DifferentialGradedModule B) (k : ℤ) :
    shift (homModulePresentation A B N L P).module k ≅
      (homModulePresentation A B N L (shift P k)).module :=
  HomModuleData.shiftComparison k (homModulePresentation A B N L P)
    (homModulePresentation A B N L (shift P k))

/-- An element of `Hom^•_B(N, P)[k]` and its image under `homPresentationShiftIso` are the same map
on `N`. -/
theorem homPresentationShiftIso_apply (P : DifferentialGradedModule B) (k : ℤ) :
    HomModuleData.IsShiftComparison k (homModulePresentation A B N L P)
      (homModulePresentation A B N L (shift P k)) (homPresentationShiftIso A B N L P k).hom :=
  HomModuleData.isShiftComparison_shiftComparison k _ _

end DifferentialGradedModule

end
