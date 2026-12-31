/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjShiftedSectionModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistGlobalSections

/-!
# Global sections of the sheaves of the shifts of a graded module

Let `S` be a graded ring, `M` a graded `S`-module and `X = Proj S`.  An element of `M` of
degree `n` is an element of degree zero of the shift `M(n)`, so it gives a global section of the
associated sheaf `M(n)~`.  An element of `S` of degree `i` acts by maps
`Γ(X, M(n)~) → Γ(X, M(i + n)~)`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjShiftedSections.shiftedSectionsComponent`: the group `Γ(X, M(n)~)`.
* `DCAG.AlgebraicGeometry.ProjShiftedSections.homogeneousScalarGlobalSections`: the action of an
  element of degree `i`.
* `DCAG.AlgebraicGeometry.ProjShiftedSections.degreeNToGlobalSections`: the map `Mₙ → Γ(X, M(n)~)`.

## Main results

* `DCAG.AlgebraicGeometry.ProjShiftedSections.homogeneousScalarGlobalSections_apply`: the action is
  multiplication in the localized modules.
* `DCAG.AlgebraicGeometry.ProjShiftedSections.degreeNToGlobalSections_apply`: the section attached
  to `m` has value `m / 1` at every point.
* `DCAG.AlgebraicGeometry.ProjShiftedSections.degreeNToGlobalSections_homogeneousScalar`: the maps
  `Mₙ → Γ(X, M(n)~)` are compatible with the action.

## Implementation notes

The sheaf is that of the shift `M(n)`, not the twist `M~(n)`; for a general graded ring they
differ.

## References

* [Stacks Project, Tag 0AG2](https://stacks.math.columbia.edu/tag/0AG2)
* [Stacks Project, Tag 01MR](https://stacks.math.columbia.edu/tag/01MR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DirectSum
open AlgebraicGeometry.ProjectiveSpectrum.Proj
  (ModuleFiber associatedModuleSheaf associatedModuleSheafSectionsEquiv moduleSections)
open DCAG.AlgebraicGeometry.ProjStalkGlobalSections
  (associatedModuleSheafStalkEquiv_germ degreeZeroToGlobalSections
    degreeZeroToGlobalSections_stalk)
open DCAG.GradedModule (shiftedGrading)
open scoped DCAG.GradedLocalization

namespace DCAG.AlgebraicGeometry.ProjShiftedSections

universe u v w t

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

/-- The natural numbers act on `ℤ` by translation. -/
local instance instAddActionNatIntShifted : AddAction ℕ ℤ where
  toVAdd := inferInstance
  add_vadd i j n := by
    change ((i + j : ℕ) : ℤ) + n = (i : ℤ) + ((j : ℤ) + n)
    rw [Nat.cast_add, Int.add_assoc]
  zero_vadd n := Int.zero_add n

variable {S : Type u} {M : Type v} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
  [SetLike τ M] [AddSubgroupClass τ M] (ℳ : ℤ → τ) [Decomposition ℳ]
  [SetLike.GradedSMul 𝒮 ℳ]

/-- The global sections of the sheaf associated to the shift `M(n)`. -/
abbrev shiftedSectionsComponent (n : ℤ) : Type _ :=
  (associatedModuleSheaf 𝒮 (shiftedGrading ℳ n)).val.obj (op ⊤)

/-- Multiplication by an element `a` of degree `i`, as a map
`Γ(Proj 𝒮, M(n)~) → Γ(Proj 𝒮, M(i + n)~)`: a section that is locally `m / s` goes to the section
that is locally `a • m / s`. -/
noncomputable def homogeneousScalarGlobalSections (i : ℕ) (n : ℤ)
    (a : 𝒮 i) :
    shiftedSectionsComponent 𝒮 ℳ n → shiftedSectionsComponent 𝒮 ℳ ((i : ℤ) + n) := by
  let e₁ := associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading ℳ n) ⊤
  let e₂ := associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading ℳ ((i : ℤ) + n)) ⊤
  intro s
  refine e₂.symm.toFun ⟨fun x ↦ (a : S) • (e₁.toFun s).1 x, ?_⟩
  intro x
  obtain ⟨U, hxU, iU, k, m, d, hm, hd, hden, hrep⟩ := (e₁.toFun s).2 x
  have hsm := SetLike.GradedSMul.smul_mem (A := 𝒮)
    (B := shiftedGrading ℳ n) a.2 hm
  change (a : S) • m ∈ ℳ (((i : ℤ) + (k : ℤ)) + n) at hsm
  refine ⟨U, hxU, iU, k, (a : S) • m, d, ?_, hd, hden, ?_⟩
  · have hidx : ((i : ℤ) + (k : ℤ)) + n =
        (k : ℤ) + ((i : ℤ) + n) := by lia
    rw [hidx] at hsm
    exact hsm
  · intro y
    change (a : S) • (e₁.toFun s).1 (iU y) = _
    have hy := hrep y
    change (e₁.toFun s).1 (iU y) = _ at hy
    rw [hy]
    have hypt : (iU y).1 = y.1 := rfl
    change (a : S) • LocalizedModule.mk m
        (⟨d, by simpa [hypt] using hden y⟩ :
          (iU y).1.asHomogeneousIdeal.toIdeal.primeCompl) = _
    rw [← algebraMap_smul (Localization (iU y).1.asHomogeneousIdeal.toIdeal.primeCompl)]
    rw [← Localization.mk_algebraMap (A := S) (a : S)]
    rw [LocalizedModule.mk_smul_mk]
    simp

/-- Two global sections of `M(k)~` are equal if their values at all points are. -/
private theorem shifted_sections_ext (ℳ : ℤ → τ) [SetLike.GradedSMul 𝒮 ℳ]
    {k : ℤ} {s t : shiftedSectionsComponent 𝒮 ℳ k}
    (h : ∀ x, ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading ℳ k) ⊤).toFun s).1 x =
      ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading ℳ k) ⊤).toFun t).1 x) :
    s = t :=
  (associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading ℳ k) ⊤).injective
    (Subtype.ext (funext h))

/-- The values of a sum of global sections of `M(k)~` are the sums of the values. -/
private theorem shifted_sections_add_apply (ℳ : ℤ → τ) [SetLike.GradedSMul 𝒮 ℳ]
    {k : ℤ} (s t : shiftedSectionsComponent 𝒮 ℳ k) (x) :
    ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading ℳ k) ⊤).toFun (s + t)).1 x =
      ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading ℳ k) ⊤).toFun s).1 x +
        ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading ℳ k) ⊤).toFun t).1 x :=
  congrArg (fun q ↦ q.1 x)
    ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading ℳ k) ⊤).map_add s t)

omit [Decomposition ℳ] in
/-- The value of `a • s` at a point is `a` times the value of `s`. -/
theorem homogeneousScalarGlobalSections_apply (i : ℕ) (n : ℤ)
    (a : 𝒮 i) (s : shiftedSectionsComponent 𝒮 ℳ n)
    (x : (⊤ : Opens (ProjectiveSpectrum.top 𝒮))) :
    ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading ℳ ((i : ℤ) + n)) ⊤).toFun
      (homogeneousScalarGlobalSections 𝒮 ℳ i n a s)).1 x =
    (a : S) • (((associatedModuleSheafSectionsEquiv 𝒮
      (shiftedGrading ℳ n) ⊤).toFun s).1 x) := rfl

/-- The map `Mₙ → Γ(Proj S, M(n)~)` of [Stacks, Tag 0AG2], the map from degree zero for the shift
`M(n)`. -/
@[stacks 0AG2 "map_degree_n_global_sections", ega "II 3.3.2" "partial, special case"]
noncomputable def degreeNToGlobalSections (n : ℤ) :
    ℳ n →+ shiftedSectionsComponent 𝒮 ℳ n where
  toFun m := degreeZeroToGlobalSections 𝒮 (shiftedGrading ℳ n)
    ⟨m.1, by simpa only [shiftedGrading, zero_add] using m.2⟩
  map_zero' := by
    change degreeZeroToGlobalSections 𝒮 (shiftedGrading ℳ n) 0 = 0
    exact map_zero _
  map_add' m m' := by
    let f := degreeZeroToGlobalSections 𝒮 (shiftedGrading ℳ n)
    let m₀ : ↥(shiftedGrading ℳ n 0) :=
      ⟨m.1, by simpa only [shiftedGrading, zero_add] using m.2⟩
    let m'₀ : ↥(shiftedGrading ℳ n 0) :=
      ⟨m'.1, by simpa only [shiftedGrading, zero_add] using m'.2⟩
    have hm : (⟨(m + m').1, by simpa only [shiftedGrading, zero_add] using
        (m + m').2⟩ : ↥(shiftedGrading ℳ n 0)) = m₀ + m'₀ := by
      apply Subtype.ext
      rfl
    change f (⟨(m + m').1, _⟩ : ↥(shiftedGrading ℳ n 0)) = _
    rw [hm]
    exact map_add f m₀ m'₀

omit [Decomposition ℳ] in
/-- The global section attached to `m` of degree `n` has value `m / 1` at every point. -/
theorem degreeNToGlobalSections_apply (n : ℤ) (m : ℳ n)
    (x : ProjectiveSpectrum.top 𝒮) :
    ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading ℳ n) ⊤).toFun
        (degreeNToGlobalSections 𝒮 ℳ n m)).1 ⟨x, trivial⟩ =
      LocalizedModule.mk m.1 (1 : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
  let m₀ : ↥((shiftedGrading ℳ n) 0) :=
    ⟨m.1, by simpa only [shiftedGrading, Int.zero_add] using m.2⟩
  have hsection :
      ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading ℳ n) ⊤).toFun
        (degreeZeroToGlobalSections 𝒮 (shiftedGrading ℳ n) m₀)).1 ⟨x, by simp⟩ =
        LocalizedModule.mk m.1 (1 : x.asHomogeneousIdeal.toIdeal.primeCompl) :=
    (associatedModuleSheafStalkEquiv_germ 𝒮 (shiftedGrading ℳ n) x ⊤ (by simp)
      (degreeZeroToGlobalSections 𝒮 (shiftedGrading ℳ n) m₀)).symm.trans
      (degreeZeroToGlobalSections_stalk (𝒮 := 𝒮) (shiftedGrading ℳ n) x m₀)
  simpa [degreeNToGlobalSections, m₀, shiftedGrading] using hsection

omit [Decomposition ℳ] in
/-- The global section attached to `a • m` is `a` times the one attached to `m`. -/
theorem degreeNToGlobalSections_homogeneousScalar (i : ℕ) (n : ℤ)
    (a : 𝒮 i) (m : ℳ n) :
    homogeneousScalarGlobalSections 𝒮 ℳ i n a
      (degreeNToGlobalSections 𝒮 ℳ n m) =
      degreeNToGlobalSections 𝒮 ℳ ((i : ℤ) + n)
        ⟨(a : S) • m.1, by
          have h := SetLike.GradedSMul.smul_mem (A := 𝒮) (B := ℳ) a.2 m.2
          simpa only [show (i : ℕ) +ᵥ n = (i : ℤ) + n from rfl] using h⟩ := by
  apply shifted_sections_ext
  intro x
  rw [homogeneousScalarGlobalSections_apply, degreeNToGlobalSections_apply,
    degreeNToGlobalSections_apply,
    ← algebraMap_smul (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl),
    ← Localization.mk_algebraMap (A := S) (a : S), LocalizedModule.mk_smul_mk]
  simp

omit [Decomposition ℳ] in
/-- The action of `a` is additive in the section. -/
theorem homogeneousScalarGlobalSections_add_right (i : ℕ) (n : ℤ) (a : 𝒮 i)
    (s t : shiftedSectionsComponent 𝒮 ℳ n) :
    homogeneousScalarGlobalSections 𝒮 ℳ i n a (s + t) =
      homogeneousScalarGlobalSections 𝒮 ℳ i n a s +
        homogeneousScalarGlobalSections 𝒮 ℳ i n a t := by
  apply shifted_sections_ext
  intro x
  simp only [shifted_sections_add_apply, homogeneousScalarGlobalSections_apply, smul_add]

end DCAG.AlgebraicGeometry.ProjShiftedSections
