/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjShiftedSectionModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.GradedModule
public import Preliminaries.CommutativeAlgebra.DirectSum.RangeGrading
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStructureSheaf
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistGlobalSections
public import SchemeTheory.ConstructionsOfSchemes.ProjSheafFunctoriality.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.GlobalSections
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.Stalk

/-!
# The graded module of shifted global sections on `Proj`

Let `S = ⨁_{d ≥ 0} 𝒮 d` be a nonnegatively graded ring, `M = ⨁_{i ∈ ℤ} 𝒨 i` a graded
`S`-module, and `X = Proj 𝒮`. A homogeneous element of `M` of degree `n` is a degree-zero
element of the shift `M(n)`, hence gives a global section of the sheaf `M(n)~` associated to
`M(n)`. These degreewise maps assemble into a homomorphism of graded `S`-modules

`M ⟶ ⨁_{n ∈ ℤ} Γ(X, M(n)~)`.

The target is graded by the honest groups of global sections, and a homogeneous scalar `a` of
degree `i` sends `Γ(X, M(n)~)` to `Γ(X, M(i + n)~)` by multiplication by `a` in every localized
module fiber: if a section is locally the fraction `m / s` with `m` and `s` homogeneous of
degrees `k + n` and `k`, then `a • m` and `s` are homogeneous of degrees `k + (i + n)` and `k`,
so the pointwise product is again a section of the right sheaf. Those two formulas — the
degreewise map on homogeneous elements and the pointwise scalar action — pin the whole structure
down, and they are what the construction is packaged with.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjShiftedSections.shiftedSectionsComponent`: the group
  `Γ(X, M(n)~)` of global sections of the sheaf associated to the shift `M(n)`.
* `DCAG.AlgebraicGeometry.ProjShiftedSections.homogeneousScalarGlobalSections`: the action of
  a homogeneous element of degree `i` as a map `Γ(X, M(n)~) → Γ(X, M(i + n)~)`.
* `DCAG.AlgebraicGeometry.ProjShiftedSections.degreeNToGlobalSections`: the canonical map
  `𝒨 n → Γ(X, M(n)~)`, as an additive homomorphism; this is the displayed map of Tag 0AG2.

## Main results

* `DCAG.AlgebraicGeometry.ProjShiftedSections.homogeneousScalarGlobalSections_apply`: the
  homogeneous scalar action is pointwise multiplication in the module fibers.
* `DCAG.AlgebraicGeometry.ProjShiftedSections.degreeNToGlobalSections_apply`: the global
  section attached to a homogeneous element of degree `n` has value `m / 1` at every point.
* `DCAG.AlgebraicGeometry.ProjShiftedSections.degreeNToGlobalSections_homogeneousScalar`: the
  degreewise maps are equivariant for the homogeneous scalar actions.
* `DCAG.AlgebraicGeometry.ProjShiftedSections.homogeneousScalarGlobalSections_add_right`,
  `homogeneousScalarGlobalSections_zero_right`,
  `homogeneousScalarGlobalSections_add_left`,
  `homogeneousScalarGlobalSections_zero_left`: bilinearity of the homogeneous scalar action.

## Implementation notes

The target uses the associated sheaf `M(n)~` of the shifted grading, *not* the twist `M̃(n)` of
the associated sheaf. For a general graded ring these two sheaves differ, and only the former is
available with no hypothesis on `𝒮`; the displayed equation of the source is about the former.

The grading of the direct sum is the tautological one, `DirectSum.rangeGrading`, with the
decomposition instance `DirectSum.rangeGradingDecomposition`; it is a family of `ℤ`-submodules
rather than of additive subgroups, which is what the general construction supplies.

The module structure and the map are packaged in a structure together with the equations
characterizing them, as for the graded ring of twisted global sections, rather than exposed as
bare data: a `Module S (⨁ n, Γ(X, M(n)~))` instance is not unique as data, but it is unique once
its homogeneous scalar action is prescribed pointwise on local fractions.

The external graded module `shiftedSectionsGModule` is built degreewise from
`homogeneousScalarGlobalSections`, and **every one of its six laws is proved before the
structure is assembled, with none of them mentioning `GradedMonoid`.** The four bilinearity
laws leave the degree alone and are plain equalities of sections. The unit and associativity
laws do not: each is an equality between elements of `Γ(X, M(k)~)` for two syntactically
different but equal degrees `k`, so each is stated through `cast` along the equality of degrees,
as `homogeneousScalarGlobalSections_one` and `homogeneousScalarGlobalSections_mul`, and
`Sigma.ext` together with `cast_heq` turns it into the heterogeneous equality the corresponding
field asks for. Assembling the six laws inside the structure instance instead makes one command
out of six unrelated pointwise computations over sheaf-valued types, each of which elaborates
comfortably on its own. The bookkeeping lemma `cast_submodule_coe` is general and not part of
the interface of the construction, but it has to be a public declaration: it is named in the
exposed body of `shiftedSectionsGModule`. The `S`-module structure on the direct sum is then
obtained from `DirectSum.Gmodule.module` by restricting scalars along
`DirectSum.decomposeRingEquiv`, and the map out of `M` by composing with
`GradedModule.linearEquiv`.

The action of `ℕ`-degrees on `ℤ`-degrees is the scoped `DCAG.GradedLocalization.instVAddNatInt`,
the one the global-sections map was constructed with; `GradedModule.isModule` and
`GradedModule.linearEquiv` additionally require it to be an `AddAction`, for which Mathlib has no
instance, so one is supplied file-locally here.

## References

* [Stacks Project, Equation 27.9.0.2, Tag 0AG2](https://stacks.math.columbia.edu/tag/0AG2)
* [Stacks Project, Equation 27.10.0.6, Tag 01MR](https://stacks.math.columbia.edu/tag/01MR)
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

/-- Translation of `ℤ` by the natural numbers, as an additive action. Mathlib has no such
instance: the `VAdd ℕ ℤ` of `DCAG.GradedLocalization` is a scoped choice of grading action, and
`GradedModule.isModule` and `GradedModule.linearEquiv` ask for it to be an `AddAction`. -/
local instance : AddAction ℕ ℤ where
  toVAdd := inferInstance
  add_vadd i j n := by
    change ((i + j : ℕ) : ℤ) + n = (i : ℤ) + ((j : ℤ) + n)
    rw [Nat.cast_add, Int.add_assoc]
  zero_vadd n := Int.zero_add n

variable {S : Type u} {M : Type v} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒮 𝒨]

/-- The degree-`n` component of the graded module of shifted global sections: the global
sections of the sheaf associated to the shift `M(n)`. -/
public abbrev shiftedSectionsComponent (n : ℤ) : Type _ :=
  (associatedModuleSheaf 𝒮 (shiftedGrading 𝒨 n)).val.obj (op ⊤)

/-- Multiplication by a homogeneous element of degree `i` on global sections, as a map
`Γ(Proj 𝒮, M(n)~) → Γ(Proj 𝒮, M(i + n)~)`: a local fraction `m / s` of degrees `k + n` and `k`
goes to the local fraction `a • m / s` of degrees `k + (i + n)` and `k`. -/
public noncomputable def homogeneousScalarGlobalSections (i : ℕ) (n : ℤ)
    (a : 𝒮 i) :
    shiftedSectionsComponent 𝒮 𝒨 n → shiftedSectionsComponent 𝒮 𝒨 ((i : ℤ) + n) := by
  let e₁ := associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading 𝒨 n) ⊤
  let e₂ := associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading 𝒨 ((i : ℤ) + n)) ⊤
  intro s
  refine e₂.symm.toFun ⟨fun x => (a : S) • (e₁.toFun s).1 x, ?_⟩
  intro x
  obtain ⟨U, hxU, iU, k, m, d, hm, hd, hden, hrep⟩ := (e₁.toFun s).2 x
  have hsm := SetLike.GradedSMul.smul_mem (A := 𝒮)
    (B := shiftedGrading 𝒨 n) a.2 hm
  change (a : S) • m ∈ 𝒨 (((i : ℤ) + (k : ℤ)) + n) at hsm
  refine ⟨U, hxU, iU, k, (a : S) • m, d, ?_, hd, hden, ?_⟩
  · have hidx : ((i : ℤ) + (k : ℤ)) + n =
        (k : ℤ) + ((i : ℤ) + n) := by omega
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

/-- Two shifted global sections are equal when their values in every module fiber agree. -/
private theorem shifted_sections_ext (𝒨 : ℤ → τ) [SetLike.GradedSMul 𝒮 𝒨]
    {k : ℤ} {s t : shiftedSectionsComponent 𝒮 𝒨 k}
    (h : ∀ x, ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading 𝒨 k) ⊤).toFun s).1 x =
      ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading 𝒨 k) ⊤).toFun t).1 x) :
    s = t :=
  (associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading 𝒨 k) ⊤).injective
    (Subtype.ext (funext h))

/-- The fiber values of a sum of shifted global sections are the sums of the fiber values. -/
private theorem shifted_sections_add_apply (𝒨 : ℤ → τ) [SetLike.GradedSMul 𝒮 𝒨]
    {k : ℤ} (s t : shiftedSectionsComponent 𝒮 𝒨 k) (x) :
    ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading 𝒨 k) ⊤).toFun (s + t)).1 x =
      ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading 𝒨 k) ⊤).toFun s).1 x +
        ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading 𝒨 k) ⊤).toFun t).1 x :=
  congrArg (fun q => q.1 x)
    ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading 𝒨 k) ⊤).map_add s t)

omit [Decomposition 𝒨] in
/-- The homogeneous scalar action is pointwise multiplication in the localized module
fibers. -/
public theorem homogeneousScalarGlobalSections_apply (i : ℕ) (n : ℤ)
    (a : 𝒮 i) (s : shiftedSectionsComponent 𝒮 𝒨 n)
    (x : (⊤ : Opens (ProjectiveSpectrum.top 𝒮))) :
    ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading 𝒨 ((i : ℤ) + n)) ⊤).toFun
      (homogeneousScalarGlobalSections 𝒮 𝒨 i n a s)).1 x =
    (a : S) • (((associatedModuleSheafSectionsEquiv 𝒮
      (shiftedGrading 𝒨 n) ⊤).toFun s).1 x) := rfl

/-- The canonical map from the degree-`n` homogeneous elements of `M` to the global sections of
`M(n)~`, as an additive homomorphism: it is the degree-zero global-sections map of the shift.
This is the map `Mₙ → Γ(Proj(S), M(n)~)` of Tag 0AG2, obtained from the degree-zero map of Tag
0AG1 for the grading of `M(n)` and the identification `M(n)₀ = Mₙ` of
`DCAG.GradedModule.shiftedGrading_zero`. -/
@[stacks 0AG2 "map_degree_n_global_sections", ega "II 3.3.2" "partial, special case"]
public noncomputable def degreeNToGlobalSections (n : ℤ) :
    𝒨 n →+ shiftedSectionsComponent 𝒮 𝒨 n where
  toFun m := degreeZeroToGlobalSections 𝒮 (shiftedGrading 𝒨 n)
    ⟨m.1, by simpa only [shiftedGrading, zero_add] using m.2⟩
  map_zero' := by
    change degreeZeroToGlobalSections 𝒮 (shiftedGrading 𝒨 n) 0 = 0
    exact map_zero _
  map_add' m m' := by
    let f := degreeZeroToGlobalSections 𝒮 (shiftedGrading 𝒨 n)
    let m₀ : ↥(shiftedGrading 𝒨 n 0) :=
      ⟨m.1, by simpa only [shiftedGrading, zero_add] using m.2⟩
    let m'₀ : ↥(shiftedGrading 𝒨 n 0) :=
      ⟨m'.1, by simpa only [shiftedGrading, zero_add] using m'.2⟩
    have hm : (⟨(m + m').1, by simpa only [shiftedGrading, zero_add] using
        (m + m').2⟩ : ↥(shiftedGrading 𝒨 n 0)) = m₀ + m'₀ := by
      apply Subtype.ext
      rfl
    change f (⟨(m + m').1, _⟩ : ↥(shiftedGrading 𝒨 n 0)) = _
    rw [hm]
    exact map_add f m₀ m'₀

omit [Decomposition 𝒨] in
/-- The global section attached to a homogeneous element of degree `n` has value `m / 1` at
every point of `Proj 𝒮`. -/
public theorem degreeNToGlobalSections_apply (n : ℤ) (m : 𝒨 n)
    (x : ProjectiveSpectrum.top 𝒮) :
    ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading 𝒨 n) ⊤).toFun
        (degreeNToGlobalSections 𝒮 𝒨 n m)).1 ⟨x, trivial⟩ =
      LocalizedModule.mk m.1 (1 : x.asHomogeneousIdeal.toIdeal.primeCompl) := by
  let m₀ : ↥((shiftedGrading 𝒨 n) 0) :=
    ⟨m.1, by simpa only [shiftedGrading, Int.zero_add] using m.2⟩
  have hsection :
      ((associatedModuleSheafSectionsEquiv 𝒮 (shiftedGrading 𝒨 n) ⊤).toFun
        (degreeZeroToGlobalSections 𝒮 (shiftedGrading 𝒨 n) m₀)).1 ⟨x, by simp⟩ =
        LocalizedModule.mk m.1 (1 : x.asHomogeneousIdeal.toIdeal.primeCompl) :=
    (associatedModuleSheafStalkEquiv_germ 𝒮 (shiftedGrading 𝒨 n) x ⊤ (by simp)
      (degreeZeroToGlobalSections 𝒮 (shiftedGrading 𝒨 n) m₀)).symm.trans
      (degreeZeroToGlobalSections_stalk (𝒮 := 𝒮) (𝒨 := shiftedGrading 𝒨 n) x m₀)
  simpa [degreeNToGlobalSections, m₀, shiftedGrading] using hsection

omit [Decomposition 𝒨] in
/-- The degreewise maps are equivariant: the global section of a homogeneous multiple `a • m` is
the homogeneous scalar action of `a` on the global section of `m`. -/
public theorem degreeNToGlobalSections_homogeneousScalar (i : ℕ) (n : ℤ)
    (a : 𝒮 i) (m : 𝒨 n) :
    homogeneousScalarGlobalSections 𝒮 𝒨 i n a
      (degreeNToGlobalSections 𝒮 𝒨 n m) =
      degreeNToGlobalSections 𝒮 𝒨 ((i : ℤ) + n)
        ⟨(a : S) • m.1, by
          have h := SetLike.GradedSMul.smul_mem (A := 𝒮) (B := 𝒨) a.2 m.2
          simpa only [show (i : ℕ) +ᵥ n = (i : ℤ) + n from rfl] using h⟩ := by
  apply shifted_sections_ext
  intro x
  rw [homogeneousScalarGlobalSections_apply, degreeNToGlobalSections_apply,
    degreeNToGlobalSections_apply,
    ← algebraMap_smul (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl),
    ← Localization.mk_algebraMap (A := S) (a : S), LocalizedModule.mk_smul_mk]
  simp

omit [Decomposition 𝒨] in
/-- The homogeneous scalar action is additive in the section. -/
public theorem homogeneousScalarGlobalSections_add_right (i : ℕ) (n : ℤ) (a : 𝒮 i)
    (s t : shiftedSectionsComponent 𝒮 𝒨 n) :
    homogeneousScalarGlobalSections 𝒮 𝒨 i n a (s + t) =
      homogeneousScalarGlobalSections 𝒮 𝒨 i n a s +
        homogeneousScalarGlobalSections 𝒮 𝒨 i n a t := by
  apply shifted_sections_ext
  intro x
  simp only [shifted_sections_add_apply, homogeneousScalarGlobalSections_apply, smul_add]

end DCAG.AlgebraicGeometry.ProjShiftedSections

end
