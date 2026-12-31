/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjStalkGlobalSections/Stalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.ENatToNat
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStructureSheaf
public import SchemeTheory.ConstructionsOfSchemes.GradedLocalization.ModuleMaps
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The stalk of the sheaf associated to a graded module

Let `𝒮` be a nonnegatively graded ring, `M` a `ℤ`-graded module and `x` a point of `Proj(S)` with
homogeneous prime `p`. The stalk of `M̃` at `x` is the degree-zero part `M₍p₎` of the localization
of `M` at `p` [Stacks, Tag 01M7]. The isomorphism sends the germ of a section to its value at `x`,
and is linear over the stalk of the structure sheaf.

## Main definitions

* `degreeZeroModuleAt`: the module `M₍p₎`.
* `associatedModuleSheafStalk`, `associatedModuleSheafGerm`: the stalk of `M̃`, and germs.
* `associatedModuleSheafStalkEquiv`, `associatedModuleSheafStalkLinearEquiv`: the isomorphism of
  the stalk with `M₍p₎`.

## Main results

* `associatedModuleSheafStalkEquiv_germ`: a germ goes to the value of the section.
* `associatedModuleSheafStalkEquiv_germ_smul`: compatibility with germs of the structure sheaf.

## Implementation notes

The stalk is a colimit of abelian groups and not `TopCat.Presheaf.stalk`, whose universe would tie
the module to the ring.

## References

* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite TopCat DirectSum
open AlgebraicGeometry
open DCAG.GradedLocalization

namespace DCAG.AlgebraicGeometry.ProjStalkGlobalSections

universe u v w t

attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local implicit_reducible] TopCat.Sheaf sheafCompose

variable {S : Type u} {M : Type v} {σ : Type w} {τ : Type t}
  [CommRing S] [AddCommGroup M] [Module S M]
  [SetLike σ S] [AddSubgroupClass σ S] (𝒮 : ℕ → σ) [GradedRing 𝒮]
  [SetLike τ M] [AddSubgroupClass τ M] (𝒨 : ℤ → τ) [Decomposition 𝒨]
  [SetLike.GradedSMul 𝒮 𝒨]

/-- The homogeneous ideal of a point of `Proj(S)` is prime as an ideal of `S`. -/
local instance (x : ProjectiveSpectrum.top 𝒮) : x.asHomogeneousIdeal.toIdeal.IsPrime :=
  x.isPrime

/-- The degree-zero part of the localization of `M` at a point of `Proj(S)`: the `S₍p₎`-submodule
spanned by the fractions `m / s` with `m` and `s` homogeneous of the same degree. -/
noncomputable def degreeZeroModuleAt (x : ProjectiveSpectrum.top 𝒮) :
    letI : Module (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
        (ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) :=
      Module.compHom _ (algebraMap
        (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
        (Localization x.asHomogeneousIdeal.toIdeal.primeCompl))
    Submodule (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
      (ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) := by
  letI : Module (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
      (ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) :=
    Module.compHom _ (algebraMap
      (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
      (Localization x.asHomogeneousIdeal.toIdeal.primeCompl))
  exact Submodule.span (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
    {z | ∃ (d : ℕ) (m : M) (s : x.asHomogeneousIdeal.toIdeal.primeCompl),
      m ∈ 𝒨 (d : ℤ) ∧ (s : S) ∈ 𝒮 d ∧ z = LocalizedModule.mk m s}

/-- The stalk at a point of the sheaf associated to a graded module, as a colimit of abelian groups.
-/
noncomputable def associatedModuleSheafStalk (x : ProjectiveSpectrum.top 𝒮) :
    AddCommGrpCat.{max u v} :=
  CategoryTheory.Limits.colimit
    ((OpenNhds.inclusion x).op ⋙ (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.presheaf)

/-- The germ at `x` of a section of the associated module sheaf over an open neighbourhood of `x`.
-/
noncomputable def associatedModuleSheafGerm
    (x : ProjectiveSpectrum.top 𝒮) (U : Opens (ProjectiveSpectrum.top 𝒮))
    (hx : x ∈ U) (s : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op U)) :
    associatedModuleSheafStalk 𝒮 𝒨 x :=
  CategoryTheory.Limits.colimit.ι
    ((OpenNhds.inclusion x).op ⋙ (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.presheaf)
    (op ⟨U, hx⟩) s

/-- The values at `x` of the sections over the open neighbourhoods of `x`, as a cocone. -/
noncomputable def associatedModuleSheafStalkEvalCocone
    (x : ProjectiveSpectrum.top 𝒮) :
    Limits.Cocone ((OpenNhds.inclusion x).op ⋙
      (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.presheaf) := by
  letI : Module (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
      (ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) :=
    Module.compHom _ (algebraMap
      (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
      (Localization x.asHomogeneousIdeal.toIdeal.primeCompl))
  refine {
    pt := AddCommGrpCat.of (degreeZeroModuleAt 𝒮 𝒨 x)
    ι := {
      app := fun U ↦ AddCommGrpCat.ofHom {
        toFun := fun a ↦ ⟨a.1 ⟨x, U.unop.2⟩, by
          have ha : (ProjectiveSpectrum.Proj.locallyModuleFraction 𝒮 𝒨).pred a.1 := a.property
          obtain ⟨V, hxV, iV, d, m, s, hm, hs, hn, hval⟩ := ha ⟨x, U.unop.2⟩
          have heval : a.1 ⟨x, U.unop.2⟩ =
              LocalizedModule.mk m ⟨s, hn ⟨x, hxV⟩⟩ := by
            simpa using hval ⟨x, hxV⟩
          rw [heval]
          exact Submodule.subset_span ⟨d, m, ⟨s, hn ⟨x, hxV⟩⟩, hm, hs, rfl⟩⟩
        map_zero' := rfl
        map_add' _ _ := rfl
      }
      naturality := by
        intro i j f
        ext a
        rfl
    }
  }

/-- The value at `x`, as an additive map out of the stalk. -/
noncomputable def associatedModuleSheafStalkEval
    (x : ProjectiveSpectrum.top 𝒮) :
    associatedModuleSheafStalk 𝒮 𝒨 x →+ degreeZeroModuleAt 𝒮 𝒨 x :=
  (Limits.colimit.desc
    ((OpenNhds.inclusion x).op ⋙ (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.presheaf)
    (associatedModuleSheafStalkEvalCocone 𝒮 𝒨 x)).hom

omit [Decomposition 𝒨] in
/-- The value of a germ is the value of the section. -/
theorem associatedModuleSheafStalkEval_germ
    (x : ProjectiveSpectrum.top 𝒮) (U : Opens (ProjectiveSpectrum.top 𝒮))
    (hx : x ∈ U) (s : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op U)) :
    ((associatedModuleSheafStalkEval 𝒮 𝒨 x
      (associatedModuleSheafGerm 𝒮 𝒨 x U hx s) : degreeZeroModuleAt 𝒮 𝒨 x) :
      ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) =
      ((ProjectiveSpectrum.Proj.associatedModuleSheafSectionsEquiv 𝒮 𝒨 U).toFun s).1 ⟨x, hx⟩ := by
  have h := congrArg (fun f ↦ f s)
    (Limits.colimit.ι_desc (associatedModuleSheafStalkEvalCocone 𝒮 𝒨 x) (op ⟨U, hx⟩))
  change associatedModuleSheafStalkEval 𝒮 𝒨 x
      (associatedModuleSheafGerm 𝒮 𝒨 x U hx s) = _ at h
  exact congrArg Subtype.val h

omit [Decomposition 𝒨] in
/-- Every element of the stalk is the germ of a section over some open neighbourhood. -/
theorem associatedModuleSheafStalk_exists_germ
    (x : ProjectiveSpectrum.top 𝒮) (z : associatedModuleSheafStalk 𝒮 𝒨 x) :
    ∃ (U : Opens (ProjectiveSpectrum.top 𝒮)) (hx : x ∈ U)
      (s : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op U)),
      associatedModuleSheafGerm 𝒮 𝒨 x U hx s = z := by
  let F := (OpenNhds.inclusion x).op ⋙
    (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.presheaf
  let e := (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit F).coconePointUniqueUpToIso
    (Limits.colimit.isColimit F)
  obtain ⟨U, s, hs⟩ := AddMonCat.FilteredColimits.M.mk_surjective
    (F ⋙ forget₂ AddCommGrpCat AddGrpCat ⋙ forget₂ AddGrpCat AddMonCat) (e.inv z)
  refine ⟨U.unop.1, U.unop.2, s, ?_⟩
  have h := congrArg (fun φ ↦ φ s) (Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
    (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit F) (Limits.colimit.isColimit F) U)
  exact h.symm.trans ((congrArg e.hom hs).trans (e.inv_hom_id_apply z))

omit [Decomposition 𝒨] in
/-- The germ of a restriction of a section is the germ of the section. -/
theorem associatedModuleSheafGerm_res (x : ProjectiveSpectrum.top 𝒮)
    {U V : Opens (ProjectiveSpectrum.top 𝒮)} (i : V ⟶ U) (hx : x ∈ V)
    (s : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op U)) :
    associatedModuleSheafGerm 𝒮 𝒨 x V hx
        ((ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.presheaf.map i.op s) =
      associatedModuleSheafGerm 𝒮 𝒨 x U (i.le hx) s :=
  Limits.colimit.w_apply ((OpenNhds.inclusion x).op ⋙
      (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.presheaf)
    (homOfLE i.le : (⟨V, hx⟩ : OpenNhds x) ⟶ ⟨U, i.le hx⟩).op s

omit [Decomposition 𝒨] in
/-- Two sections with the same value at `x` agree on an open neighbourhood of `x`. -/
private theorem exists_map_eq_map_of_apply_eq (x : ProjectiveSpectrum.top 𝒮)
    {U V : Opens (ProjectiveSpectrum.top 𝒮)} (hxU : x ∈ U) (hxV : x ∈ V)
    (s : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op U))
    (t : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op V))
    (hpoint : s.1 ⟨x, hxU⟩ = t.1 ⟨x, hxV⟩) :
    ∃ (W : Opens (ProjectiveSpectrum.top 𝒮)) (_ : x ∈ W) (i : W ⟶ U) (j : W ⟶ V),
      (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.presheaf.map i.op s =
        (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.presheaf.map j.op t := by
  obtain ⟨Us, hxs, is, -, ms, ss, -, -, hns, hvs⟩ :=
    (show (ProjectiveSpectrum.Proj.locallyModuleFraction 𝒮 𝒨).pred s.1 from s.2) ⟨x, hxU⟩
  obtain ⟨Ut, hxt, it, -, mt, st, -, -, hnt, hvt⟩ :=
    (show (ProjectiveSpectrum.Proj.locallyModuleFraction 𝒮 𝒨).pred t.1 from t.2) ⟨x, hxV⟩
  obtain ⟨q, hcross⟩ := LocalizedModule.mk_eq.mp
    ((hvs ⟨x, hxs⟩).symm.trans (hpoint.trans (hvt ⟨x, hxt⟩)))
  let W := Us ⊓ Ut ⊓ ProjectiveSpectrum.basicOpen 𝒮 (q : S)
  let iWs : W ⟶ Us := homOfLE (inf_le_left.trans inf_le_left)
  let iWt : W ⟶ Ut := homOfLE (inf_le_left.trans inf_le_right)
  refine ⟨W, ⟨⟨hxs, hxt⟩, (ProjectiveSpectrum.mem_basicOpen 𝒮 (q : S) x).2 q.2⟩, iWs ≫ is,
    iWt ≫ it, Subtype.ext (funext fun y ↦ ?_)⟩
  refine (hvs (iWs y)).trans (Eq.trans ?_ (hvt (iWt y)).symm)
  exact LocalizedModule.mk_eq.mpr
    ⟨⟨(q : S), (ProjectiveSpectrum.mem_basicOpen 𝒮 (q : S) y.1).1 y.2.2⟩, hcross⟩

omit [Decomposition 𝒨] in
/-- Two sections with the same value at `x` have the same germ at `x`. -/
theorem associatedModuleSheafGerm_eq_of_apply_eq (x : ProjectiveSpectrum.top 𝒮)
    {U V : Opens (ProjectiveSpectrum.top 𝒮)} (hxU : x ∈ U) (hxV : x ∈ V)
    (s : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op U))
    (t : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op V))
    (hpoint : s.1 ⟨x, hxU⟩ = t.1 ⟨x, hxV⟩) :
    associatedModuleSheafGerm 𝒮 𝒨 x U hxU s = associatedModuleSheafGerm 𝒮 𝒨 x V hxV t := by
  obtain ⟨W, hx, i, j, h⟩ := exists_map_eq_map_of_apply_eq 𝒮 𝒨 x hxU hxV s t hpoint
  rw [← associatedModuleSheafGerm_res 𝒮 𝒨 x i hx s, h, associatedModuleSheafGerm_res]

omit [Decomposition 𝒨] in
/-- An element of the stalk is determined by its value. -/
theorem associatedModuleSheafStalkEval_injective
    (x : ProjectiveSpectrum.top 𝒮) :
    Function.Injective (associatedModuleSheafStalkEval 𝒮 𝒨 x) := by
  intro a b hab
  obtain ⟨U, hxU, s, rfl⟩ := associatedModuleSheafStalk_exists_germ 𝒮 𝒨 x a
  obtain ⟨V, hxV, t, rfl⟩ := associatedModuleSheafStalk_exists_germ 𝒮 𝒨 x b
  refine associatedModuleSheafGerm_eq_of_apply_eq 𝒮 𝒨 x hxU hxV s t ?_
  have heval :
      (((associatedModuleSheafStalkEval 𝒮 𝒨 x)
        (associatedModuleSheafGerm 𝒮 𝒨 x U hxU s) : degreeZeroModuleAt 𝒮 𝒨 x) :
        ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) =
      (((associatedModuleSheafStalkEval 𝒮 𝒨 x)
        (associatedModuleSheafGerm 𝒮 𝒨 x V hxV t) : degreeZeroModuleAt 𝒮 𝒨 x) :
        ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) :=
    congrArg Subtype.val hab
  rwa [associatedModuleSheafStalkEval_germ 𝒮 𝒨 x U hxU s,
    associatedModuleSheafStalkEval_germ 𝒮 𝒨 x V hxV t] at heval

/-- The product of homogeneous elements of degrees `i` and `d` has degree `i + d`. -/
theorem smul_mem_graded_nat {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A]
    [Module R A] {σ' α : Type*} [SetLike σ' R] (𝒜 : ℕ → σ')
    [SetLike α A] (ℳ : ℤ → α) [SetLike.GradedSMul 𝒜 ℳ] {r : R} {a : A} {i d : ℕ}
    (hr : r ∈ 𝒜 i) (ha : a ∈ ℳ (d : ℤ)) :
    r • a ∈ ℳ ((i + d : ℕ) : ℤ) := by
  simpa only [vadd_nat_int, Nat.cast_add] using
    SetLike.GradedSMul.smul_mem (A := 𝒜) (B := ℳ) hr ha

omit [AddSubgroupClass τ M] [Decomposition 𝒨] [SetLike.GradedSMul 𝒮 𝒨] in
/-- A fraction `m / s` with `m` and `s` homogeneous of the same degree lies in the degree-zero part.
-/
theorem mk_mem_degreeZeroModuleAt (x : ProjectiveSpectrum.top 𝒮) (d : ℕ) (m : M)
    (s : x.asHomogeneousIdeal.toIdeal.primeCompl) (hm : m ∈ 𝒨 (d : ℤ)) (hs : (s : S) ∈ 𝒮 d) :
    LocalizedModule.mk m s ∈ degreeZeroModuleAt 𝒮 𝒨 x := by
  let : Module (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
      (ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) :=
    Module.compHom _ (algebraMap
      (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
      (Localization x.asHomogeneousIdeal.toIdeal.primeCompl))
  exact Submodule.subset_span ⟨d, m, s, hm, hs, rfl⟩

omit [Decomposition 𝒨] in
/-- Every element of the degree-zero part is a fraction `m / s` with `m` and `s` homogeneous of the
same degree. -/
theorem exists_mk_of_mem_degreeZeroModuleAt (x : ProjectiveSpectrum.top 𝒮)
    {z : ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x}
    (hz : z ∈ degreeZeroModuleAt 𝒮 𝒨 x) :
    ∃ (d : ℕ) (m : M) (s : x.asHomogeneousIdeal.toIdeal.primeCompl),
      m ∈ 𝒨 (d : ℤ) ∧ (s : S) ∈ 𝒮 d ∧ z = LocalizedModule.mk m s := by
  let : Module (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
      (ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) :=
    Module.compHom _ (algebraMap
      (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
      (Localization x.asHomogeneousIdeal.toIdeal.primeCompl))
  induction hz using Submodule.span_induction with
  | mem z hz => exact hz
  | zero =>
      exact ⟨0, 0, 1, zero_mem _, by simpa using SetLike.one_mem_graded 𝒮,
        (LocalizedModule.zero_mk 1).symm⟩
  | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨d₁, m₁, s₁, hm₁, hs₁, rfl⟩ := h₁
      obtain ⟨d₂, m₂, s₂, hm₂, hs₂, rfl⟩ := h₂
      refine ⟨d₁ + d₂, (s₂ : S) • m₁ + (s₁ : S) • m₂, s₁ * s₂, ?_,
        SetLike.mul_mem_graded hs₁ hs₂, LocalizedModule.mk_add_mk⟩
      have h₁' := smul_mem_graded_nat 𝒮 𝒨 hs₂ hm₁
      rw [add_comm] at h₁'
      exact add_mem h₁' (smul_mem_graded_nat 𝒮 𝒨 hs₁ hm₂)
  | smul a z _ h =>
      obtain ⟨d, m, s, hm, hs, rfl⟩ := h
      refine ⟨a.deg + d, a.num • m, ⟨a.den, a.den_mem⟩ * s, ?_,
        SetLike.mul_mem_graded a.den_mem_deg hs, ?_⟩
      · exact smul_mem_graded_nat 𝒮 𝒨 a.num_mem_deg hm
      · change HomogeneousLocalization.val a • LocalizedModule.mk m s = _
        rw [HomogeneousLocalization.eq_num_div_den, LocalizedModule.mk_smul_mk]

omit [Decomposition 𝒨] in
/-- A fraction `m / s`, with `m` and `s` homogeneous of the same degree, is the value of an element
of the stalk. -/
theorem exists_associatedModuleSheafStalkEval_eq_mk (x : ProjectiveSpectrum.top 𝒮)
    {d : ℕ} {m : M} {s : x.asHomogeneousIdeal.toIdeal.primeCompl}
    (hm : m ∈ 𝒨 (d : ℤ)) (hs : (s : S) ∈ 𝒮 d) :
    ∃ a, ((associatedModuleSheafStalkEval 𝒮 𝒨 x a : degreeZeroModuleAt 𝒮 𝒨 x) :
      ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) = LocalizedModule.mk m s := by
  obtain ⟨e, he, f, hf, hfx⟩ : ∃ (e : ℕ) (_ : 0 < e) (f : S), f ∈ 𝒮 e ∧
      f ∉ x.asHomogeneousIdeal := by
    by_contra h
    push Not at h
    exact x.not_irrelevant_le ((HomogeneousIdeal.irrelevant_le 𝒮).mpr h)
  let g : S := (s : S) * f
  have hg : g ∈ 𝒮 (d + e) := SetLike.mul_mem_graded hs hf
  have hgm : f • m ∈ 𝒨 ((d + e : ℕ) : ℤ) := by
    simpa only [add_comm] using smul_mem_graded_nat 𝒮 𝒨 hf hm
  have hxg : x ∈ ProjectiveSpectrum.basicOpen 𝒮 g :=
    (ProjectiveSpectrum.mem_basicOpen 𝒮 g x).2
      (x.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem s.2 hfx)
  let aFun : ∀ y : ProjectiveSpectrum.basicOpen 𝒮 g,
      ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 y.1 :=
    fun y ↦ LocalizedModule.mk (f • m) ⟨g, y.2⟩
  have haFun : (ProjectiveSpectrum.Proj.locallyModuleFraction 𝒮 𝒨).pred aFun := fun y ↦
    ⟨ProjectiveSpectrum.basicOpen 𝒮 g, y.2, 𝟙 _, d + e, f • m, g, hgm, hg, fun z ↦ z.2,
      fun _ ↦ rfl⟩
  let a : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj
      (.op (ProjectiveSpectrum.basicOpen 𝒮 g)) :=
    ⟨aFun, haFun⟩
  refine ⟨associatedModuleSheafGerm 𝒮 𝒨 x (ProjectiveSpectrum.basicOpen 𝒮 g) hxg a, ?_⟩
  rw [associatedModuleSheafStalkEval_germ 𝒮 𝒨 x
    (ProjectiveSpectrum.basicOpen 𝒮 g) hxg a]
  change aFun ⟨x, hxg⟩ = _
  exact LocalizedModule.mk_eq.mpr ⟨1, by simp only [smul_smul, Submonoid.smul_def, g]⟩

omit [Decomposition 𝒨] in
/-- Every element of the degree-zero part is the value of an element of the stalk. -/
theorem associatedModuleSheafStalkEval_surjective
    (x : ProjectiveSpectrum.top 𝒮) :
    Function.Surjective (associatedModuleSheafStalkEval 𝒮 𝒨 x) := by
  intro z
  obtain ⟨d, m, s, hm, hs, hz⟩ := exists_mk_of_mem_degreeZeroModuleAt 𝒮 𝒨 x z.2
  obtain ⟨a, ha⟩ := exists_associatedModuleSheafStalkEval_eq_mk 𝒮 𝒨 x hm hs
  exact ⟨a, Subtype.ext (ha.trans hz.symm)⟩

/-- The stalk of the sheaf associated to `M` is the degree-zero localization of `M` at the point. -/
@[ega "II 2.5.5"]
noncomputable def associatedModuleSheafStalkEquiv
    (x : ProjectiveSpectrum.top 𝒮) :
    (associatedModuleSheafStalk 𝒮 𝒨 x) ≃+
      degreeZeroModuleAt 𝒮 𝒨 x :=
  AddEquiv.ofBijective (associatedModuleSheafStalkEval 𝒮 𝒨 x)
    ⟨associatedModuleSheafStalkEval_injective 𝒮 𝒨 x,
      associatedModuleSheafStalkEval_surjective 𝒮 𝒨 x⟩

/-- The action of the structure-sheaf stalk on the stalk of the associated module sheaf, transported
from the degree-zero prime localization of the module. -/
noncomputable instance associatedModuleSheafStalkModule
    (x : ProjectiveSpectrum.top 𝒮) :
    Module ((ProjectiveSpectrum.Proj.structureSheaf 𝒮).presheaf.stalk x)
      (associatedModuleSheafStalk 𝒮 𝒨 x) := by
  letI : Module (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
      (associatedModuleSheafStalk 𝒮 𝒨 x) :=
    (associatedModuleSheafStalkEquiv 𝒮 𝒨 x).module _
  exact Module.compHom _ (Proj.stalkIso' 𝒮 x).toRingHom

/-- The isomorphism of the stalk of `M̃` with the degree-zero localization, linear over the stalk of
the structure sheaf. -/
noncomputable def associatedModuleSheafStalkLinearEquiv
    (x : ProjectiveSpectrum.top 𝒮) :
    letI : Module ((ProjectiveSpectrum.Proj.structureSheaf 𝒮).presheaf.stalk x)
        (degreeZeroModuleAt 𝒮 𝒨 x) :=
      Module.compHom _ (Proj.stalkIso' 𝒮 x).toRingHom
    (associatedModuleSheafStalk 𝒮 𝒨 x) ≃ₗ[
      (ProjectiveSpectrum.Proj.structureSheaf 𝒮).presheaf.stalk x]
      degreeZeroModuleAt 𝒮 𝒨 x := by
  letI : Module ((ProjectiveSpectrum.Proj.structureSheaf 𝒮).presheaf.stalk x)
      (degreeZeroModuleAt 𝒮 𝒨 x) :=
    Module.compHom _ (Proj.stalkIso' 𝒮 x).toRingHom
  exact { associatedModuleSheafStalkEquiv 𝒮 𝒨 x with
    map_smul' := by
      intro r m
      simp only [RingHom.id_apply]
      change (associatedModuleSheafStalkEquiv 𝒮 𝒨 x)
        ((associatedModuleSheafStalkEquiv 𝒮 𝒨 x).symm
          ((Proj.stalkIso' 𝒮 x r) • (associatedModuleSheafStalkEquiv 𝒮 𝒨 x m))) =
        (Proj.stalkIso' 𝒮 x r) • (associatedModuleSheafStalkEquiv 𝒮 𝒨 x m)
      simp }

omit [Decomposition 𝒨] in
/-- The isomorphism sends a germ to the value of its section at the point. -/
theorem associatedModuleSheafStalkEquiv_germ
    (x : ProjectiveSpectrum.top 𝒮) (U : Opens (ProjectiveSpectrum.top 𝒮))
    (hx : x ∈ U) (s : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op U)) :
    (((associatedModuleSheafStalkEquiv 𝒮 𝒨 x).toFun
      (associatedModuleSheafGerm 𝒮 𝒨 x U hx s) :
        degreeZeroModuleAt 𝒮 𝒨 x) : ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) =
      ((ProjectiveSpectrum.Proj.associatedModuleSheafSectionsEquiv 𝒮 𝒨 U).toFun s).1 ⟨x, hx⟩ :=
  associatedModuleSheafStalkEval_germ 𝒮 𝒨 x U hx s

omit [Decomposition 𝒨] in
/-- The isomorphism is compatible with multiplication by germs of sections of the structure sheaf.
-/
theorem associatedModuleSheafStalkEquiv_germ_smul
    (x : ProjectiveSpectrum.top 𝒮) (U : Opens (ProjectiveSpectrum.top 𝒮))
    (hx : x ∈ U)
    (r : (ProjectiveSpectrum.Proj.structureSheaf 𝒮).obj.obj (op U))
    (s : (ProjectiveSpectrum.Proj.associatedModuleSheaf 𝒮 𝒨).val.obj (op U)) :
    associatedModuleSheafStalkEquiv 𝒮 𝒨 x
      (associatedModuleSheafGerm 𝒮 𝒨 x U hx (r • s)) =
      (Proj.stalkIso' 𝒮 x
          ((ProjectiveSpectrum.Proj.structureSheaf 𝒮).presheaf.germ U x hx r)) •
        associatedModuleSheafStalkEquiv 𝒮 𝒨 x
          (associatedModuleSheafGerm 𝒮 𝒨 x U hx s) := by
  let : Module (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
      (ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) :=
    Module.compHom _ (algebraMap
      (HomogeneousLocalization.AtPrime 𝒮 x.asHomogeneousIdeal.toIdeal)
      (Localization x.asHomogeneousIdeal.toIdeal.primeCompl))
  apply Subtype.ext
  change (((associatedModuleSheafStalkEquiv 𝒮 𝒨 x).toFun
      (associatedModuleSheafGerm 𝒮 𝒨 x U hx (r • s)) :
        degreeZeroModuleAt 𝒮 𝒨 x) : ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x) =
    ((Proj.stalkIso' 𝒮 x
        ((ProjectiveSpectrum.Proj.structureSheaf 𝒮).presheaf.germ U x hx r)) •
      ((associatedModuleSheafStalkEquiv 𝒮 𝒨 x).toFun
        (associatedModuleSheafGerm 𝒮 𝒨 x U hx s) :
          degreeZeroModuleAt 𝒮 𝒨 x) : ProjectiveSpectrum.Proj.ModuleFiber (M := M) 𝒮 x)
  rw [associatedModuleSheafStalkEquiv_germ 𝒮 𝒨 x U hx (r • s),
    associatedModuleSheafStalkEquiv_germ 𝒮 𝒨 x U hx s,
    Proj.stalkIso'_germ]
  rfl

end DCAG.AlgebraicGeometry.ProjStalkGlobalSections
