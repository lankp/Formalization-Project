/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartierStalk/Stalkwise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.IdealEquality

/-!
# Stalkwise principal ideal sheaves on a locally Noetherian scheme

On a locally Noetherian scheme a closed subscheme whose defining ideal becomes principal in the
local ring at every point of the subscheme is locally principal. This is the first part of [Stacks,
Tag 0AG8].

## Main results

* `DCAG.Divisors.exists_notMem_isPrincipal_localizationAway`
* `DCAG.Divisors.isLocallyPrincipal_of_stalk_isPrincipal`: a closed subscheme of a locally
  Noetherian scheme is locally principal if its ideal is principal in the local ring at each point
  of the subscheme

## References

* [Stacks Project, Tag 0AG8](https://stacks.math.columbia.edu/tag/0AG8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Divisors

section Algebra

open scoped Pointwise

/-- A finitely generated ideal which is principal at a prime is principal on some principal open
neighbourhood of that prime: there is `h ∉ p` such that the image of the ideal in the
localization of `A` away from `h` is principal. -/
theorem exists_notMem_isPrincipal_localizationAway {A : Type*} [CommRing A] (I p : Ideal A)
    [p.IsPrime] (hI : I.FG)
    (hp : (I.map (algebraMap A (Localization.AtPrime p))).IsPrincipal) :
    ∃ h : A, h ∉ p ∧ (I.map (algebraMap A (Localization.Away h))).IsPrincipal := by
  obtain ⟨y, hy⟩ := (IsLocalization.mem_map_algebraMap_iff p.primeCompl (Localization.AtPrime p)).mp
    (@Submodule.IsPrincipal.generator_mem _ _ _ _ _ _ hp)
  have hle : Ideal.span {y.1.1} ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr y.1.2
  have heq : I.map (algebraMap A (Localization.AtPrime p)) =
      (Ideal.span {y.1.1}).map (algebraMap A (Localization.AtPrime p)) := by
    rw [Ideal.map_span, Set.image_singleton, ← hy,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units _ y.2)]
    exact (@Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ _ hp).symm
  obtain ⟨g, hg, h⟩ := DCAG.RingTheory.SpreadingOut.exists_notMem_map_eq_map_away_of_map_atPrime_eq
    p (Ideal.span {y.1.1}) I hle hI heq
  refine ⟨g, hg, ?_⟩
  rw [h, Ideal.map_span, Set.image_singleton]
  exact ⟨_, rfl⟩

end Algebra

section Stalk


/-- The stalk ideal at `x` consists of non-units exactly when `x` lies in the support of the
ideal sheaf. -/
theorem stalk_le_maximalIdeal_iff_mem_support {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk I x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ↔
      x ∈ I.support := by
  simp only [IdealSheafData.stalk, iSup_le_iff]
  refine ⟨fun h ↦ ?_, fun h U hx ↦ ?_⟩
  · rw [Scheme.IdealSheafData.mem_support_iff]
    intro U
    rw [Scheme.mem_zeroLocus_iff]
    intro s hs
    by_cases hxU : x ∈ U.1
    · have hs' : (X.presheaf.germ U.1 x hxU).hom s ∈
          IsLocalRing.maximalIdeal (X.presheaf.stalk x) := h U hxU (Ideal.mem_map_of_mem _ hs)
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hs'
      exact fun hbasic ↦ hs' ((Scheme.mem_basicOpen X s x hxU).mp hbasic)
    · exact fun hbasic ↦ hxU (X.basicOpen_le s hbasic)
  · rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact (Scheme.mem_basicOpen X s x hx).not.mp
      ((X.mem_zeroLocus_iff _ x).mp (Scheme.IdealSheafData.mem_support_iff.mp h U) s hs)

/-- The stalk ideal at `x` is the unit ideal exactly when `x` lies outside the support of the
ideal sheaf. -/
theorem stalk_eq_top_iff_notMem_support {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk I x = ⊤ ↔ x ∉ I.support := by
  rw [← stalk_le_maximalIdeal_iff_mem_support]
  refine ⟨fun h hle ↦ ?_, Not.imp_symm IsLocalRing.le_maximalIdeal⟩
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp (h ▸ hle))

/-- If `I.map f` is principal and `g.comp f = h`, then `I.map h` is principal. -/
private theorem isPrincipal_map_of_comp_eq {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (I : Ideal A) (f : A →+* B) (g : B →+* C) (h : A →+* C) (hgf : g.comp f = h)
    (hI : (I.map f).IsPrincipal) : (I.map h).IsPrincipal := by
  subst hgf
  rw [← Ideal.map_map]
  exact hI.map_ringHom g

/-- Let `X` be a locally Noetherian scheme. If the ideal which an ideal sheaf induces in the local
ring at `x` is principal, then `x` has an affine open neighbourhood on which the ideal is principal.
-/
theorem exists_affineOpens_isPrincipal_of_stalk_isPrincipal {X : Scheme.{u}}
    [IsLocallyNoetherian X] (I : X.IdealSheafData) (x : X)
    (hstalk : (IdealSheafData.stalk I x).IsPrincipal) :
    ∃ U : X.affineOpens, x ∈ (U : Set X) ∧ (I.ideal U).IsPrincipal := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ x)
  let V : X.affineOpens := ⟨U, hU⟩
  have : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian V
  let P : Ideal Γ(X, V) := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  have : P.IsPrime := (hU.primeIdealOf ⟨x, hxU⟩).isPrime
  let _ : Algebra Γ(X, V) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have : IsLocalization P.primeCompl (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hxU⟩
  rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ I x V hxU] at hstalk
  let e := IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) (X.presheaf.stalk x)
  obtain ⟨a, ha, haway⟩ := exists_notMem_isPrincipal_localizationAway (I.ideal V) P
    (Ideal.fg_of_isNoetherianRing (I.ideal V)) (isPrincipal_map_of_comp_eq _ _
      e.symm.toRingHom _ (RingHom.ext fun b => e.symm.commutes b) hstalk)
  have : IsLocalization.Away a Γ(X, X.basicOpen a) := hU.isLocalization_basicOpen a
  refine ⟨X.affineBasicOpen (U := V) a, (X.mem_basicOpen' a ⟨x, hxU⟩).2
    (IsLocalization.map_units (M := P.primeCompl) (X.presheaf.stalk x) ⟨a, ha⟩), ?_⟩
  rw [← I.map_ideal (X.affineBasicOpen_le (V := V) a)]
  let e' := IsLocalization.algEquiv (.powers a) (Localization.Away a) Γ(X, X.basicOpen a)
  exact isPrincipal_map_of_comp_eq _ _ e'.toRingHom _ (RingHom.ext fun b => e'.commutes b) haway

/-- A closed subscheme of a locally Noetherian scheme is locally principal if its ideal is principal
in the local ring at each point of the subscheme ([Stacks, Tag 0AG8]). -/
@[stacks 0AG8]
theorem isLocallyPrincipal_of_stalk_isPrincipal {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData)
    (hI : ∀ x : X, x ∈ I.support → (IdealSheafData.stalk I x).IsPrincipal) :
    IsLocallyPrincipal I := fun x =>
  exists_affineOpens_isPrincipal_of_stalk_isPrincipal I x <| by
    by_cases hx : x ∈ I.support
    · exact hI x hx
    · rw [(stalk_eq_top_iff_notMem_support I x).2 hx]
      exact ⟨1, by simp⟩

end Stalk

end DCAG.Divisors

end
