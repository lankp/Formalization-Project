/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/Difference.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Divisors.EffectiveCartier.Sum
public import SchemeTheory.Divisors.IdealSheafColon
public import SchemeTheory.PropertiesOfSchemes.ExtendIdealSheaf

/-!
# The difference of two effective Cartier divisors

Let `X` be a scheme and let `D ⊆ D'` be effective Cartier divisors on `X`, that is, closed
subschemes with invertible ideal sheaves such that `ℐ_{D'} ⊆ ℐ_D`.  Then `D'` is the sum of `D`
and a third effective Cartier divisor `E`:

`ℐ_{D'} = ℐ_D · ℐ_E`.

The divisor `E = D' - D` is the quotient of ideal sheaves `ℐ_{D'} : ℐ_D`.

## Main results

* `AlgebraicGeometry.fg_ideal_of_isEffectiveCartierDivisor`: the ideal of an effective Cartier
  divisor on every affine open is finitely generated
* `AlgebraicGeometry.exists_affineOpen_ideal_eq_span_pair`: around every point of `X` there is an
  affine open on which both of two effective Cartier divisors are cut out by a single nonzerodivisor
* `AlgebraicGeometry.exists_isEffectiveCartierDivisor_mul_eq_of_le`

## References

* [Stacks Project, Tag 02ON](https://stacks.math.columbia.edu/tag/02ON)
-/

@[expose] public section

open CategoryTheory DCAG.Divisors

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- Opens `V x ∋ x` indexed by the points of `X` cover `X`. -/
private theorem iSup_eq_top_of_mem {V : X → X.Opens} (h : ∀ x, x ∈ V x) : ⨆ x, V x = ⊤ :=
  eq_top_iff.2 fun z _ => TopologicalSpace.Opens.mem_iSup.2 ⟨z, h z⟩

/-- The ideal of an effective Cartier divisor on every affine open is finitely generated. -/
theorem fg_ideal_of_isEffectiveCartierDivisor (D : X.IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) (U : X.affineOpens) : (D.ideal U).FG := by
  choose V hV hxV f _ hgen using
    fun x : X => exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor D hD x
  refine DCAG.IdealSheaf.fg_ideal_of_fg_cover (V := V) hV ?_ (fun x => ?_) U
  · exact iSup_eq_top_of_mem hxV
  · rw [hgen x]
    exact Submodule.fg_span_singleton (f x)

/-- Dividing by a principal ideal with nonzerodivisor generator: if `a` is a nonzerodivisor,
then `((a * c) : (a)) = (c)`. -/
theorem colon_span_singleton_of_isRegular {A : Type u} [CommRing A] {a c : A} (ha : IsRegular a) :
    (Ideal.span {a * c}).colon ((Ideal.span {a} : Ideal A) : Set A) = Ideal.span {c} := by
  refine le_antisymm (fun d hd => ?_) ?_
  · obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp
      ((Submodule.mem_colon.mp hd) a (Ideal.mem_span_singleton_self a))
    refine Ideal.mem_span_singleton.mpr ⟨e, ha.left ?_⟩
    calc a * d = d • a := by rw [smul_eq_mul, mul_comm]
      _ = a * c * e := he
      _ = a * (c * e) := by ring
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine Submodule.mem_colon.mpr fun s hs => ?_
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hs
    exact Ideal.mem_span_singleton.mpr ⟨t, by rw [smul_eq_mul]; ring⟩

/-- Let `D` and `D'` be effective Cartier divisors on a scheme `X` with `D ⊆ D'` as closed
subschemes, that is, with `ℐ_{D'} ⊆ ℐ_D`.  Then there is an effective Cartier divisor `E` with
`D' = D + E`, in the ideal-sheaf presentation `ℐ_{D'} = ℐ_D · ℐ_E`. -/
@[stacks 02ON]
theorem exists_isEffectiveCartierDivisor_mul_eq_of_le (D D' : X.IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) (hD' : IsEffectiveCartierDivisor D') (h : D' ≤ D) :
    ∃ E : X.IdealSheafData, IsEffectiveCartierDivisor E ∧ D' = D * E := by
  classical
  have hfg := fg_ideal_of_isEffectiveCartierDivisor D hD
  set E : X.IdealSheafData := D'.colon D hfg with hE
  have chart : ∀ x : X, ∃ (U : X.Opens) (hU : IsAffineOpen U), x ∈ U ∧ ∃ c : Γ(X, U),
      IsRegular c ∧ E.ideal ⟨U, hU⟩ = Ideal.span {c} ∧
        D'.ideal ⟨U, hU⟩ ≤ D.ideal ⟨U, hU⟩ * E.ideal ⟨U, hU⟩ := by
    intro x
    obtain ⟨U, hU, hxU, a, b, ha, hb, hDa, hDb⟩ :=
      exists_affineOpen_ideal_eq_span_pair D D' hD hD' x
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      (hDa.le (h ⟨U, hU⟩ (hDb.ge (Ideal.mem_span_singleton_self b))))
    have hEU : E.ideal ⟨U, hU⟩ = Ideal.span {c} := by
      rw [hE, Scheme.IdealSheafData.ideal_colon, hDa, hDb, hc]
      exact colon_span_singleton_of_isRegular ha
    refine ⟨U, hU, hxU, c, (hc ▸ hb).of_mul_right, hEU, ?_⟩
    rw [hDb, hDa, hEU, Ideal.span_singleton_mul_span_singleton, hc]
  choose U hU hxU c hc hEU hmul using chart
  refine ⟨E, ?_, le_antisymm ?_ ?_⟩
  · exact isEffectiveCartierDivisor_of_forall_exists_affineOpen E
      fun x => ⟨U x, hU x, hxU x, c x, hc x, hEU x⟩
  · refine Scheme.IdealSheafData.le_of_iSup_eq_top (fun x : X => ⟨U x, hU x⟩) ?_ hmul
    exact iSup_eq_top_of_mem hxU
  · exact Scheme.IdealSheafData.mul_colon_le D' D hfg

end AlgebraicGeometry

end
