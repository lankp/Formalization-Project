/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RegularImmersion/BaseChangeDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.EffectiveCartier.RelativeDifference
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.RegularImmersion.FibrePrincipalDictionary

/-!
# Base change of a relative effective Cartier divisor

Let `f : X ⟶ S` be a morphism of schemes and `D ⊆ X` an effective Cartier divisor whose
structure morphism `D ⟶ S` is flat.  Then for every `g : S' ⟶ S` the inverse image of `D` in
`X' = S' ×_S X` is again an effective Cartier divisor.

## Main results

* `AlgebraicGeometry.isRegular_includeRight_of_flat_quotient`
* `AlgebraicGeometry.isEffectiveCartierDivisor_comap_pullback`: a relative effective Cartier divisor
  stays effective Cartier under arbitrary base change

## References

* [Stacks Project, Tag 056Q](https://stacks.math.columbia.edu/tag/056Q)
* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry DCAG.Divisors DCAG.RingTheory.SpreadingOut TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- If `a ∈ B` is a nonzerodivisor and `B ⧸ (a)` is flat over `A`, then the image of `a` in `A' ⊗_A
B` is a nonzerodivisor for every `A`-algebra `A'`. -/
theorem isRegular_includeRight_of_flat_quotient
    {A B A' : Type u} [CommRing A] [CommRing B] [CommRing A'] [Algebra A B] [Algebra A A']
    (b : B) (hb : IsRegular b) [Module.Flat A (B ⧸ Ideal.span {b})] :
    IsRegular ((Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B) b) := by
  have hsmul := isSMulRegular_tmul_of_flat_quotient (A := A) (B := B) b hb.left
    (inferInstance : Module.Flat A (B ⧸ Ideal.span {b})) A'
  have hleft : IsLeftRegular
      ((Algebra.TensorProduct.includeRight : B →ₐ[A] A' ⊗[A] B) b) := by
    simpa only [IsSMulRegular, IsLeftRegular, smul_eq_mul,
      Algebra.TensorProduct.includeRight_apply] using hsmul
  exact (Commute.isRegular_iff fun x => mul_comm _ x).2 hleft

/-- In a pushout square of commutative rings `A ⟶ B`, `A ⟶ A'`, `α : B ⟶ D`, the map `α` carries a
nonzerodivisor `b` with `B ⧸ (b)` flat over `A` to a nonzerodivisor. -/
private theorem isRegular_of_isPushout {A B A' D : CommRingCat.{u}} {φ : A ⟶ B} {ψ : A ⟶ A'}
    {α : B ⟶ D} {β : A' ⟶ D} (h : IsPushout φ ψ α β) {b : B} (hb : IsRegular b)
    (hflat : ((Ideal.Quotient.mk (Ideal.span {b})).comp φ.hom).Flat) : IsRegular (α.hom b) := by
  let _ : Algebra A B := φ.hom.toAlgebra
  let _ : Algebra A A' := ψ.hom.toAlgebra
  have _ : Module.Flat A (B ⧸ Ideal.span {b}) := RingHom.flat_algebraMap_iff.mp hflat
  have ht := CommRingCat.isPushout_tensorProduct A B A'
  have he : (ht.isoIsPushout B A' h).hom.hom (b ⊗ₜ 1) = α.hom b :=
    ConcreteCategory.congr_hom (IsPushout.inl_isoIsPushout_hom (h := ht) (h' := h)) b
  rw [← he]
  exact isRegular_ringEquiv (ht.isoIsPushout B A' h).commRingCatIsoToRingEquiv
    (isRegular_ringEquiv (Algebra.TensorProduct.comm A A' B).toRingEquiv
      (isRegular_includeRight_of_flat_quotient b hb))

/-- A relative effective Cartier divisor stays effective Cartier under arbitrary base
change. -/
@[stacks 056Q, ega "IV 21.15.9" "partial"]
theorem isEffectiveCartierDivisor_comap_pullback {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (I : X.IdealSheafData)
    (hI : IsEffectiveCartierDivisor I)
    [Flat (I.subschemeι ≫ f)] :
    IsEffectiveCartierDivisor
      (I.comap (pullback.snd g f)) := by
  refine isEffectiveCartierDivisor_of_forall_mem_support _ fun x _ => ?_
  let p := pullback.snd g f
  have hp : IsPullback p (pullback.fst g f) f g := (IsPullback.of_hasPullback g f).flip
  obtain ⟨V, hV, hxV, -⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (show f (p x) ∈ (⊤ : S.Opens) from trivial)
  have hfst : pullback.fst g f x ∈ g ⁻¹ᵁ V :=
    (congrArg (· ∈ V) (congrArg (fun k : pullback g f ⟶ S => k x) hp.w)).mp hxV
  obtain ⟨V', hV', hxV', hV'V⟩ := Opens.isBasis_iff_nbhd.mp S'.isBasis_affineOpens hfst
  obtain ⟨U, a, hxU, hUV, ha, hspan⟩ :=
    exists_affineOpen_chart_of_isEffectiveCartierDivisor f I hI (p x) ⟨V, hV⟩ hxV
  have hflat := flat_quotient_map_of_flat_subscheme f I inferInstance U ⟨V, hV⟩ hUV
  rw [hspan] at hflat
  have hW := isAffineOpen_inf_preimage_of_isPullback hp hV U.2 hV' hUV hV'V
  refine ⟨⟨_, hW⟩, _, ⟨hxU, hxV'⟩, ?_, isRegular_iff_mem_nonZeroDivisors.mp (isRegular_of_isPushout
    (isPushout_appLE_of_isPullback_affineOpens hp hV U.2 hV' hUV hV'V rfl) ha hflat)⟩
  rw [DCAG.IdealSheaf.ideal_comap_appLE I p U ⟨_, hW⟩ inf_le_left, hspan, Ideal.map_span,
    Set.image_singleton]

end AlgebraicGeometry

end
