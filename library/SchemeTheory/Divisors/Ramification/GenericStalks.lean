/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.Divisors.GenericFunctions.Defs
public import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Defs
public import SchemeTheory.Schemes.Modules.StalkSpecialization.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import SchemeTheory.Divisors.GenericFunctions.CodimensionOne
import SchemeTheory.Divisors.Ramification.Basic
import SchemeTheory.PropertiesOfSchemes.Dimension
import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Generic stalks along a finite morphism

Let `g : V ⟶ W` be a finite morphism of normal Noetherian schemes, with `W` integral, which maps
generic points to generic points, and let `U` be an affine open subset of `W`.  For a quasi-coherent
module `F` on `V` the product of the stalks at the generic points is the localization of
$\Gamma(g^{-1}U, F)$ at the nonzero functions on `U`.

## Main results

* `AlgebraicGeometry.exists_app_smul_eq_zero`, `AlgebraicGeometry.exists_app_smul_eq_germ`: the
  product of the generic stalks is a localization.
-/

public section

open CategoryTheory TopologicalSpace Order DCAG.ModuleSkyscraper DCAG.ModuleStalkSpecialization
open AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry

variable {W V : Scheme.{u}} (g : V ⟶ W) [IsFinite g] [IsIntegral W] [IsNormal W]
  [IsLocallyNoetherian W] [IsNoetherian V] [IsNormal V]
  (hg : IsMaximallyDominating g) {U : W.Opens} (hU : IsAffineOpen U)

omit [IsFinite g] [IsNormal W] [IsLocallyNoetherian W] [IsNoetherian V] [IsNormal V] in
include hg in
/-- The generic points of `V` lie over the generic point of `W`. -/
theorem apply_specializes_genericPoint (ζ : genericPoints V) : g ζ.1 ⤳ genericPoint W := by
  have h : g ζ.1 = genericPoint W := by simpa [genericPoints_eq_singleton] using hg.mapsTo ζ.2
  exact h ▸ specializes_refl _

include hg in
omit [IsFinite g] [IsNoetherian V] [IsNormal V] [IsNormal W] [IsLocallyNoetherian W] in
/-- The generic points of `V` lie over every nonempty open subset of `W`. -/
theorem genericPoints_mem_preimage [hn : Nonempty U] (ζ : genericPoints V) : ζ.1 ∈ g ⁻¹ᵁ U := by
  have h : g ζ.1 = genericPoint W := by simpa [genericPoints_eq_singleton] using hg.mapsTo ζ.2
  exact h.symm ▸ (genericPoint_spec W).mem_open_set_iff U.2 |>.2 (by
    simpa [Set.nonempty_iff_ne_empty] using (Set.nonempty_coe_sort.1 hn))

omit [IsNormal W] [IsLocallyNoetherian W] in
/-- A nonzero function on an integral scheme is not zero at the generic point. -/
theorem germ_genericPoint_ne_zero (hη : genericPoint W ∈ U) {b : Γ(W, U)} (hb : b ≠ 0) :
    W.presheaf.germ U (genericPoint W) hη b ≠ 0 := fun h ↦
  hb (germ_injective_of_isIntegral W _ hη (h.trans (map_zero _).symm))

omit [IsFinite g] [IsNormal W] [IsLocallyNoetherian W] [IsNoetherian V] [IsNormal V] in
/-- The pullback to the rational functions on `V` of the germ of a function on `U`. -/
theorem functionFieldPullback_germ [Nonempty U] (hη : genericPoint W ∈ U) (b : Γ(W, U))
    (ζ : genericPoints V) :
    (g.functionFieldPullback hg (W.presheaf.germ U _ hη b) : V.GenericFunctions) ζ =
      V.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ) (g.app U b) := by
  refine (congrArg (g.stalkMap ζ.1) (TopCat.Presheaf.germ_stalkSpecializes_apply W.presheaf hη
    (apply_specializes_genericPoint g hg ζ) b)).trans ?_
  exact Scheme.Hom.germ_stalkMap_apply ..

omit [IsNormal W] [IsLocallyNoetherian W] in
/-- A point of an affine open whose prime ideal is zero is the generic point. -/
private theorem eq_genericPoint_of_primeIdealOf_eq_bot {U : W.Opens} (hU : IsAffineOpen U) {x : W}
    (hx : x ∈ U) (h : (hU.primeIdealOf ⟨x, hx⟩).asIdeal = ⊥) : x = genericPoint W := by
  have hη : genericPoint W ∈ U := (genericPoint_spec W).mem_open_set_iff U.2 |>.2 ⟨x, trivial, hx⟩
  have h' : hU.primeIdealOf ⟨x, hx⟩ ⤳ hU.primeIdealOf ⟨_, hη⟩ :=
    (PrimeSpectrum.le_iff_specializes _ _).1 (h.trans_le bot_le)
  have := h'.map hU.fromSpec.continuous
  rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at this
  exact (this.antisymm ((genericPoint_spec W).specializes trivial)).eq

include hU in
/-- Let `g : V ⟶ W` be finite, `W` integral and `U` affine.  An ideal of functions on $g^{-1}U$
which is not contained in the prime ideal of a generic point of `V` contains a nonzero function
of `U`. -/
theorem exists_ne_zero_app_mem [Nonempty U] (I : Ideal Γ(V, g ⁻¹ᵁ U))
    (h : ∀ ζ : genericPoints V, ∃ c ∈ I,
      V.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ) c ≠ 0) :
    ∃ b : Γ(W, U), b ≠ 0 ∧ g.app U b ∈ I := by
  by_contra! hI
  let : Algebra Γ(W, U) Γ(V, g ⁻¹ᵁ U) := (g.app U).hom.toAlgebra
  have : Module.Finite Γ(W, U) Γ(V, g ⁻¹ᵁ U) := IsFinite.finite_app (f := g) U hU
  have : Algebra.IsIntegral Γ(W, U) Γ(V, g ⁻¹ᵁ U) := inferInstance
  obtain ⟨P, hP, hPp, hP0⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (⊥ : Ideal Γ(W, U)) I
    fun b hb ↦ by_contra fun h0 ↦ hI b h0 hb
  let hV := hU.preimage g
  let z := hV.fromSpec ⟨P, hPp⟩
  have hz : z ∈ g ⁻¹ᵁ U := hV.range_fromSpec.subset ⟨_, rfl⟩
  have hzP : hV.primeIdealOf ⟨z, hz⟩ = ⟨P, hPp⟩ :=
    hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨z, hz⟩)
  have h1 := IsAffineOpen.comap_primeIdealOf_appLE (f := g) U hU _ hV le_rfl hz
  have h2 : hU.primeIdealOf ⟨g z, hz⟩ = ⊥ := by
    rw [← h1, hzP]
    exact PrimeSpectrum.ext
      ((congrArg (fun φ : Γ(W, U) ⟶ Γ(V, g ⁻¹ᵁ U) ↦ Ideal.comap φ.hom P)
        g.app_eq_appLE.symm).trans hP0)
  have h3 := eq_genericPoint_of_primeIdealOf_eq_bot hU hz (congrArg PrimeSpectrum.asIdeal h2)
  have h4 : z ∈ genericPoints V := by
    refine (mem_genericPoints_iff_isMax _ _).2 (coheight_eq_zero.1 ?_)
    rw [← coheight_apply_of_isFinite g hg, h3]
    exact coheight_eq_zero_of_mem_genericPoints (genericPoint_mem_genericPoints W)
  obtain ⟨c, hc, hc'⟩ := h ⟨z, h4⟩
  let : Field (V.presheaf.stalk z) := (isField_stalk_of_mem_genericPoints h4).toField
  have h5 : IsUnit (V.presheaf.germ _ z hz c) := isUnit_iff_ne_zero.2 hc'
  let : Algebra Γ(V, g ⁻¹ᵁ U) (V.presheaf.stalk z) := (V.presheaf.germ _ z hz).hom.toAlgebra
  have : IsLocalization.AtPrime (V.presheaf.stalk z) (hV.primeIdealOf ⟨z, hz⟩).asIdeal :=
    hV.isLocalization_stalk ⟨z, hz⟩
  exact (IsLocalization.AtPrime.isUnit_to_map_iff _ (hV.primeIdealOf ⟨z, hz⟩).asIdeal c).1 h5
    (hzP ▸ hP hc)

section Modules

variable (F : V.Modules) [F.IsQuasicoherent]

include hU in
/-- A section over $g^{-1}U$ of a quasi-coherent module which vanishes at the generic points is
annihilated by a nonzero function on `U`. -/
theorem exists_app_smul_eq_zero [Nonempty U] {n : Γ(F, g ⁻¹ᵁ U)}
    (h : ∀ ζ : genericPoints V,
      F.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ) n = 0) :
    ∃ b : Γ(W, U), b ≠ 0 ∧ g.app U b • n = 0 := by
  refine exists_ne_zero_app_mem g hg hU (LinearMap.ker (LinearMap.toSpanSingleton _ _ n)) fun ζ ↦ ?_
  have hV := hU.preimage g
  have hz := genericPoints_mem_preimage g hg (U := U) ζ
  obtain ⟨c, hc, hcn⟩ := exists_smul_eq_of_germ_eq F hV hz n 0 ((h ζ).trans (map_zero _).symm)
  refine ⟨c, by simpa using hcn, fun h0 ↦ not_isUnit_zero (h0.symm ▸ Modules.isUnit_germ hV hz hc)⟩

/-- For every generic point there is a function on a given affine open subset which vanishes at the
other generic points, but not at this one. -/
theorem exists_germ_ne_zero_and_forall_eq_zero {O : V.Opens} (hO : IsAffineOpen O)
    (h : ∀ ζ : genericPoints V, ζ.1 ∈ O) (ζ : genericPoints V) :
    ∃ c : Γ(V, O), V.presheaf.germ O ζ.1 (h ζ) c ≠ 0 ∧
      ∀ ζ' ≠ ζ, V.presheaf.germ O ζ'.1 (h ζ') c = 0 := by
  have hfin : (genericPoints V).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  let T : V.Opens := ⟨(closure (Subtype.val '' {ζ' : genericPoints V | ζ' ≠ ζ}))ᶜ,
    isClosed_closure.isOpen_compl⟩
  have hT : ζ.1 ∈ T := by
    intro h
    have hf : (Subtype.val '' {ζ' : genericPoints V | ζ' ≠ ζ}).Finite :=
      hfin.subset (by rintro _ ⟨ζ', -, rfl⟩; exact ζ'.2)
    rw [← Set.biUnion_of_singleton (Subtype.val '' _), hf.closure_biUnion, Set.mem_iUnion₂] at h
    obtain ⟨_, ⟨ζ', hζ', rfl⟩, h⟩ := h
    exact hζ' ((eq_componentGenericPoint (specializes_iff_mem_closure.2 h)).trans
      (eq_componentGenericPoint (specializes_refl _)).symm)
  obtain ⟨c, hc, hζ⟩ := hO.exists_basicOpen_le ⟨ζ.1, hT⟩ (h ζ)
  refine ⟨c, fun h0 ↦ ?_, fun ζ' hζ' ↦ by_contra fun h0 ↦ ?_⟩
  · exact not_isUnit_zero (h0 ▸ (V.mem_basicOpen c _ (h ζ)).1 hζ)
  · let : Field (V.presheaf.stalk ζ'.1) := (isField_stalk_of_mem_genericPoints ζ'.2).toField
    exact hc ((V.mem_basicOpen c _ (h ζ')).2 (isUnit_iff_ne_zero.2 h0))
      (subset_closure ⟨ζ', hζ', rfl⟩)

include hU in
/-- Let `N` be a module over the functions on $g^{-1}U$, with compatible maps to modules at the
generic points of `V`.  If the elements $t_\zeta$ come from `N` up to denominators, then so does the
family `t`, with one denominator from `U`. -/
private theorem exists_app_smul_eq_apply [Nonempty U] {N : Type*} [AddCommGroup N]
    [Module Γ(V, g ⁻¹ᵁ U) N] {M : genericPoints V → Type*} [∀ ζ, AddCommGroup (M ζ)]
    [∀ ζ : genericPoints V, Module (V.presheaf.stalk ζ.1) (M ζ)] (θ : ∀ ζ, N →+ M ζ)
    (hθ : ∀ ζ (c : Γ(V, g ⁻¹ᵁ U)) n, θ ζ (c • n) =
      V.presheaf.germ (g ⁻¹ᵁ U) ζ.1 (genericPoints_mem_preimage g hg ζ) c • θ ζ n) (t : ∀ ζ, M ζ)
    (h : ∀ ζ, ∃ c n,
      IsUnit (V.presheaf.germ (g ⁻¹ᵁ U) ζ.1 (genericPoints_mem_preimage g hg ζ) c) ∧
      V.presheaf.germ (g ⁻¹ᵁ U) ζ.1 (genericPoints_mem_preimage g hg ζ) c • t ζ = θ ζ n) :
    ∃ b : Γ(W, U), b ≠ 0 ∧ ∃ n : N, ∀ ζ : genericPoints V,
      V.presheaf.germ (g ⁻¹ᵁ U) ζ.1 (genericPoints_mem_preimage g hg ζ) (g.app U b) • t ζ =
        θ ζ n := by
  let I : Ideal Γ(V, g ⁻¹ᵁ U) :=
    { carrier := {c | ∃ n : N, ∀ ζ : genericPoints V,
        V.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ) c • t ζ = θ ζ n}
      zero_mem' := ⟨0, fun ζ ↦ by rw [map_zero, map_zero, zero_smul]⟩
      add_mem' := by
        rintro a b ⟨n, hn⟩ ⟨n', hn'⟩
        exact ⟨n + n', fun ζ ↦ by rw [map_add, map_add, add_smul, hn, hn']⟩
      smul_mem' := by
        rintro a b ⟨n, hn⟩
        exact ⟨a • n, fun ζ ↦ by rw [smul_eq_mul, map_mul, mul_smul, hn, hθ]⟩ }
  refine exists_ne_zero_app_mem g hg hU I fun ζ ↦ ?_
  obtain ⟨e, he, he'⟩ := exists_germ_ne_zero_and_forall_eq_zero (hU.preimage g)
    (genericPoints_mem_preimage g hg) ζ
  obtain ⟨c, n, hc, hn⟩ := h ζ
  refine ⟨e * c, ⟨e • n, fun ζ' ↦ ?_⟩, ?_⟩
  · rw [hθ, map_mul, mul_smul]
    by_cases h : ζ' = ζ
    · subst h
      exact congrArg _ hn
    · rw [he' ζ' h, zero_smul, zero_smul]
  · let : Field (V.presheaf.stalk ζ.1) := (isField_stalk_of_mem_genericPoints ζ.2).toField
    rw [map_mul]
    exact mul_ne_zero he hc.ne_zero

include hU in
/-- A family of elements of the stalks of a quasi-coherent module at the generic points of `V`
comes, after multiplication with a nonzero function on `U`, from a section over $g^{-1}U$. -/
theorem exists_app_smul_eq_germ [Nonempty U]
    (t : ∀ ζ : genericPoints V, (modulesStalkFunctor V ζ.1).obj F) :
    ∃ b : Γ(W, U), b ≠ 0 ∧ ∃ n : Γ(F, g ⁻¹ᵁ U), ∀ ζ : genericPoints V,
      V.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ) (g.app U b) • t ζ =
        (F.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ) n :
          (modulesStalkFunctor V ζ.1).obj F) := by
  refine exists_app_smul_eq_apply g hg hU (M := fun ζ ↦ (modulesStalkFunctor V ζ.1).obj F)
    (fun ζ ↦ (F.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ)).hom)
    (fun ζ c n ↦ germ_smul F _ c n) t fun ζ ↦ ?_
  obtain ⟨n, c, hc, hn⟩ := exists_germ_smul_eq_germ F (hU.preimage g)
    (genericPoints_mem_preimage g hg ζ) (t ζ)
  exact ⟨c, n, Modules.isUnit_germ (hU.preimage g) _ hc, hn⟩

end Modules

include hU in
/-- A rational function on `V` is a quotient of a function on $g^{-1}U$ by a nonzero function on
`U`. -/
theorem exists_app_mul_eq_germ [Nonempty U] (l : V.GenericFunctions) :
    ∃ b : Γ(W, U), b ≠ 0 ∧ ∃ c : Γ(V, g ⁻¹ᵁ U), ∀ ζ : genericPoints V,
      V.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ) (g.app U b) * l ζ =
        V.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ) c := by
  refine exists_app_smul_eq_apply g hg hU (M := fun ζ ↦ V.presheaf.stalk ζ.1)
    (fun ζ ↦ (V.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ)).hom.toAddMonoidHom)
    (fun ζ c n ↦ map_mul (V.presheaf.germ _ ζ.1 (genericPoints_mem_preimage g hg ζ)).hom c n) l
    fun ζ ↦ ?_
  have hV := hU.preimage g
  have hz := genericPoints_mem_preimage g hg (U := U) ζ
  let : Algebra Γ(V, g ⁻¹ᵁ U) (V.presheaf.stalk ζ.1) := (V.presheaf.germ _ ζ.1 hz).hom.toAlgebra
  have : IsLocalization.AtPrime (V.presheaf.stalk ζ.1) (hV.primeIdealOf ⟨ζ.1, hz⟩).asIdeal :=
    hV.isLocalization_stalk ⟨ζ.1, hz⟩
  obtain ⟨⟨c, s⟩, h⟩ := IsLocalization.surj (hV.primeIdealOf ⟨ζ.1, hz⟩).asIdeal.primeCompl (l ζ)
  exact ⟨s, c, IsLocalization.map_units (V.presheaf.stalk ζ.1) s, (mul_comm _ _).trans h⟩

end AlgebraicGeometry
