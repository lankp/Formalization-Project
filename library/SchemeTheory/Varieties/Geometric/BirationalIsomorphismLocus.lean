/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometric/BirationalIsomorphismLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.RingHom.Surjective
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.RingTheory.ZariskisMainTheorem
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
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.Stability
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Defs
public import SchemeTheory.MorphismsOfSchemes.Valuative.LocalExtension
public import SchemeTheory.MorphismsOfSchemes.Valuative.LocalUniqueness
public import SchemeTheory.PropertiesOfSchemes.GermInjective
public import SchemeTheory.Varieties.FindingAffineOpens.OpenImmersionCriterion

/-!
# The isomorphism locus of a proper birational morphism at a normal point

Let `f : Y ⟶ X` be a proper birational morphism from a reduced scheme to a Noetherian scheme, and
let `x` be a point of `X` whose local ring is a normal domain.  If the fibre of `f` over `x` is
finite, then `f` is an isomorphism over a neighbourhood of `x`.

## Main results

* `AlgebraicGeometry.integral_of_reduced_birational_to_integral`: a reduced scheme that is
  birational over an integral scheme is integral.
* `AlgebraicGeometry.exists_isIso_restrict_of_finite_fiber_of_normal`: the isomorphism over a
  neighbourhood of a normal point with finite fibre.

## References

* [Stacks Project, Tag 0BFP](https://stacks.math.columbia.edu/tag/0BFP)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

/-- A reduced scheme that is birational over an integral scheme is integral. -/
theorem integral_of_reduced_birational_to_integral {X Y : Scheme.{u}} (f : X ⟶ Y) [IsReduced X]
    [IsIntegral Y] (hf : IsBirational f) : IsIntegral X := by
  have hmap (z : X) (hz : z ∈ genericPoints X) : f z = genericPoint Y := by
    simpa [genericPoints_eq_singleton] using hf.bijOn.mapsTo hz
  obtain ⟨η, hη, -⟩ := hf.bijOn.surjOn (a := genericPoint Y) (by simp [genericPoints_eq_singleton])
  have hX : genericPoints X = {η} := Set.eq_singleton_iff_unique_mem.mpr
    ⟨hη, fun z hz ↦ hf.bijOn.injOn hz hη ((hmap z hz).trans (hmap η hη).symm)⟩
  have hdense : closure ({η} : Set X) = Set.univ := hX ▸ genericPoints.closure
  have : IrreducibleSpace X :=
    (irreducibleSpace_def X).mpr
      (by simpa [hdense] using (isIrreducible_singleton (x := η)).closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- Let `R` be a domain with fraction field `K`, let `p` be a prime of `R` such that `R_p` is
normal, and let `S ⊆ K` be a finite `R`-algebra.  Then `r S ⊆ R` for some `r ∉ p`, so that
`R_r = S_r`. -/
@[ega "IV 8.12.12" "special case"]
private theorem exists_notMem_forall_mul_mem_range_of_isIntegrallyClosed
    {R S L K : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Module.Finite R S]
    [CommRing L] [Algebra R L] [Field K] [Algebra R K] [IsFractionRing R K]
    (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime L p] [IsIntegrallyClosed L]
    (i : S →ₐ[R] K) (hi : Function.Injective i) :
    ∃ r ∉ p, ∀ s : S, ∃ a : R, algebraMap R S a = algebraMap R S r * s := by
  have hu (m : p.primeCompl) : IsUnit (algebraMap R K m) :=
    IsUnit.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (p.primeCompl_le_nonZeroDivisors m.2))
  let _ : Algebra L K := (IsLocalization.lift hu).toAlgebra
  have : IsScalarTower R L K := .of_algebraMap_eq' (IsLocalization.lift_comp hu).symm
  have : IsFractionRing L K := .isFractionRing_of_isDomain_of_isLocalization p.primeCompl L K
  have hL (s : S) : ∃ l : L, algebraMap L K l = i s :=
    IsIntegrallyClosed.isIntegral_iff.mp
      ((Algebra.IsIntegral.isIntegral (R := R) s).map i).tower_top
  choose l hl using hL
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := S)
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples p.primeCompl t l
  have hle : Submodule.span R (t : Set S) ≤
      (LinearMap.range (Algebra.linearMap R S)).comap (LinearMap.mulLeft R (algebraMap R S m)) := by
    refine Submodule.span_le.mpr fun s hs ↦ ?_
    obtain ⟨a, ha⟩ := hm s hs
    refine ⟨a, hi ?_⟩
    have h := congrArg (algebraMap L K) ha
    rw [← IsScalarTower.algebraMap_apply, Algebra.smul_def, map_mul, hl,
      ← IsScalarTower.algebraMap_apply] at h
    simpa using h
  exact ⟨m, m.2, fun s ↦ hle (ht ▸ Submodule.mem_top)⟩

/-- The local ring of an integral scheme at its generic point is a fraction field of the ring of
functions on a nonempty affine open subset. -/
private theorem isFractionRing_stalk_of_eq_genericPoint {X : Scheme.{u}} [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U) (hx : x = genericPoint X) :
    let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
    IsFractionRing Γ(X, U) (X.presheaf.stalk x) := by
  subst hx
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  exact functionField_isFractionRing_of_isAffineOpen X U hU

/-- For a birational morphism `Y ⟶ X` of integral schemes with `X` affine, the function field of `Y`
is a fraction field of the ring of global functions on `X`. -/
private theorem isFractionRing_functionField_of_isBirational {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] [IsAffine X] (g : Y ⟶ X) (hg : IsBirational g) [Nonempty (g ⁻¹ᵁ ⊤)] :
    let : Algebra Γ(X, ⊤) Y.functionField :=
      (g.app ⊤ ≫ Y.germToFunctionField (g ⁻¹ᵁ ⊤)).hom.toAlgebra
    IsFractionRing Γ(X, ⊤) Y.functionField := by
  intro _
  have hη : genericPoint Y ∈ genericPoints Y := by simp [genericPoints_eq_singleton]
  have heq : g (genericPoint Y) = genericPoint X := by
    simpa [genericPoints_eq_singleton] using hg.bijOn.mapsTo hη
  have := hg.isIso_stalkMap _ hη
  let _ : Algebra Γ(X, ⊤) (X.presheaf.stalk (g (genericPoint Y))) :=
    (X.presheaf.germ ⊤ (g (genericPoint Y)) trivial).hom.toAlgebra
  have := isFractionRing_stalk_of_eq_genericPoint (isAffineOpen_top X) trivial heq
  exact IsFractionRing.of_algEquiv
    { (asIso (g.stalkMap (genericPoint Y))).commRingCatIsoToRingEquiv with
      commutes' a := g.germ_stalkMap_apply ⊤ (genericPoint Y) trivial a }

/-- Let `g : Y ⟶ X` be an affine morphism with affine target and let `r` be a function on `X`.  If
`g` is injective on functions and `r` maps all functions of `Y` to functions of `X`, then `g` is an
isomorphism over the locus where `r` is invertible. -/
private theorem isIso_morphismRestrict_basicOpen {X Y : Scheme.{u}} [IsAffine X] (g : Y ⟶ X)
    [IsAffineHom g] (r : Γ(X, ⊤)) (hinj : Function.Injective (g.app ⊤))
    (h : ∀ s, ∃ a, g.app ⊤ a = g.app ⊤ r * s) : IsIso (g ∣_ X.basicOpen r) := by
  have hX : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  have hY : IsAffineOpen (g ⁻¹ᵁ ⊤) := hX.preimage g
  have := hX.isLocalization_basicOpen r
  have := hY.isLocalization_basicOpen (g.app ⊤ r)
  have : IsIso (CommRingCat.ofHom (IsLocalization.Away.map Γ(X, X.basicOpen r)
      Γ(Y, Y.basicOpen (g.app ⊤ r)) (g.app ⊤).hom r)) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(IsLocalization.Away.map_injective_iff _ _ _).mpr fun a ha ↦ ⟨0, ?_⟩,
        (IsLocalization.Away.map_surjective_iff _ _ _ _).mpr fun s ↦ ?_⟩
    · simpa using hinj (ha.trans (map_zero _).symm)
    · obtain ⟨a, ha⟩ := h s
      exact ⟨a, 1, by rwa [pow_one]⟩
  rw [isIso_morphismRestrict_iff_isIso_app g (hX.basicOpen r), hX.app_basicOpen_eq_away_map g hY r]
  infer_instance

/-- A finite birational morphism of integral schemes with affine target is an isomorphism over a
neighbourhood of every point whose local ring is normal. -/
private theorem exists_isIso_morphismRestrict_of_isFinite {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] [IsAffine X] (g : Y ⟶ X) [IsFinite g] (hg : IsBirational g) (x : X)
    [IsIntegrallyClosed (X.presheaf.stalk x)] :
    ∃ W : X.Opens, x ∈ W ∧ IsIso (g ∣_ W) := by
  have hX : IsAffineOpen (⊤ : X.Opens) := isAffineOpen_top X
  have hY : IsAffineOpen (g ⁻¹ᵁ ⊤) := hX.preimage g
  have : Nonempty (g ⁻¹ᵁ ⊤) := by simp
  let _ : Algebra Γ(X, ⊤) Γ(Y, g ⁻¹ᵁ ⊤) := (g.app ⊤).hom.toAlgebra
  let _ : Algebra Γ(X, ⊤) Y.functionField :=
    (g.app ⊤ ≫ Y.germToFunctionField (g ⁻¹ᵁ ⊤)).hom.toAlgebra
  let _ : Algebra Γ(X, ⊤) (X.presheaf.stalk x) := (X.presheaf.germ ⊤ x trivial).hom.toAlgebra
  have : Module.Finite Γ(X, ⊤) Γ(Y, g ⁻¹ᵁ ⊤) := g.finite_app ⊤ hX
  have : IsScalarTower Γ(X, ⊤) Γ(Y, g ⁻¹ᵁ ⊤) Y.functionField := .of_algebraMap_eq' rfl
  have hK := isFractionRing_functionField_of_isBirational g hg
  have hx := hX.isLocalization_stalk ⟨x, trivial⟩
  obtain ⟨r, hr, h⟩ := exists_notMem_forall_mul_mem_range_of_isIntegrallyClosed
    (L := X.presheaf.stalk x) (hX.primeIdealOf ⟨x, trivial⟩).asIdeal
    (IsScalarTower.toAlgHom Γ(X, ⊤) Γ(Y, g ⁻¹ᵁ ⊤) Y.functionField)
    (Y.germToFunctionField_injective (g ⁻¹ᵁ ⊤))
  have hinj : Function.Injective (algebraMap Γ(X, ⊤) Γ(Y, g ⁻¹ᵁ ⊤)) :=
    .of_comp (f := algebraMap Γ(Y, g ⁻¹ᵁ ⊤) Y.functionField)
      (IsFractionRing.injective Γ(X, ⊤) Y.functionField)
  exact ⟨X.basicOpen r, (X.mem_basicOpen r x trivial).mpr
    ((IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) _ r).mpr hr),
    isIso_morphismRestrict_basicOpen g r hinj h⟩

/-- An affine open subscheme with an injective map from its ring of functions to a local ring that
is a domain is integral. -/
private theorem isIntegral_of_germ_injective {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} {hx : x ∈ U} [IsDomain (X.presheaf.stalk x)]
    (hinj : Function.Injective (X.presheaf.germ U x hx)) : IsIntegral U := by
  have : IsDomain Γ(X, U) := hinj.isDomain _
  exact IsIntegral.of_isIso hU.isoSpec.inv

/-- A proper morphism to a Noetherian scheme that has a finite fibre over a point whose local ring
is a domain is finite over an integral affine neighbourhood of that point. -/
private theorem exists_finite_integral_affine_neighbourhood
    {X Y : Scheme.{u}} [IsNoetherian X] (f : Y ⟶ X) [IsProper f]
    (x : X) (hfinite : (f ⁻¹' {x}).Finite)
    [IsDomain (X.presheaf.stalk x)] :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ IsIntegral U ∧ IsFinite (f ∣_ U) := by
  obtain ⟨V, hxV, hV⟩ :=
    exists_isFinite_morphismRestrict_of_finite_preimage_singleton f x hfinite
  obtain ⟨U, hxU, hU, hUV, hinj⟩ := X.exists_le_and_germ_injective x V hxV
  have heq : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U := by
    simp [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hUV]
  have : MorphismProperty.RespectsIso @IsFinite := .mk _
    (fun e g (_ : IsFinite g) ↦ inferInstance) (fun e g (_ : IsFinite g) ↦ inferInstance)
  exact ⟨U, hxU, hU, isIntegral_of_germ_injective hU hinj,
    heq ▸ (MorphismProperty.arrow_mk_iso_iff (P := @IsFinite)
      (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U))).mp inferInstance⟩

/-- **Stacks Project, Tag 0BFP.** Let `f : Y ⟶ X` be a proper birational morphism, where `X` is
Noetherian and `Y` is reduced.  Then `f` is an isomorphism over a neighbourhood of every point
whose fibre is finite and whose local ring is a normal domain. -/
@[stacks 0BFP "finite_fibre_normal", ega "III 4.4.9" "proper case"]
theorem exists_isIso_restrict_of_finite_fiber_of_normal
    {X Y : Scheme.{u}} [IsNoetherian X] (f : Y ⟶ X) [IsProper f] [IsReduced Y]
    (hf : IsBirational f) (x : X) (hfinite : (f ⁻¹' {x}).Finite)
    [IsDomain (X.presheaf.stalk x)] [IsIntegrallyClosed (X.presheaf.stalk x)] :
    ∃ U : X.Opens, x ∈ U ∧ IsIso (f ∣_ U) := by
  obtain ⟨U, hxU, hU, _, _⟩ := exists_finite_integral_affine_neighbourhood f x hfinite
  have hbir := hf.morphismRestrict U
  have := integral_of_reduced_birational_to_integral _ hbir
  have : IsAffine U.toScheme := hU
  let xU : U.toScheme := ⟨x, hxU⟩
  have : IsIso (U.ι.stalkMap xU) := inferInstance
  let e : X.presheaf.stalk x ≃+* U.toScheme.presheaf.stalk xU :=
    (asIso (U.ι.stalkMap xU)).commRingCatIsoToRingEquiv
  have : IsIntegrallyClosed (U.toScheme.presheaf.stalk xU) := .of_equiv e
  obtain ⟨W, hxW, hW⟩ := exists_isIso_morphismRestrict_of_isFinite (f ∣_ U) hbir xU
  have hiso : IsIso (f ∣_ U.ι ''ᵁ W) :=
    ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictRestrict f U W)).mp hW
  exact ⟨U.ι ''ᵁ W, ⟨xU, hxW, rfl⟩, hiso⟩

/-- If `a ≫ b` and `b ≫ c` are isomorphisms, then so is `b`. -/
lemma isIso_of_isIso_comp_left_and_right {C : Type*} [Category C]
    {A B D E : C} (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E)
    [IsIso (a ≫ b)] [IsIso (b ≫ c)] : IsIso b := by
  have : IsSplitEpi b := IsSplitEpi.mk' ⟨inv (a ≫ b) ≫ a, by
    rw [Category.assoc, IsIso.inv_hom_id]⟩
  have : IsSplitMono b := IsSplitMono.mk' ⟨c ≫ inv (b ≫ c), by
    rw [← Category.assoc, IsIso.hom_inv_id]⟩
  exact isIso_of_mono_of_isSplitEpi b

end AlgebraicGeometry

end
