/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Geometric/BirationalIsomorphismLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.SpreadingOut
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.Topology.Maps.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Defs
public import SchemeTheory.MorphismsOfSchemes.Valuative.LocalExtension
public import SchemeTheory.MorphismsOfSchemes.Valuative.LocalUniqueness
public import SchemeTheory.PropertiesOfSchemes.GermInjective
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.Surjective
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.ZariskisMainTheorem
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.Varieties.FindingAffineOpens.OpenImmersionCriterion

/-!
# The isomorphism locus of a proper birational morphism at a normal point

Let `f : Y ⟶ X` be a proper birational morphism from a reduced scheme to a Noetherian scheme,
and let `x` be a point of `X` whose local ring is normal. Then `f` is an isomorphism over a
neighbourhood of `x` as soon as the fibre over `x` is finite, and — more generally — `x` lies
in the maximal open over which `f` is an isomorphism as soon as `f` is quasi-finite at some
point above `x`.

## Main results

* `AlgebraicGeometry.exists_isIso_restrict_of_finite_fiber_of_normal`: a proper birational
  morphism from a reduced scheme is an isomorphism over a neighbourhood of a point with finite
  fibre and normal local ring.

## Implementation notes

The maximal open is expressed as the greatest open `U` for which the restriction `f ∣_ U` is an
isomorphism, and `mem_maximal_isomorphism_open_of_exists_isIso_restrict` is the bridge from the
intrinsic local-neighbourhood form to membership in it. Normality is expressed by the predicate
`IsNormalRing` on the local ring, that is, by every localization at a prime being an integrally
closed domain; for a local ring this is the same as being a normal domain.

For a finite fibre, Zariski's main theorem gives an affine neighbourhood over which `f` is
finite, and on it the sections upstairs form a finite algebra inside the function field which,
by integral closedness, agrees with the base after inverting one element. For a quasi-finite
point the argument is at the level of local rings: quasi-finiteness makes the residue field
extension finite and the closed fibre zero-dimensional, so the stalk map is an isomorphism, and
that isomorphism spreads out to an open neighbourhood.

## References

* [Stacks Project, Tag 0BFP](https://stacks.math.columbia.edu/tag/0BFP)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

/-- A reduced scheme birational to an integral scheme is integral. -/
theorem integral_of_reduced_birational_to_integral
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsReduced X] [IsIntegral Y]
    (hf : IsBirational f) : IsIntegral X := by
  have hηY : genericPoint Y ∈ genericPoints Y := by
    simp [genericPoints_eq_singleton]
  obtain ⟨η, hη, hmap⟩ := hf.bijOn.surjOn hηY
  have hsingleton : genericPoints X = {η} := by
    ext z
    constructor
    · intro hz
      have hzY := hf.bijOn.mapsTo hz
      have hzy : f z = genericPoint Y := by
        simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using hzY
      exact Set.mem_singleton_iff.mpr (hf.bijOn.injOn hz hη (hzy.trans hmap.symm))
    · intro hz
      simpa only [Set.mem_singleton_iff] using hz ▸ hη
  have hdense : closure ({η} : Set X) = Set.univ := by
    simpa [hsingleton] using (genericPoints.closure (α := X))
  have : IrreducibleSpace X := by
    have hI : IsIrreducible (Set.univ : Set X) := hdense ▸ isIrreducible_singleton.closure
    exact { isPreirreducible_univ := hI.2, toNonempty := ⟨hI.1.some⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- Generic points lying in the range of an open immersion remain generic in its source. -/
private theorem genericPoints_preimage_of_isOpenImmersion
    {X Y : Scheme.{u}} (i : X ⟶ Y) [IsOpenImmersion i]
    {x : X} (hx : i x ∈ genericPoints Y) : x ∈ genericPoints X := by
  have hmeet : (closure {i x} ∩ Set.range i).Nonempty :=
    ⟨i x, subset_closure (Set.mem_singleton _), ⟨x, rfl⟩⟩
  have hpre : i ⁻¹' closure {i x} ∈ irreducibleComponents X :=
    preimage_mem_irreducibleComponents hx i.isOpenEmbedding hmeet
  change closure {x} ∈ irreducibleComponents X
  rw [i.isOpenEmbedding.closure_eq_preimage_closure_image]
  simpa using hpre

/-- Birationality is preserved by restriction to an open in the target. -/
theorem birational_morphismRestrict
    {X Y : Scheme.{u}} (f : X ⟶ Y) (hf : IsBirational f)
    (U : Y.Opens) : IsBirational (f ∣_ U) := by
  let V := f ⁻¹ᵁ U
  have hcomm : (f ∣_ U) ≫ U.ι = V.ι ≫ f := morphismRestrict_ι f U
  have hmap (z : V) : U.ι ((f ∣_ U) z) = f (V.ι z) := by
    have h := congrArg (fun g : V.toScheme ⟶ Y => g z) hcomm
    change U.ι ((f ∣_ U) z) = f (V.ι z) at h
    exact h
  refine ⟨Set.BijOn.mk ?_ ?_ ?_, ?_⟩
  · intro z hz
    apply genericPoints_preimage_of_isOpenImmersion U.ι
    rw [hmap z]
    exact hf.bijOn.mapsTo (AlgebraicGeometry.genericPoints_map_of_openImmersion V.ι hz)
  · intro z hz z' hz' h
    apply V.ι.isOpenEmbedding.injective
    apply hf.bijOn.injOn
      (AlgebraicGeometry.genericPoints_map_of_openImmersion V.ι hz)
      (AlgebraicGeometry.genericPoints_map_of_openImmersion V.ι hz')
    calc
      f (V.ι z) = U.ι ((f ∣_ U) z) := (hmap z).symm
      _ = U.ι ((f ∣_ U) z') := congrArg U.ι h
      _ = f (V.ι z') := hmap z'
  · intro y hy
    have hy' : U.ι y ∈ genericPoints Y :=
      AlgebraicGeometry.genericPoints_map_of_openImmersion U.ι hy
    obtain ⟨z, hz, hzy⟩ := hf.bijOn.surjOn hy'
    have hzV : z ∈ V := by
      change f z ∈ U
      rw [hzy]
      exact y.2
    let z' : V := ⟨z, hzV⟩
    refine ⟨z', genericPoints_preimage_of_isOpenImmersion V.ι hz, ?_⟩
    apply U.ι.isOpenEmbedding.injective
    simpa only [hmap z', z', Scheme.Opens.ι_apply] using hzy
  · intro z hz
    have hfg : IsIso (f.stalkMap (V.ι z)) :=
      hf.isIso_stalkMap _ (AlgebraicGeometry.genericPoints_map_of_openImmersion V.ι hz)
    exact (MorphismProperty.arrow_mk_iso_iff (P := .isomorphisms _)
      (morphismRestrictStalkMap f U z)).mpr hfg

/-- A finite algebra inside the fraction field becomes equal to the base near a normal
localization. -/
@[ega "IV 8.12.12" "special case"]
private theorem exists_localizedModuleMap_bijective_of_finite_of_normal_atPrime
    (R S : Type*) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [IsNoetherianRing R] [Module.Finite R S]
    (p : Ideal R) [p.IsPrime]
    [IsIntegrallyClosed (Localization.AtPrime p)]
    (i : S →ₐ[R] FractionRing R) (hi : Function.Injective i) :
    ∃ r ∉ p, Function.Bijective
      ((LocalizedModule.map (Submonoid.powers r)) (Algebra.linearMap R S)) := by
  classical
  have hRS : Function.Injective (algebraMap R S) := by
    intro a b hab
    apply IsFractionRing.injective R (FractionRing R)
    simpa using congrArg i hab
  let : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hRS
  let M := p.primeCompl
  let T := Localization (Algebra.algebraMapSubmonoid S M)
  let : Algebra (Localization.AtPrime p) T := inferInstance
  let : IsScalarTower R (Localization.AtPrime p) T := inferInstance
  let : Algebra (Localization.AtPrime p) (FractionRing R) := inferInstance
  let : IsScalarTower R (Localization.AtPrime p) (FractionRing R) := inferInstance
  let : IsFractionRing (Localization.AtPrime p) (FractionRing R) := inferInstance
  let : Module.Finite (Localization.AtPrime p) T := inferInstance
  let : Algebra.IsIntegral (Localization.AtPrime p) T := inferInstance
  let : IsDomain T := inferInstance
  have hd : ∀ y : Algebra.algebraMapSubmonoid S M, IsUnit (i y) := by
    intro y
    obtain ⟨r, hr, hy⟩ := y.property
    have hr0 : r ≠ 0 := by
      intro he
      subst r
      exact hr (Ideal.zero_mem _)
    have hy0 : (y : S) ≠ 0 := by
      rw [← hy]
      simpa using hRS.ne hr0
    exact isUnit_iff_ne_zero.mpr (by simpa using hi.ne hy0)
  let jR : T →ₐ[R] FractionRing R := IsLocalization.liftAlgHom hd
  have hj : Function.Injective jR := by
    apply IsLocalization.injective_of_map_algebraMap_zero
      (R := S) (M := Algebra.algebraMapSubmonoid S M) T jR.toRingHom
    intro s hs
    have hs' : i s = 0 := by simpa [jR] using hs
    have hs0 : s = 0 := hi (by simpa using hs')
    simp [hs0]
  have hcomm (a : Localization.AtPrime p) :
      jR (algebraMap (Localization.AtPrime p) T a) =
        algebraMap (Localization.AtPrime p) (FractionRing R) a := by
    have heq :
        jR.toRingHom.comp (algebraMap (Localization.AtPrime p) T) =
          algebraMap (Localization.AtPrime p) (FractionRing R) := by
      apply IsLocalization.ringHom_ext M
      ext r
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) T,
        ← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) (FractionRing R)]
      exact jR.commutes r
    exact congrArg (fun g : Localization.AtPrime p →+* FractionRing R => g a) heq
  let j : T →ₐ[Localization.AtPrime p] FractionRing R :=
    { jR with commutes' := hcomm }
  have hbij : Function.Bijective (algebraMap (Localization.AtPrime p) T) := by
    constructor
    · intro a b hab
      apply IsFractionRing.injective (Localization.AtPrime p) (FractionRing R)
      have h := congrArg jR hab
      rw [hcomm, hcomm] at h
      exact h
    · intro t
      obtain ⟨a, ha⟩ :=
        (isIntegrallyClosed_iff (FractionRing R)).mp
          (inferInstance : IsIntegrallyClosed (Localization.AtPrime p))
          ((Algebra.IsIntegral.isIntegral t).map j)
      refine ⟨a, hj ?_⟩
      change (algebraMap (Localization.AtPrime p) (FractionRing R)) a = jR t at ha
      simpa only [hcomm] using ha
  let : IsLocalizedModule p.primeCompl
      (↑(IsScalarTower.toAlgHom R S T) : S →ₗ[R] T) :=
    isLocalizedModule_iff_isLocalization.mpr inferInstance
  have hmap :
      (IsLocalizedModule.map p.primeCompl (Algebra.linearMap R (Localization.AtPrime p))
        (IsScalarTower.toAlgHom R S T).toLinearMap) (Algebra.linearMap R S) =
        (Algebra.linearMap (Localization.AtPrime p) T).restrictScalars R := by
    exact IsLocalizedModule.map_linearMap_of_isLocalization (Localization.AtPrime p) T p
  have hf : Function.Bijective
      ((IsLocalizedModule.map p.primeCompl
        (Algebra.linearMap R (Localization.AtPrime p))
        (↑(IsScalarTower.toAlgHom R S T) : S →ₗ[R] T))
        (Algebra.linearMap R S)) := by
    have hfun := congrArg
      (fun f : Localization.AtPrime p →ₗ[R] T => Function.Bijective f) hmap
    exact hfun.mpr hbij
  let : Module.FinitePresentation R S := Module.finitePresentation_of_finite R S
  exact Module.FinitePresentation.exists_notMem_bijective (Algebra.linearMap R S)
    p (Algebra.linearMap R (Localization.AtPrime p))
    (↑(IsScalarTower.toAlgHom R S T) : S →ₗ[R] T) hf

/-- Bijectivity of a localized module map gives bijectivity of the corresponding
localized ring map. -/
private theorem awayMap_bijective_of_localizedModuleMap_bijective
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (r : R)
    (h : Function.Bijective
      ((LocalizedModule.map (Submonoid.powers r)) (Algebra.linearMap R S))) :
    Function.Bijective (Localization.awayMap (algebraMap R S) r) := by
  let Q := Localization.Away ((algebraMap R S) r)
  let T := Localization.Away r
  let : Algebra R Q := inferInstance
  let : IsScalarTower R S Q := inferInstance
  let : Algebra T Q := localizationAlgebra (Submonoid.powers r) S
  let : IsScalarTower R T Q := isScalarTower_localizationAlgebra (Submonoid.powers r) S
  let : IsLocalizedModule (Submonoid.powers r)
      (↑(IsScalarTower.toAlgHom R S Q) : S →ₗ[R] Q) :=
    isLocalizedModule_iff_isLocalization.mpr inferInstance
  have hloc :=
    (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
      (Algebra.linearMap R T)
      (↑(IsScalarTower.toAlgHom R S Q) : S →ₗ[R] Q)).mpr h
  have hlin := IsLocalization.map_linearMap_eq_toLinearMap_mapₐ
    (A := S) (Submonoid.powers r) T Q
  have haway : (IsLocalization.mapₐ (Submonoid.powers r) T T Q
      (Algebra.ofId R S)).toRingHom =
      Localization.awayMap (algebraMap R S) r := by
    apply IsLocalization.ringHom_ext (Submonoid.powers r)
    ext x
    simp [IsLocalization.mapₐ, Localization.awayMap, IsLocalization.Away.map]
    rfl
  have hfun := congrArg (fun l : T →ₗ[R] Q => Function.Bijective l) hlin
  have hmap : Function.Bijective
      (IsLocalization.mapₐ (Submonoid.powers r) T T Q (Algebra.ofId R S)) :=
    hfun.mp hloc
  rw [← haway]
  exact hmap

/-- Bijectivity of a principal localization map is independent of the chosen localization
rings. -/
private theorem awayMap_bijective_of_awayMap_bijective
    {R S Rr Sr : Type*} [CommRing R] [CommRing S]
    [CommRing Rr] [CommRing Sr] [Algebra R Rr] [Algebra S Sr]
    (f : R →+* S) (r : R)
    [IsLocalization.Away r Rr] [IsLocalization.Away (f r) Sr]
    (h : Function.Bijective (Localization.awayMap f r)) :
    Function.Bijective (IsLocalization.Away.map Rr Sr f r) := by
  constructor
  · exact (IsLocalization.Away.map_injective_iff Sr f r).mpr
      ((IsLocalization.Away.map_injective_iff
        (Localization.Away (f r)) f r).mp h.1)
  · exact (IsLocalization.Away.map_surjective_iff Rr Sr f r).mpr
      ((IsLocalization.Away.map_surjective_iff
        (Localization.Away r) (Localization.Away (f r)) f r).mp h.2)

/-- A birational morphism of integral schemes maps the generic point to the generic point, with
an isomorphism on the stalk there. -/
private theorem map_genericPoint_of_isBirational {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (hf : IsBirational f) :
    f (genericPoint X) = genericPoint Y ∧ IsIso (f.stalkMap (genericPoint X)) := by
  have hη : genericPoint X ∈ genericPoints X := by simp [genericPoints_eq_singleton]
  exact ⟨by simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using
    hf.bijOn.mapsTo hη, hf.isIso_stalkMap _ hη⟩

/-- An affine open on which some germ is injective is integral. -/
private theorem isIntegral_of_germ_injective {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {x : X} {hx : x ∈ U} [IsDomain (X.presheaf.stalk x)]
    (hinj : Function.Injective (X.presheaf.germ U x hx)) : IsIntegral U := by
  let : IsDomain Γ(X, U) := hinj.isDomain _
  have : IsIntegral (Spec Γ(X, U)) := inferInstance
  exact IsIntegral.of_isIso hU.isoSpec.inv

/-- The finite neighbourhood can be chosen affine and integral. -/
private theorem exists_finite_integral_affine_neighbourhood
    {X Y : Scheme.{u}} [IsNoetherian X] (f : Y ⟶ X) [IsProper f]
    (x : X) (hfinite : (f ⁻¹' {x}).Finite)
    [IsDomain (X.presheaf.stalk x)] :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ IsIntegral U ∧ IsFinite (f ∣_ U) := by
  obtain ⟨V, hxV, hfiniteV⟩ :=
    exists_isFinite_morphismRestrict_of_finite_preimage_singleton f x hfinite
  obtain ⟨U, hxU, hU, hUV, hinj⟩ := X.exists_le_and_germ_injective x V hxV
  have heq : V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U := by
    simp [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hUV]
  have hfin : IsFinite (f ∣_ U) := by
    let : IsFinite (f ∣_ V) := hfiniteV
    let : MorphismProperty.RespectsIso (@IsFinite) := by
      apply MorphismProperty.RespectsIso.mk
      · intro A B C e g hg
        let : IsFinite g := hg
        infer_instance
      · intro A B C e g hg
        let : IsFinite g := hg
        infer_instance
    have hfin' : IsFinite ((f ∣_ V) ∣_ (V.ι ⁻¹ᵁ U)) :=
      inferInstance
    exact heq ▸ ((MorphismProperty.arrow_mk_iso_iff (P := @IsFinite)
      (morphismRestrictRestrict f V (V.ι ⁻¹ᵁ U))).mp hfin')
  exact ⟨U, hxU, hU, isIntegral_of_germ_injective hU hinj, hfin⟩

/-- The generic stalk of an integral scheme is a fraction field of the sections on an
affine open. -/
private theorem isFractionRing_stalk_of_eq_genericPoint
    (Z : Scheme.{u}) [IsIntegral Z] (W : Z.Opens) (hW : IsAffineOpen W)
    [Nonempty W] (z : Z) (hzW : z ∈ W) (hz : z = genericPoint Z) :
    let : Algebra Γ(Z, W) (Z.presheaf.stalk z) :=
      (Z.presheaf.germ W z hzW).hom.toAlgebra
    IsFractionRing Γ(Z, W) (Z.presheaf.stalk z) := by
  subst z
  exact functionField_isFractionRing_of_isAffineOpen Z W hW

/-- **Stacks Project, Tag 0BFP (finite fibre, normal local ring).**
Let `f : Y ⟶ X` be a proper birational morphism, where `X` is Noetherian and `Y`
is reduced. The morphism is an isomorphism over a neighbourhood of every point whose fibre
is finite and whose local ring is a normal domain. -/
@[stacks 0BFP "finite_fibre_normal", ega "III 4.4.9" "proper case"]
public theorem exists_isIso_restrict_of_finite_fiber_of_normal
    {X Y : Scheme.{u}} [IsNoetherian X] (f : Y ⟶ X) [IsProper f] [IsReduced Y]
    (hf : IsBirational f) (x : X) (hfinite : (f ⁻¹' {x}).Finite)
    [IsDomain (X.presheaf.stalk x)] [IsIntegrallyClosed (X.presheaf.stalk x)] :
    ∃ U : X.Opens, x ∈ U ∧ IsIso (f ∣_ U) := by
  obtain ⟨U, hxU, hAffine, hIntegral, hFinite⟩ :=
    exists_finite_integral_affine_neighbourhood f x hfinite
  let g := f ∣_ U
  let : IsIntegral U := hIntegral
  let : IsFinite g := hFinite
  let : IsReduced (f ⁻¹ᵁ U) := inferInstance
  have hbir : IsBirational g := birational_morphismRestrict f hf U
  let : IsIntegral (f ⁻¹ᵁ U) :=
    integral_of_reduced_birational_to_integral g hbir
  let : IsAffine U.toScheme := hAffine
  let T : U.toScheme.Opens := ⊤
  have hT : IsAffineOpen T := isAffineOpen_top U.toScheme
  let xU : U.toScheme := ⟨x, hxU⟩
  have : IsIso (U.ι.stalkMap xU) := inferInstance
  let eStalk : (X.presheaf.stalk x) ≃+* (U.toScheme.presheaf.stalk xU) :=
    (asIso (U.ι.stalkMap xU)).commRingCatIsoToRingEquiv
  let : IsIntegrallyClosed (U.toScheme.presheaf.stalk xU) :=
    IsIntegrallyClosed.of_equiv eStalk
  let p : Ideal Γ(U.toScheme, T) :=
    (hT.primeIdealOf ⟨xU, by simp [T]⟩).asIdeal
  let : p.IsPrime := inferInstance
  let : Algebra Γ(U.toScheme, T) (U.toScheme.presheaf.stalk xU) :=
    (U.toScheme.presheaf.germ T xU (by simp [T])).hom.toAlgebra
  let : IsLocalization.AtPrime (U.toScheme.presheaf.stalk xU) p :=
    hT.isLocalization_stalk ⟨xU, by simp [T]⟩
  let : IsIntegrallyClosed (Localization.AtPrime p) :=
    IsIntegrallyClosed.of_equiv
      (IsLocalization.algEquiv p.primeCompl (U.toScheme.presheaf.stalk xU)
        (Localization.AtPrime p)).toRingEquiv
  let : IsLocallyNoetherian U.toScheme := inferInstance
  let : IsNoetherianRing Γ(U.toScheme, T) :=
    IsLocallyNoetherian.component_noetherian ⟨T, hT⟩
  let V : (f ⁻¹ᵁ U).toScheme.Opens := g ⁻¹ᵁ T
  have hV : IsAffineOpen V := hT.preimage g
  have : Nonempty V := by
    simp [V, T]
  let A := Γ(U.toScheme, T)
  let B := Γ((f ⁻¹ᵁ U).toScheme, V)
  let : IsDomain A := inferInstance
  let : IsDomain B := inferInstance
  let : Algebra A B := (g.app T).hom.toAlgebra
  let : Module.Finite A B := g.finite_app T hT
  obtain ⟨heq, _⟩ := map_genericPoint_of_isBirational g hbir
  have hηT : g (genericPoint (f ⁻¹ᵁ U).toScheme) ∈ T := by simp [T]
  let KY := U.toScheme.presheaf.stalk (g (genericPoint (f ⁻¹ᵁ U).toScheme))
  let KZ := (f ⁻¹ᵁ U).toScheme.functionField
  let : Nonempty T := by simp [T]
  let : Algebra A KY :=
    (U.toScheme.presheaf.germ T (g (genericPoint (f ⁻¹ᵁ U).toScheme)) hηT).hom.toAlgebra
  let : IsFractionRing A KY :=
    isFractionRing_stalk_of_eq_genericPoint U.toScheme T hT _ hηT heq
  let : Algebra A KZ :=
    ((g.app T) ≫ (f ⁻¹ᵁ U).toScheme.germToFunctionField V).hom.toAlgebra
  let : IsScalarTower A B KZ := IsScalarTower.of_algebraMap_eq' rfl
  let eRing : KY ≃+* KZ :=
    (asIso (g.stalkMap (genericPoint (f ⁻¹ᵁ U).toScheme))).commRingCatIsoToRingEquiv
  let e : KY ≃ₐ[A] KZ :=
    { eRing with
      commutes' := fun a => by
        change g.stalkMap (genericPoint (f ⁻¹ᵁ U).toScheme)
            (U.toScheme.presheaf.germ T
              (g (genericPoint (f ⁻¹ᵁ U).toScheme)) hηT a) =
          (f ⁻¹ᵁ U).toScheme.germToFunctionField V (g.app T a)
        exact g.germ_stalkMap_apply T (genericPoint (f ⁻¹ᵁ U).toScheme) hηT a }
  let : IsFractionRing A KZ := IsFractionRing.of_algEquiv e
  let i : B →ₐ[A] FractionRing A :=
    (FractionRing.algEquiv A KY).symm.toAlgHom.comp
      (e.symm.toAlgHom.comp (IsScalarTower.toAlgHom A B KZ))
  have hi : Function.Injective i := by
    intro a b hab
    apply (f ⁻¹ᵁ U).toScheme.germToFunctionField_injective V
    exact e.symm.injective ((FractionRing.algEquiv A KY).symm.injective hab)
  obtain ⟨r, hr, hrmod⟩ :=
    exists_localizedModuleMap_bijective_of_finite_of_normal_atPrime A B p i hi
  have hring : Function.Bijective (Localization.awayMap (algebraMap A B) r) :=
    awayMap_bijective_of_localizedModuleMap_bijective A B r hrmod
  let W : U.toScheme.Opens := U.toScheme.basicOpen r
  have hxW : xU ∈ W := by
    change xU ∈ U.toScheme.basicOpen r
    rw [U.toScheme.mem_basicOpen r xU (by simp [T])]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff
      (U.toScheme.presheaf.stalk xU) p r).mpr (by simpa using hr)
  have hW : IsAffineOpen W := hT.basicOpen r
  let : IsLocalization.Away r Γ(U.toScheme, W) := hT.isLocalization_basicOpen r
  let : IsLocalization.Away (g.app T r)
      Γ((f ⁻¹ᵁ U).toScheme, (f ⁻¹ᵁ U).toScheme.basicOpen (g.app T r)) :=
    hV.isLocalization_basicOpen (g.app T r)
  have hring' : Function.Bijective
      (IsLocalization.Away.map Γ(U.toScheme, W)
        Γ((f ⁻¹ᵁ U).toScheme, (f ⁻¹ᵁ U).toScheme.basicOpen (g.app T r))
        (g.app T).hom r) :=
    awayMap_bijective_of_awayMap_bijective (g.app T).hom r hring
  have hApp : IsIso (g.app W) := by
    rw [hT.app_basicOpen_eq_away_map g hV r]
    have : IsIso (CommRingCat.ofHom
        (IsLocalization.Away.map Γ(U.toScheme, W)
          Γ((f ⁻¹ᵁ U).toScheme, (f ⁻¹ᵁ U).toScheme.basicOpen (g.app T r))
          (g.app T).hom r)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hring'
    infer_instance
  have hIsoRestr : IsIso (g ∣_ W) :=
    (isIso_morphismRestrict_iff_isIso_app g hW).mpr hApp
  let W' : X.Opens := U.ι ''ᵁ W
  have hxW' : x ∈ W' := by
    change x ∈ U.ι ''ᵁ W
    exact ⟨xU, hxW, rfl⟩
  have hIsoFinal : IsIso (f ∣_ W') :=
    (MorphismProperty.arrow_mk_iso_iff (P := .isomorphisms _)
      (morphismRestrictRestrict f U W)).mp hIsoRestr
  exact ⟨W', hxW', hIsoFinal⟩

/-- A morphism that becomes an isomorphism both after precomposition and after
postcomposition is itself an isomorphism. -/
lemma isIso_of_isIso_comp_left_and_right {C : Type*} [Category C]
    {A B D E : C} (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E)
    [IsIso (a ≫ b)] [IsIso (b ≫ c)] : IsIso b := by
  let : IsSplitEpi b := IsSplitEpi.mk' ⟨inv (a ≫ b) ≫ a, by
    rw [Category.assoc, IsIso.inv_hom_id]⟩
  let : IsSplitMono b := IsSplitMono.mk' ⟨c ≫ inv (b ≫ c), by
    rw [← Category.assoc, IsIso.hom_inv_id]⟩
  exact isIso_of_mono_of_isSplitEpi b

end AlgebraicGeometry
