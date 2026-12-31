/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Divisors.DivisorFunctions.Defs
public import SchemeTheory.Divisors.StrictNormalCrossings.Defs
public import SchemeTheory.MorphismsOfSchemes.KummerCover.Defs
public import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Defs
public import SchemeTheory.PropertiesOfSchemes.Regular
import Mathlib.Data.ENat.BigOperators
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.Tactic
import Preliminaries.CommutativeAlgebra.KummerAlgebra.Cyclic
import Preliminaries.Topology.Dimension.Codimension
import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
import SchemeTheory.Divisors.DivisorFunctions.Basic
import SchemeTheory.Divisors.StrictNormalCrossings.LocalEquations
import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
import SchemeTheory.MorphismsOfSchemes.NormalizationIn.GenericFibre
import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
import SchemeTheory.PropertiesOfSchemes.Serre

/-!
# Normalized cyclic covers are locally images of Kummer covers

Let `z` be a nonzero function on a regular integral Noetherian scheme `Y` whose divisor is supported
in a strict normal crossings divisor.

## Main results

* `AlgebraicGeometry.exists_isFinite_surjective_kummerCover_eq`: the normalization of `Y` in
  $K[t]/(t^w - z)$ is locally the image of a Kummer cover under a finite surjective morphism.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.37.
-/

public section

open CategoryTheory Limits TopologicalSpace Order Polynomial

universe u

namespace AlgebraicGeometry

open Scheme

/-- An injective finite homomorphism from the ring of the relative normalization over an affine open
subset gives a finite surjective morphism onto the part of the normalization over this subset. -/
theorem exists_isFinite_surjective_pullback_normalization {X Y : Scheme.{u}} (g : X ⟶ Y)
    [QuasiCompact g] [QuasiSeparated g] (U : Y.affineOpens) {S : Type u} [CommRing S]
    [Algebra Γ(Y, U) S] (h : letI := (g.app U.1).hom.toAlgebra
      ∃ ψ : integralClosure Γ(Y, U) Γ(X, g ⁻¹ᵁ U.1) →ₐ[Γ(Y, U)] S,
        Function.Injective ψ ∧ ψ.toRingHom.Finite) :
    ∃ υ : Spec (.of S) ⟶ pullback g.fromNormalization U.1.ι, IsFinite υ ∧ Surjective υ ∧
      υ ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) S)) ≫ U.2.isoSpec.inv := by
  let := (g.app U.1).hom.toAlgebra
  obtain ⟨ψ, hψ, hψf⟩ := h
  let υ₀ := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  have h1 : IsFinite υ₀ := (IsFinite.SpecMap_iff _).2 hψf
  have h2 : Surjective υ₀ := ⟨hψf.to_isIntegral.comap_surjective hψ⟩
  let N : Spec (.of (integralClosure Γ(Y, U) Γ(X, g ⁻¹ᵁ U.1))) ⟶ g.normalization :=
    g.normalizationOpenCover.f U
  have : IsOpenImmersion N := g.normalizationOpenCover.map_prop U
  have h3 := (IsOpenImmersion.isPullback
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, g ⁻¹ᵁ U.1)))) ≫
      U.2.isoSpec.inv) N U.1.ι g.fromNormalization
    ((g.ι_fromNormalization U).trans
      ((congrArg (_ ≫ ·) U.2.isoSpec_inv_ι.symm).trans (Category.assoc _ _ _).symm))
    ((congrArg (g.fromNormalization ⁻¹ᵁ ·) (Scheme.Opens.opensRange_ι _)).trans
      (g.fromNormalization_preimage U))).flip
  refine ⟨υ₀ ≫ h3.isoPullback.hom, inferInstance, inferInstance, ?_⟩
  rw [Category.assoc, h3.isoPullback_hom_snd, ← Category.assoc, ← Spec.map_comp]
  exact congrArg (Spec.map · ≫ _) (CommRingCat.hom_ext ψ.comp_algebraMap)

variable {Y : Scheme.{u}} [IsIntegral Y]

/-- The sections of $\operatorname{Spec}(L)$ over the preimage of a nonempty open subset of `Y` are
`L`, and a section over this subset goes to the image of its germ at the generic point. -/
theorem exists_ringHom_specOfFunctionField {L : CommRingCat.{u}} (φ : Y.functionField ⟶ L)
    {U : Y.Opens} (hη : genericPoint Y ∈ U) :
    ∃ ε : Γ(Spec L, specOfFunctionField φ ⁻¹ᵁ U) →+* L, Function.Injective ε ∧
      ∀ b, ε ((specOfFunctionField φ).app U b) = φ (Y.presheaf.germ U (genericPoint Y) hη b) := by
  have hg := specOfFunctionField_preimage φ hη
  let i : specOfFunctionField φ ⁻¹ᵁ U ≅ ⊤ := eqToIso hg
  let ε : Γ(Spec L, specOfFunctionField φ ⁻¹ᵁ U) ⟶ L :=
    (Spec L).presheaf.map i.inv.op ≫ (Scheme.ΓSpecIso L).hom
  have hε : (specOfFunctionField φ).app U ≫ ε = Y.presheaf.germ U (genericPoint Y) hη ≫ φ := by
    have h1 : (Spec L).presheaf.map (homOfLE le_top).op ≫ (Spec L).presheaf.map i.inv.op = 𝟙 _ :=
      ((Spec L).presheaf.map_comp _ _).symm.trans ((Spec L).presheaf.map_id _)
    simp only [ε, specOfFunctionField_app φ hη, Category.assoc, reassoc_of% h1,
      Iso.inv_hom_id, Category.comp_id]
  exact ⟨ε.hom, (ConcreteCategory.bijective_of_isIso ε).1, fun b ↦ congr($hε b)⟩

/-- Let `S` be an algebra over the sections over an affine open `U` of `Y`.  If every integral
algebra in `L` has an injective finite homomorphism to `S`, then $\operatorname{Spec}(S)$ has a
finite surjective morphism onto the part of the normalization of `Y` in `L` over `U`. -/
theorem exists_isFinite_surjective_pullback_normalizationIn {L : CommRingCat.{u}}
    (φ : Y.functionField ⟶ L) (U : Y.affineOpens) (hη : genericPoint Y ∈ U.1) {S : Type u}
    [CommRing S] [Algebra Γ(Y, U) S]
    (h : ∀ (A : Type u) [CommRing A] [Algebra Γ(Y, U) A] [Algebra.IsIntegral Γ(Y, U) A]
      (j : A →+* L), Function.Injective j →
      (∀ b, j (algebraMap _ A b) = φ (Y.presheaf.germ U.1 (genericPoint Y) hη b)) →
      ∃ ψ : A →ₐ[Γ(Y, U)] S, Function.Injective ψ ∧ ψ.toRingHom.Finite) :
    ∃ υ : Spec (.of S) ⟶ pullback (fromNormalizationIn φ) U.1.ι, IsFinite υ ∧ Surjective υ ∧
      υ ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) S)) ≫ U.2.isoSpec.inv := by
  obtain ⟨ε, hεi, hε⟩ := exists_ringHom_specOfFunctionField φ hη
  refine exists_isFinite_surjective_pullback_normalization _ U ?_
  let := ((specOfFunctionField φ).app U.1).hom.toAlgebra
  exact h _ (ε.comp (integralClosure _ _).val.toRingHom) (hεi.comp Subtype.val_injective) hε

variable {w : ℕ} [NeZero w]

/-- If the restriction of `z` to an affine open `U` is a unit times a monomial in elements which
form at every point part of a regular system of parameters, then the Kummer cover of these elements
factors over the normalization of `Y` in $K[t]/(t^w - z)$ by a finite surjective morphism. -/
theorem exists_isFinite_surjective_of_eq_unit_mul_prod_pow (hY : IsRegular Y)
    (hw : IsUnit (w : Γ(Y, ⊤))) {ζ : Γ(Y, ⊤)} (hζ : IsPrimitiveRoot ζ w) {z : Γ(Y, ⊤)} (hz : z ≠ 0)
    {U : Y.affineOpens} [Nonempty U.1] {ι : Type u} [Fintype ι] (a : ι → Γ(Y, U)) (u : Γ(Y, U)ˣ)
    (m : ι → ℕ) (ha : ∀ (p : Ideal Γ(Y, U)) [p.IsPrime],
      IsPartOfRegularParametersAt (Option.elim · (u : Γ(Y, U)) a) p)
    (hzu : Y.presheaf.map (homOfLE le_top).op z = (u : Γ(Y, U)) * ∏ i, a i ^ m i) :
    ∃ υ : Spec (.of (KummerAlgebra (Option.elim · (u : Γ(Y, U)) a) w)) ⟶
        pullback (fromNormalizationIn (CommRingCat.ofHom
          (AdjoinRoot.of (X ^ w - C (Y.germToFunctionField ⊤ z))))) U.1.ι,
      IsFinite υ ∧ Surjective υ ∧ υ ≫ pullback.snd _ _ =
        kummerCover (Option.elim · (u : Γ(Y, U)) a) w ≫ U.2.isoSpec.inv := by
  let res : Γ(Y, ⊤) →+* Γ(Y, U) := (Y.presheaf.map (homOfLE le_top).op).hom
  have hres : Function.Injective res := map_injective_of_isIntegral Y (homOfLE le_top)
  have := functionField_isFractionRing_of_isAffineOpen Y U.1 U.2
  have : IsRegularRing Γ(Y, U) := ((isRegular_tfae_cover Y).out 1 2 rfl rfl).1 hY U
  have hzK : Y.germToFunctionField ⊤ z = algebraMap Γ(Y, U) Y.functionField (res z) :=
    (Y.presheaf.germ_res_apply (homOfLE le_top) _ _ z).symm
  rw [hzK]
  have hη : genericPoint Y ∈ U.1 := (genericPoint_spec Y).mem_open_set_iff U.1.isOpen |>.2
    (by simpa using ‹Nonempty U.1›)
  have hζ' : IsPrimitiveRoot (algebraMap Γ(Y, U) Y.functionField (res ζ)) w :=
    (hζ.map_of_injective hres).map_of_injective (IsFractionRing.injective _ _)
  obtain ⟨ξ, hξ⟩ := hζ'.isUnit (NeZero.ne w)
  exact exists_isFinite_surjective_pullback_normalizationIn _ U hη fun A _ _ _ j hj hjB ↦
    KummerAlgebra.exists_injective_finite_algHom (u : Γ(Y, U)) a m Y.functionField ha
      (by simpa using hw.map res) (ζ := ξ) (IsPrimitiveRoot.coe_units_iff.1 (hξ ▸ hζ'))
      ((map_ne_zero_iff _ hres).2 hz) hzu j hj hjB

/-- **Lemma 9.37 (1)** (`lem:vanishing-quotient-rational`).

Source statement: "For every $y \in Y$, there exist an integral affine open neighborhood
$Y_1 = \operatorname{Spec}(B_1)$ of $y$, elements $z_1,\dots,z_c \in B_1$, and a unit $u$ of $B_1$
with the following properties: the elements $z_1,\dots,z_c$ are as in Lemma 9.20, and the zero loci
of these elements are the intersections with $Y_1$ of the components of $D$ meeting $Y_1$; the
morphism $g\colon U \to Y_1$ of Lemma 9.20 defined by $z_1,\dots,z_c$, $u$, and $w$ is the composite
of a finite surjective morphism $\upsilon\colon U \to \overline{V} \times_Y Y_1$ with the projection
$\overline{V} \times_Y Y_1 \to Y_1$."

The components of `D` are the closures of the points of `T`, and `Z` is the support of `D`.  The
condition on $\operatorname{div}(z)$ is that `Z` contains the points of codimension one at which `z`
has nonzero order.  The family of the $z_j$ is indexed by the generic points of the components which
meet $Y_1$.  Instead of a scheme over $\mathbb{Q}$ it suffices that `w` is a unit on `Y`, and `Y`
need not be excellent. -/
@[paper Lan26m "lem:vanishing-quotient-rational" "(1)"]
theorem exists_isFinite_surjective_kummerCover_eq [IsNoetherian Y] (hY : IsRegular Y)
    (hw : IsUnit (w : Γ(Y, ⊤))) {ζ : Γ(Y, ⊤)} (hζ : IsPrimitiveRoot ζ w) {T : Set Y}
    (hT : ∀ t ∈ T, coheight t = 1) {Z : Closeds Y} (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    (hD : HasStrictNormalCrossingsSupport Z) {z : Γ(Y, ⊤)} (hz : z ≠ 0)
    (hzZ : ∀ x, coheight x = 1 → Y.ord (Y.germToFunctionField ⊤ z) x ≠ 0 → x ∈ Z) (y : Y) :
    ∃ Y₁ : Y.affineOpens, y ∈ Y₁.1 ∧ ∃ (a : {t : Y // t ∈ T ∧ t ∈ Y₁.1} → Γ(Y, Y₁))
      (u : Γ(Y, Y₁)ˣ),
      (∀ (p : Ideal Γ(Y, Y₁)) [p.IsPrime],
        IsPartOfRegularParametersAt (Option.elim · (u : Γ(Y, Y₁)) a) p) ∧
      (∀ t, (Y₁.1 : Set Y) \ Y.basicOpen (a t) = closure {t.1} ∩ Y₁.1) ∧
      ∃ υ : Spec (.of (KummerAlgebra (Option.elim · (u : Γ(Y, Y₁)) a) w)) ⟶
          pullback (fromNormalizationIn (CommRingCat.ofHom
            (AdjoinRoot.of (X ^ w - C (Y.germToFunctionField ⊤ z))))) Y₁.1.ι,
        IsFinite υ ∧ Surjective υ ∧ υ ≫ pullback.snd _ _ =
          kummerCover (Option.elim · (u : Γ(Y, Y₁)) a) w ≫ Y₁.2.isoSpec.inv := by
  have := isNormal_of_isRegular Y hY
  have hzZ' (x : Y) (hx : coheight x = 1) (hxz : x ∉ Y.basicOpen z) : x ∈ Z := by
    refine hzZ x hx ?_
    rw [← algebraMap_germ_eq_germToFunctionField Y (U := ⊤) (x := x) trivial z]
    refine (ord_algebraMap_stalk_pos hx ?_ fun h ↦ hxz ((Y.mem_basicOpen z x trivial).2 h)).ne'
    exact (map_ne_zero_iff _ (germ_injective_of_isIntegral Y (U := ⊤) x trivial)).2 hz
  obtain ⟨U, hy, _, a, u, m, ha, hzu⟩ := exists_affineOpens_eq_unit_mul_prod_pow hY hT hZ hD hz
    hzZ' y
  have : Nonempty U.1 := ⟨⟨y, hy⟩⟩
  have hp := isPartOfRegularParametersAt_of_ideal_eq_span hY hT hZ hD a u ha
  refine ⟨U, hy, a, u, hp, fun t ↦ Set.ext fun x ↦ ?_,
    exists_isFinite_surjective_of_eq_unit_mul_prod_pow hY hw hζ hz a u m hp hzu⟩
  exact ⟨fun h ↦ ⟨(notMem_basicOpen_iff_of_ideal_eq_span (ha t) h.1).1 h.2, h.1⟩,
    fun h ↦ ⟨h.2, (notMem_basicOpen_iff_of_ideal_eq_span (ha t) h.2).2 h.1⟩⟩

end AlgebraicGeometry
