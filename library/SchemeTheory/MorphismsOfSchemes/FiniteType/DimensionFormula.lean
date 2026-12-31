/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FiniteType/DimensionFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Preliminaries.Topology.Sober.Defs
import Preliminaries.Topology.Dimension.Equidimensional
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.Topology.Sober.Generization
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
public import Preliminaries.CommutativeAlgebra.IntegralClosure.AlmostIntegral
public import Preliminaries.CommutativeAlgebra.Ideal.Over.HeightOne
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Extension
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Preliminaries.CommutativeAlgebra.DimensionFormula.Basic
public import Preliminaries.Topology.Irreducible.GenericPoints
public import SchemeTheory.ConstructionsOfSchemes.F6Rank128.FiberResidueField
public import SchemeTheory.MorphismsOfSchemes.Dominant.FunctionFieldMap
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import SchemeTheory.MorphismsOfSchemes.FiniteType.UniversallyCatenary
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Schemes.AffineOpenResidueField
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
import Preliminaries.MoreOnAlgebra.Equidimensional.FlatLocal
import Preliminaries.Tags.EgaSgaAttribute
import SchemeTheory.Varieties.Defs.Dimension.ResidueField

/-!
# The dimension formula

Let `f : X ⟶ S` be a morphism of schemes locally of finite type with `S` locally Noetherian, and `x`
a point of `X`. If `X` and `S` are integral and `f` is dominant, then `dim 𝒪_{X,x} + trdeg_{κ(f x)}
κ(x) ≤ dim 𝒪_{S,f x} + trdeg_{R(S)} R(X)`, with equality if `S` is universally catenary. In general
the last term is replaced by the supremum of the transcendence degrees of the residue fields at the
generic points of the irreducible components through `x`.

## Main definitions

* `AlgebraicGeometry.residueFieldTranscendenceDegree`: the transcendence degree of `κ(x)` over `κ(f
  x)`.
* `AlgebraicGeometry.genericResidueFieldTranscendenceDegreeAt`: its supremum over the generic points
  of the irreducible components through a point.

## Main results

* `AlgebraicGeometry.localDimension_add_trdeg_le`, `AlgebraicGeometry.localDimension_add_trdeg_eq`:
  the formula for integral schemes.
* `AlgebraicGeometry.ringKrullDim_stalk_add_residueFieldTranscendenceDegree_le`: the general
  formula.
* `AlgebraicGeometry.topologicalKrullDim_le_add_iSup_residueFieldTrdeg`: the bound for the dimension
  of `X`.

## References

* [Stacks Project, Tag 02JU](https://stacks.math.columbia.edu/tag/02JU)
* [Stacks Project, Tag 0BAE](https://stacks.math.columbia.edu/tag/0BAE)
* [Stacks Project, Tag 0BAG](https://stacks.math.columbia.edu/tag/0BAG)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/-- For a cardinal below `ℵ₀`, its values in `ℕ∞` and in `ℕ` agree. -/
theorem Cardinal.toENat_eq_toNat_of_lt_aleph0 {c : Cardinal.{u}} (hc : c < Cardinal.aleph0) :
    Cardinal.toENat c = (Cardinal.toNat c : ℕ∞) := by
  have htop : Cardinal.toENat c ≠ ⊤ := fun h =>
    (not_le_of_gt hc) (Cardinal.toENat_eq_top.mp h)
  rw [← Cardinal.toNat_toENat]
  exact (ENat.natCast_toNat htop).symm

/-- Field extensions that are isomorphic by compatible isomorphisms of the base fields and of the
extension fields have the same transcendence degree. -/
theorem Algebra.trdeg_eq_of_ringEquiv
    {K K' L L' : Type u} [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L'] (eK : K ≃+* K') (eL : L ≃+* L')
    (hcompat : ∀ a, eL (algebraMap K L a) = algebraMap K' L' (eK a)) :
    Algebra.trdeg K L = Algebra.trdeg K' L' := by
  let : Algebra K K' := eK.toRingHom.toAlgebra
  let : FaithfulSMul K K' := (faithfulSMul_iff_algebraMap_injective K K').mpr eK.injective
  let : Algebra K L' := (eL.toRingHom.comp (algebraMap K L)).toAlgebra
  let : IsScalarTower K K' L' := IsScalarTower.of_algebraMap_eq' (by ext a; exact hcompat a)
  let : FaithfulSMul K' L' :=
    (faithfulSMul_iff_algebraMap_injective K' L').mpr (RingHom.injective (algebraMap K' L'))
  have hAlgebraic : Algebra.IsAlgebraic K K' := by
    refine ⟨fun x => ⟨Polynomial.X - Polynomial.C (eK.symm x), Polynomial.X_sub_C_ne_zero _, ?_⟩⟩
    rw [Polynomial.aeval_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    change x - eK (eK.symm x) = 0
    simp
  let := hAlgebraic
  have hIso : Algebra.trdeg K L = Algebra.trdeg K L' :=
    AlgEquiv.trdeg_eq (AlgEquiv.ofRingEquiv (f := eL) (by intro a; rfl))
  have hTower := trdeg_add_eq K K' (A := L')
  rw [trdeg_eq_zero, zero_add] at hTower
  exact hIso.trans hTower.symm

namespace AlgebraicGeometry

/-- For an extension of domains `A ⊆ B` with fraction fields `K ⊆ L`, the transcendence degrees of
`B` over `A` and of `L` over `K` agree. -/
private lemma trdeg_eq_of_fraction_fields
    {A B K L : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Field K] [Field L] [Algebra A B] [FaithfulSMul A B]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L] [Algebra A L]
    [Algebra K L] [IsScalarTower A K L] [IsScalarTower A B L] :
    Algebra.trdeg A B = Algebra.trdeg K L := by
  let : FaithfulSMul B L :=
    (faithfulSMul_iff_algebraMap_injective B L).mpr (IsFractionRing.injective B L)
  let : FaithfulSMul K L :=
    (faithfulSMul_iff_algebraMap_injective K L).mpr (RingHom.injective (algebraMap K L))
  let : FaithfulSMul A L := by
    rw [faithfulSMul_iff_algebraMap_injective A L]
    intro a b hab
    apply FaithfulSMul.algebraMap_injective A B
    apply FaithfulSMul.algebraMap_injective B L
    simpa only [IsScalarTower.algebraMap_apply A B L] using hab
  have hA : Algebra.IsAlgebraic A K := by
    rw [IsFractionRing.comap_isAlgebraic_iff (A := A) (K := K) (C := K)]
    exact ⟨fun x => ⟨Polynomial.X - Polynomial.C x, Polynomial.X_sub_C_ne_zero x, by simp⟩⟩
  have hB : Algebra.IsAlgebraic B L := by
    rw [IsFractionRing.comap_isAlgebraic_iff (A := B) (K := L) (C := L)]
    exact ⟨fun x => ⟨Polynomial.X - Polynomial.C x, Polynomial.X_sub_C_ne_zero x, by simp⟩⟩
  let := hA
  let := hB
  have h1 : Algebra.trdeg A B + Algebra.trdeg B L = Algebra.trdeg A L := trdeg_add_eq A B
  have h2 : Algebra.trdeg A K + Algebra.trdeg K L = Algebra.trdeg A L := trdeg_add_eq A K
  rw [show Algebra.trdeg B L = 0 from trdeg_eq_zero, add_zero] at h1
  rw [show Algebra.trdeg A K = 0 from trdeg_eq_zero, zero_add] at h2
  exact h1.trans h2.symm

/-- The ring of sections of an affine open of a universally catenary scheme is universally catenary.
-/
private theorem affine_sectionRing_isUniversallyCatenary
    {S : Scheme.{u}} [IsLocallyNoetherian S]
    (hS : Scheme.IsUniversallyCatenary S) (V : S.Opens) (hV : IsAffineOpen V) :
    IsUniversallyCatenary Γ(S, V) := by
  intro C _ _ hC
  let : Algebra.FiniteType Γ(S, V) C := hC
  let g : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of Γ(S, V)) :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) C))
  let : LocallyOfFiniteType g :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.mpr hC)
  let f : Spec (CommRingCat.of C) ⟶ S := g ≫ hV.fromSpec
  let : LocallyOfFiniteType f := by
    dsimp [f, g]
    infer_instance
  exact hS (Spec (CommRingCat.of C)) f

/-- For nonempty opens `V ⊆ f⁻¹(U)` and a dominant morphism `f` of integral schemes, the maps from
`Γ(S, U)` to the function field of `X` through that of `S` and through `Γ(X, V)` agree. -/
private theorem dominantFunctionFieldMap_comp_germToFunctionField
    {X S : Scheme.{u}} (f : X ⟶ S) [IsIntegral X] [IsIntegral S] [IsDominant f]
    (U : S.Opens) [hU : Nonempty U] (V : X.Opens) [hV : Nonempty V] (hVU : V ≤ f ⁻¹ᵁ U) :
    (dominantFunctionFieldMap f).comp (S.germToFunctionField U).hom =
      (X.germToFunctionField V).hom.comp (f.appLE U V hVU).hom := by
  have hηS : f (genericPoint X) = genericPoint S :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
  have hηU : f (genericPoint X) ∈ U := hηS.symm ▸
    ((genericPoint_spec S).mem_open_set_iff U.2).mpr (by simpa using hU)
  have hηV : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.2).mpr (by simpa using hV)
  exact (appLE_germToFunctionField_commutes f (genericPoint X) U hηU V hηV hVU).symm

/-- For a dominant morphism of integral schemes and nonempty affine opens `V ⊆ f⁻¹(U)`, the
transcendence degree of `Γ(X, V)` over `Γ(S, U)` is that of the function fields. -/
@[ega "IV 5.5.7" "more general"]
private theorem trdeg_appLE_eq_functionField
    {X S : Scheme.{u}} (f : X ⟶ S) [IsIntegral X] [IsIntegral S] [IsDominant f]
    (U : S.Opens) [Nonempty U] (hU : IsAffineOpen U)
    (V : X.Opens) [Nonempty V] (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    (hinj : Function.Injective (f.appLE U V hVU).hom) :
    letI := (f.appLE U V hVU).hom.toAlgebra
    letI := (dominantFunctionFieldMap f).toAlgebra
    Algebra.trdeg Γ(S, U) Γ(X, V) = Algebra.trdeg S.functionField X.functionField := by
  let A : Type u := Γ(S, U)
  let B : Type u := Γ(X, V)
  let K : Type u := S.functionField
  let L : Type u := X.functionField
  let : Algebra A B := (f.appLE U V hVU).hom.toAlgebra
  let : FaithfulSMul A B :=
    (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  let : Algebra A K := (S.germToFunctionField U).hom.toAlgebra
  let : IsFractionRing A K := functionField_isFractionRing_of_isAffineOpen S U hU
  let : Algebra B L := (X.germToFunctionField V).hom.toAlgebra
  let : IsFractionRing B L := functionField_isFractionRing_of_isAffineOpen X V hV
  let : Algebra K L := (dominantFunctionFieldMap f).toAlgebra
  let : Algebra A L :=
    (RingHom.comp (dominantFunctionFieldMap f) (S.germToFunctionField U).hom).toAlgebra
  let : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq' (by ext a; rfl)
  let : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq'
    (dominantFunctionFieldMap_comp_germToFunctionField f U V hVU)
  exact trdeg_eq_of_fraction_fields

/-- Ring maps from the residue field at a point of an affine open `U` that agree on the values of
the functions on `U` are equal. -/
private theorem residueField_ringHom_ext {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hx : x ∈ U) {T : Type*} [Semiring T] {g₁ g₂ : X.residueField x →+* T}
    (h : ∀ s : Γ(X, U), g₁ (X.evaluation U x hx s) = g₂ (X.evaluation U x hx s)) : g₁ = g₂ := by
  let := X.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  have := hU.isLocalization_stalk (⟨x, hx⟩ : U)
  have hcomp : g₁.comp (X.residue x).hom = g₂.comp (X.residue x).hom :=
    IsLocalization.ringHom_ext (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (RingHom.ext h)
  refine RingHom.ext fun z => ?_
  obtain ⟨a, rfl⟩ := X.residue_surjective x z
  exact RingHom.congr_fun hcomp a

/-- The isomorphism `residueFieldEquivOfAffineOpen` sends the value at `x` of a function on `U` to
its class in the residue field of the prime of `x`. -/
theorem residueFieldEquivOfAffineOpen_evaluation
    {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) (s : Γ(X, U)) :
    residueFieldEquivOfAffineOpen U hU x hx (X.evaluation U x hx s) =
      algebraMap Γ(X, U) (hU.primeIdealOf ⟨x, hx⟩).asIdeal.ResidueField s := by
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  let : IsLocalization p.primeCompl (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
  let e := IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk x) (Localization.AtPrime p)
  exact congrArg (IsLocalRing.residue (Localization.AtPrime p)) (e.commutes s)

/-- For affine opens `V ⊆ f⁻¹(U)`, the map of residue fields of `f` at a point of `V` is the map of
residue fields of the primes of `Γ(X, V)` and `Γ(S, U)` given by the point and its image. -/
theorem residueFieldMap_affine_compatible
    {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens) (hU : IsAffineOpen U)
    (V : X.Opens) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    (x : X) (hx : x ∈ V) :
  let p := (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal
    let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
    letI : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
    let hqOver : q.LiesOver p :=
      ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hx).1).symm⟩;
    RingHom.comp (residueFieldEquivOfAffineOpen V hV x hx)
        (f.residueFieldMap x).hom =
      RingHom.comp (Ideal.ResidueField.map p q (f.appLE U V hVU).hom hqOver.over)
        (residueFieldEquivOfAffineOpen U hU (f x) (hVU hx)) := by
  refine residueField_ringHom_ext hU (hVU hx) fun s => ?_
  have hf : f.residueFieldMap x (S.evaluation U (f x) (hVU hx) s) =
      X.evaluation V x hx (f.appLE U V hVU s) := by
    have h : f.appLE U V hVU ≫ X.evaluation V x hx =
        S.evaluation U (f x) (hVU hx) ≫ f.residueFieldMap x := by
      simp only [Scheme.evaluation, Scheme.Hom.appLE, Category.assoc,
        TopCat.Presheaf.germ_res_assoc, Scheme.residue_residueFieldMap]
      exact (f.germ_stalkMap_assoc U x (hVU hx) (X.residue x)).symm
    exact (congrArg (fun k => k s) h).symm
  exact (congrArg (residueFieldEquivOfAffineOpen V hV x hx) hf).trans <|
    (residueFieldEquivOfAffineOpen_evaluation V hV x hx _).trans <|
      ((congrArg _ (residueFieldEquivOfAffineOpen_evaluation U hU (f x) (hVU hx) s)).trans
        (Ideal.ResidueField.map_algebraMap _ _ _ _ s)).symm

/-- The transcendence degree of `κ(x)` over `κ(f x)` for a morphism of schemes `f`, as an element of
`ℕ∞`. -/
noncomputable def residueFieldTranscendenceDegree {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : ℕ∞ :=
  letI := (f.residueFieldMap x).hom.toAlgebra
  Cardinal.toENat (Algebra.trdeg (S.residueField (f x)) (X.residueField x))

/-- For affine opens `V ⊆ f⁻¹(U)` and a point `x` of `V`, with primes `q` of `Γ(X, V)` and `p` of
`Γ(S, U)`, the sum of `dim 𝒪_{X,x}` and the transcendence degree of `κ(x)` over `κ(f x)` is that of
the height of `q` and the transcendence degree of `κ(q)` over `κ(p)`. -/
private theorem ringKrullDim_stalk_add_residueFieldTranscendenceDegree_eq
    {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S] [LocallyOfFiniteType f]
    {U : S.Opens} (hU : IsAffineOpen U) {V : X.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    {x : X} (hx : x ∈ V) [Algebra Γ(S, U) Γ(X, V)]
    (halg : algebraMap Γ(S, U) Γ(X, V) = (f.appLE U V hVU).hom)
    [(hV.primeIdealOf ⟨x, hx⟩).asIdeal.LiesOver (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal] :
    ringKrullDim (X.presheaf.stalk x) + (residueFieldTranscendenceDegree f x : WithBot ℕ∞) =
      (((hV.primeIdealOf ⟨x, hx⟩).asIdeal.height + (Cardinal.toNat
        (letI := Ideal.ResidueField.algebraOfLiesOver
          (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal (hV.primeIdealOf ⟨x, hx⟩).asIdeal
        Algebra.trdeg (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal.ResidueField
          (hV.primeIdealOf ⟨x, hx⟩).asIdeal.ResidueField) : ℕ∞) : ℕ∞) : WithBot ℕ∞) := by
  let p := (hU.primeIdealOf ⟨f x, hVU hx⟩).asIdeal
  let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  obtain rfl : ‹Algebra Γ(S, U) Γ(X, V)› = (f.appLE U V hVU).hom.toAlgebra :=
    Algebra.algebra_ext _ _ (RingHom.congr_fun halg)
  let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
  let := Ideal.ResidueField.algebraOfLiesOver p q
  let : Algebra (S.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  have : Nonempty U := ⟨⟨f x, hVU hx⟩⟩
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Algebra.FiniteType Γ(S, U) Γ(X, V) := f.finiteType_appLE hU hV hVU
  have hres : Algebra.trdeg (S.residueField (f x)) (X.residueField x) =
      Algebra.trdeg p.ResidueField q.ResidueField :=
    Algebra.trdeg_eq_of_ringEquiv (residueFieldEquivOfAffineOpen U hU (f x) (hVU hx))
      (residueFieldEquivOfAffineOpen V hV x hx)
      fun a => RingHom.congr_fun (residueFieldMap_affine_compatible f U hU V hV hVU x hx) a
  have hfin : Algebra.trdeg p.ResidueField q.ResidueField < Cardinal.aleph0 :=
    trdeg_residueField_lt_aleph0 p q
  have hdim : ringKrullDim (X.presheaf.stalk x) = q.height := by
    simpa [q] using hV.ringKrullDim_stalk_eq_height x hx
  rw [hdim, residueFieldTranscendenceDegree, hres, Cardinal.toENat_eq_toNat_of_lt_aleph0 hfin]
  norm_cast

/-- Let `f : X ⟶ S` be a dominant morphism of integral schemes. The two sides of the dimension
formula at a point are given by the heights and transcendence degrees of primes `q` over `p` in an
injective ring map of finite type `A → B` of domains with `A` Noetherian; if `S` is universally
catenary, so is `A`. -/
private theorem exists_ring_model_localDimension_add_trdeg
    {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian S] [LocallyOfFiniteType f]
    [IsIntegral X] [IsIntegral S] [IsDominant f] (x : X) :
    ∃ (A B : Type u) (_ : CommRing A) (_ : CommRing B) (_ : Algebra A B) (_ : IsDomain A)
      (_ : IsDomain B) (_ : IsNoetherianRing A) (_ : Algebra.FiniteType A B)
      (_ : Function.Injective (algebraMap A B)) (p : Ideal A) (q : Ideal B)
      (_ : p.IsPrime) (_ : q.IsPrime) (_ : q.LiesOver p),
      (Scheme.IsUniversallyCatenary S → IsUniversallyCatenary A) ∧
      ringKrullDim (X.presheaf.stalk x) + (residueFieldTranscendenceDegree f x : WithBot ℕ∞) =
        ((q.height + (Cardinal.toNat (letI := Ideal.ResidueField.algebraOfLiesOver p q
          Algebra.trdeg p.ResidueField q.ResidueField) : ℕ∞) : ℕ∞) : WithBot ℕ∞) ∧
      ringKrullDim (S.presheaf.stalk (f x)) +
          (Cardinal.toENat (letI := (dominantFunctionFieldMap f).toAlgebra
            Algebra.trdeg S.functionField X.functionField) : WithBot ℕ∞) =
        ((p.height + (Cardinal.toNat (Algebra.trdeg A B) : ℕ∞) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (f ⁻¹ᵁ U).2
  have : Nonempty U := ⟨⟨f x, hxU⟩⟩
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  let : Algebra Γ(S, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
  have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Algebra.FiniteType Γ(S, U) Γ(X, V) := f.finiteType_appLE hU hV hVU
  have : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.LiesOver (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal :=
    ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV).1).symm⟩
  have hdominant := (tfae_isDominant_of_isIntegral f).out 1 4
  have hinj : Function.Injective (f.appLE U V hVU).hom :=
    hdominant.mp (inferInstance : IsDominant f) ⟨V, hV⟩ ⟨U, hU⟩ ‹Nonempty V› ‹Nonempty U› hVU
  refine ⟨Γ(S, U), Γ(X, V), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hinj, _, _, (hU.primeIdealOf ⟨f x, hxU⟩).2,
    (hV.primeIdealOf ⟨x, hxV⟩).2, inferInstance,
    fun hS => affine_sectionRing_isUniversallyCatenary hS U hU,
    ringKrullDim_stalk_add_residueFieldTranscendenceDegree_eq f hU hV hVU hxV rfl, ?_⟩
  have hdim : ringKrullDim (S.presheaf.stalk (f x)) =
      (hU.primeIdealOf ⟨f x, hxU⟩).asIdeal.height := by
    simpa using hU.ringKrullDim_stalk_eq_height (f x) hxU
  rw [hdim, ← trdeg_appLE_eq_functionField f U hU V hV hVU hinj,
    Cardinal.toENat_eq_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType]
  norm_cast

/-- **Stacks 02JU.** Let `f : X ⟶ S` be a dominant morphism locally of finite type of integral
schemes with `S` locally Noetherian. Then `dim 𝒪_{X,x} + trdeg_{κ(f x)} κ(x) ≤ dim 𝒪_{S,f x} +
trdeg_{R(S)} R(X)` for every point `x`. -/
@[stacks 02JU "dimension-formula inequality"]
theorem localDimension_add_trdeg_le {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian S] [LocallyOfFiniteType f]
    [IsIntegral X] [IsIntegral S] [IsDominant f] (x : X) :
    letI := (dominantFunctionFieldMap f).toAlgebra
    letI := (f.residueFieldMap x).hom.toAlgebra
    ringKrullDim (X.presheaf.stalk x) +
        (Cardinal.toENat
          (Algebra.trdeg (S.residueField (f x)) (X.residueField x)) : WithBot ℕ∞) ≤
      ringKrullDim (S.presheaf.stalk (f x)) +
        (Cardinal.toENat (Algebra.trdeg S.functionField X.functionField) : WithBot ℕ∞) := by
  obtain ⟨A, B, _, _, _, _, _, _, _, hinj, p, q, _, _, _, -, hX, hY⟩ :=
    exists_ring_model_localDimension_add_trdeg f x
  rw [residueFieldTranscendenceDegree] at hX
  rw [hX, hY]
  exact_mod_cast height_add_trdeg_residueField_le hinj p q

/-- **Stacks 02JU.** If `S` is universally catenary, the dimension formula is an equality. -/
@[stacks 02JU "universally catenary equality"]
theorem localDimension_add_trdeg_eq {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian S] [LocallyOfFiniteType f]
    [IsIntegral X] [IsIntegral S] [IsDominant f]
    (hS : Scheme.IsUniversallyCatenary S) (x : X) :
    letI := (dominantFunctionFieldMap f).toAlgebra
    letI := (f.residueFieldMap x).hom.toAlgebra
    ringKrullDim (X.presheaf.stalk x) +
        (Cardinal.toENat
          (Algebra.trdeg (S.residueField (f x)) (X.residueField x)) : WithBot ℕ∞) =
      ringKrullDim (S.presheaf.stalk (f x)) +
        (Cardinal.toENat (Algebra.trdeg S.functionField X.functionField) : WithBot ℕ∞) := by
  obtain ⟨A, B, _, _, _, _, _, _, _, hinj, p, q, _, _, _, hcat, hX, hY⟩ :=
    exists_ring_model_localDimension_add_trdeg f x
  rw [residueFieldTranscendenceDegree] at hX
  rw [hX, hY]
  exact_mod_cast height_add_trdeg_residueField_eq hinj (hcat hS) p q

/-! ### The general dimension formula -/

/-- The ideal sheaf of the closure of a point with its reduced structure. -/
noncomputable def reducedPointClosure (X : Scheme.{u}) (z : X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({z} : Set X))

/-- The support of `reducedPointClosure X z` is the closure of `z`. -/
theorem reducedPointClosure_support (X : Scheme.{u}) (z : X) :
    ((reducedPointClosure X z).support : Set X) = closure {z} :=
  Scheme.IdealSheafData.coe_support_vanishingIdeal _

/-- The closure of a point with its reduced structure is integral. -/
private instance isIntegral_subscheme_reducedPointClosure (X : Scheme.{u}) (z : X) :
    IsIntegral (reducedPointClosure X z).subscheme :=
  Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure z

/-- The points of the closed subscheme `reducedPointClosure X z` are those of the closure of `z`. -/
private theorem mem_range_subschemeι_reducedPointClosure {X : Scheme.{u}} {z w : X}
    (hw : w ∈ closure ({z} : Set X)) : w ∈ Set.range (reducedPointClosure X z).subschemeι := by
  rwa [Scheme.IdealSheafData.range_subschemeι, reducedPointClosure_support]

/-- The generic point of the closure of `z` is `z`. -/
private theorem subschemeι_reducedPointClosure_genericPoint (X : Scheme.{u}) (z : X) :
    (reducedPointClosure X z).subschemeι
        (genericPoint (reducedPointClosure X z).subscheme) = z := by
  have hrange : Set.range (reducedPointClosure X z).subschemeι = (closure {z} : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, reducedPointClosure_support]
  have hgen := (genericPoint_spec (reducedPointClosure X z).subscheme).image
    (reducedPointClosure X z).subschemeι.continuous
  rw [show closure ((reducedPointClosure X z).subschemeι ''
      (Set.univ : Set (reducedPointClosure X z).subscheme)) = (closure {z} : Set X) by
    rw [Set.image_univ, hrange, closure_closure]] at hgen
  exact hgen.eq isGenericPoint_closure

/-- A morphism of schemes induces a morphism from the reduced closure of a point to the reduced
closure of its image. -/
@[ega "IV 13.2.4" "partial"]
private theorem exists_map_reducedPointClosure {X S : Scheme.{u}} (f : X ⟶ S) (η : X) :
    ∃ g : (reducedPointClosure X η).subscheme ⟶ (reducedPointClosure S (f η)).subscheme,
      g ≫ (reducedPointClosure S (f η)).subschemeι =
        (reducedPointClosure X η).subschemeι ≫ f := by
  apply (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support
    (reducedPointClosure S (f η)) ((reducedPointClosure X η).subschemeι ≫ f)).2
  rintro _ ⟨z, rfl⟩
  have hz : ((reducedPointClosure X η).subschemeι z : X) ∈ closure ({η} : Set X) := by
    rw [← reducedPointClosure_support X η, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  have hclosure := image_closure_subset_closure_image f.continuous
    (Set.mem_image_of_mem f hz)
  change f ((reducedPointClosure X η).subschemeι z) ∈
    ((reducedPointClosure S (f η)).support : Set S)
  rw [reducedPointClosure_support]
  simpa using hclosure

/-- The morphism between the reduced closures of a point and of its image is dominant. -/
theorem isDominant_map_reducedPointClosure {X S : Scheme.{u}} (f : X ⟶ S) (η : X)
    (g : (reducedPointClosure X η).subscheme ⟶ (reducedPointClosure S (f η)).subscheme)
    (hg : g ≫ (reducedPointClosure S (f η)).subschemeι =
      (reducedPointClosure X η).subschemeι ≫ f) : IsDominant g := by
  have hpoint : g (genericPoint (reducedPointClosure X η).subscheme) =
      genericPoint (reducedPointClosure S (f η)).subscheme := by
    apply (reducedPointClosure S (f η)).subschemeι.isEmbedding.injective
    calc
      (reducedPointClosure S (f η)).subschemeι
            (g (genericPoint (reducedPointClosure X η).subscheme)) =
          (g ≫ (reducedPointClosure S (f η)).subschemeι)
            (genericPoint (reducedPointClosure X η).subscheme) := rfl
      _ = ((reducedPointClosure X η).subschemeι ≫ f)
            (genericPoint (reducedPointClosure X η).subscheme) := by rw [hg]
      _ = f η := by
            rw [Scheme.Hom.comp_apply, subschemeι_reducedPointClosure_genericPoint]
      _ = (reducedPointClosure S (f η)).subschemeι
            (genericPoint (reducedPointClosure S (f η)).subscheme) :=
        (subschemeι_reducedPointClosure_genericPoint S (f η)).symm
  refine ⟨?_⟩
  rw [denseRange_iff_closure_range,
    ← (genericPoint_spec (reducedPointClosure S (f η)).subscheme).def]
  refine Set.Subset.antisymm ?_ (closure_mono ?_)
  · rw [(genericPoint_spec (reducedPointClosure S (f η)).subscheme).def]
    exact Set.subset_univ _
  · rintro _ rfl
    exact ⟨genericPoint (reducedPointClosure X η).subscheme, hpoint⟩

/-- The dimension of a commutative ring is the supremum of the dimensions of its quotients by the
minimal primes. -/
@[ega "0 16.1.1", ega "IV 14.2.4" "special case"]
private theorem ringKrullDim_eq_iSup_minimalPrimes_quotient {R : Type*} [CommRing R] :
    ringKrullDim R =
      ⨆ p : {p : PrimeSpectrum R // p.asIdeal ∈ (⊥ : Ideal R).minimalPrimes},
        ringKrullDim (R ⧸ p.1.asIdeal) := by
  rw [ringKrullDim, Order.krullDim_eq_iSup_coheight]
  refine le_antisymm (iSup_le fun q => ?_) (iSup_le fun p => ?_)
  · obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le
      (R := R) (I := (⊥ : Ideal R)) (J := q.asIdeal) bot_le
    refine le_iSup_of_le (⟨⟨p, hp.1.1⟩, hp⟩ :
      {p : PrimeSpectrum R // p.asIdeal ∈ (⊥ : Ideal R).minimalPrimes}) ?_
    rw [← PrimeSpectrum.coheight_eq_ringKrullDim_quotient]
    exact WithBot.coe_le_coe.mpr
      (Order.coheight_anti ((PrimeSpectrum.asIdeal_le_asIdeal _ q).mpr hpq))
  · rw [← PrimeSpectrum.coheight_eq_ringKrullDim_quotient]
    exact le_iSup_of_le p.1 le_rfl

/-- The point of `X` given by a minimal prime of the local ring at `x` is the generic point of an
irreducible component. -/
theorem fromSpecStalk_mem_genericPoints_of_mem_minimalPrimes
    {X : Scheme.{u}} (x : X)
    (p : {p : PrimeSpectrum (X.presheaf.stalk x) //
      p.asIdeal ∈ (⊥ : Ideal (X.presheaf.stalk x)).minimalPrimes}) :
    X.fromSpecStalk x
      (OrderDual.ofDual (primeSpectrumOrderIsoSpec (X.presheaf.stalk x) p.1)) ∈
        genericPoints X := by
  have hgen : GeneralizingMap (X.fromSpecStalk x) := by
    refine (X.fromSpecStalk x).isEmbedding.isInducing.generalizingMap ?_
    rw [Scheme.range_fromSpecStalk]
    exact fun _ _ h h' => h.trans h'
  have hp : p.1 ∈ genericPoints (PrimeSpectrum (X.presheaf.stalk x)) := by
    change closure {p.1} ∈ irreducibleComponents (PrimeSpectrum (X.presheaf.stalk x))
    rw [← PrimeSpectrum.vanishingIdeal_mem_minimalPrimes, PrimeSpectrum.vanishingIdeal_singleton]
    exact p.2
  refine (mem_genericPoints_iff_forall_specializes_eq _).2 fun y hy => ?_
  obtain ⟨q, hq, rfl⟩ := hgen hy
  exact congrArg _ ((mem_genericPoints_iff_forall_specializes_eq p.1).1 hp q hq)

/-- The generic point of the irreducible component of `X` through `x` that is given by a minimal
prime of the local ring at `x`. -/
noncomputable def genericPointOfMinimalStalkPrime
    {X : Scheme.{u}} (x : X)
    (p : {p : PrimeSpectrum (X.presheaf.stalk x) //
      p.asIdeal ∈ (⊥ : Ideal (X.presheaf.stalk x)).minimalPrimes}) : genericPoints X :=
  ⟨X.fromSpecStalk x
      (OrderDual.ofDual (primeSpectrumOrderIsoSpec (X.presheaf.stalk x) p.1)),
    fromSpecStalk_mem_genericPoints_of_mem_minimalPrimes x p⟩

/-- For an integral scheme, the morphism from the spectrum of a local ring sends the generic point
to the generic point. -/
@[ega "I 7.2.8" "partial"]
theorem fromSpecStalk_genericPoint {X : Scheme.{u}} [IsIntegral X] (x : X) :
    X.fromSpecStalk x (genericPoint (Spec (X.presheaf.stalk x))) = genericPoint X := by
  have hgen := (genericPoint_spec (Spec (X.presheaf.stalk x))).image
    (X.fromSpecStalk x).continuous
  have htop : closure (Set.range (X.fromSpecStalk x)) = (Set.univ : Set X) := by
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    rw [← (genericPoint_spec X).def]
    refine closure_mono ?_
    rintro _ rfl
    rw [Scheme.range_fromSpecStalk]
    exact genericPoint_specializes _
  rw [show closure ((X.fromSpecStalk x) '' (Set.univ : Set (Spec (X.presheaf.stalk x)))) =
      (Set.univ : Set X) by rw [Set.image_univ, htop]] at hgen
  exact hgen.eq (genericPoint_spec X)

/-- Let `I` be an integral closed subscheme through `x` whose generic point is given by a minimal
prime `p` of `𝒪_{X,x}`. The local ring of `I` at `x` has the dimension of `𝒪_{X,x} ⧸ p`. -/
private theorem ringKrullDim_stalk_subscheme_eq_ringKrullDim_quotient
    {X : Scheme.{u}} (x : X) (I : X.IdealSheafData) [IsIntegral I.subscheme]
    (z : I.subscheme) (hz : I.subschemeι z = x)
    (p : {p : PrimeSpectrum (X.presheaf.stalk x) //
      p.asIdeal ∈ (⊥ : Ideal (X.presheaf.stalk x)).minimalPrimes})
    (hη : X.fromSpecStalk x
        (OrderDual.ofDual (primeSpectrumOrderIsoSpec (X.presheaf.stalk x) p.1)) =
      I.subschemeι (genericPoint I.subscheme)) :
    ringKrullDim (I.subscheme.presheaf.stalk z) =
      ringKrullDim (X.presheaf.stalk x ⧸ p.1.asIdeal) := by
  subst hz
  let φ := I.subschemeι.stalkMap z
  have hpoint : X.fromSpecStalk (I.subschemeι z)
      ((Spec.map φ) (genericPoint (Spec (I.subscheme.presheaf.stalk z)))) =
      I.subschemeι (genericPoint I.subscheme) := by
    rw [← Scheme.Hom.comp_apply, Scheme.SpecMap_stalkMap_fromSpecStalk I.subschemeι,
      Scheme.Hom.comp_apply, fromSpecStalk_genericPoint]
  have hq : (OrderDual.ofDual (specOrderIsoPrimeSpectrum (.of (X.presheaf.stalk (I.subschemeι z)))
      ((Spec.map φ) (genericPoint (Spec (I.subscheme.presheaf.stalk z)))))).asIdeal =
      RingHom.ker φ.hom := by
    rw [genericPoint_eq_bot_of_affine]
    exact (RingHom.ker_eq_comap_bot φ.hom).symm
  rw [← (X.fromSpecStalk _).isEmbedding.injective (hη.trans hpoint.symm)] at hq
  exact (ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hq).trans
    (RingHom.quotientKerEquivOfSurjective (f := φ.hom) (I.subschemeι.stalkMap_surjective z)))).symm


/-- The supremum of the transcendence degrees of `κ(ξ)` over `κ(f ξ)` over the generic points `ξ` of
the irreducible components through `x`. -/
noncomputable def genericResidueFieldTranscendenceDegreeAt {X S : Scheme.{u}} (f : X ⟶ S)
    (x : X) : ℕ∞ :=
  ⨆ ξ : {ξ : genericPoints X // x ∈ closure ({(ξ.1 : X)} : Set X)},
    residueFieldTranscendenceDegree f ξ.1.1

/-- The stalk map transported along an equality `f x = y` is its composite with the isomorphism of
the stalks at `y` and `f x`. -/
theorem stalkMap_cast_target {X S : Scheme.{u}} (f : X ⟶ S) (x : X)
    {y : S} (h : f x = y) :
    h ▸ f.stalkMap x = (S.presheaf.stalkCongr (.of_eq h.symm)).hom ≫ f.stalkMap x := by
  cases h
  simp

/-- In a commutative square whose vertical morphisms are surjective on stalks, the horizontal
morphisms have the same transcendence degree of residue fields at corresponding points. -/
private theorem trdeg_residueField_eq_of_square
    {A X B S : Scheme.{u}} (i : A ⟶ X) (j : B ⟶ S) (g : A ⟶ B) (f : X ⟶ S)
    [SurjectiveOnStalks i] [SurjectiveOnStalks j] (a : A) (hsq : g ≫ j = i ≫ f) :
    letI := (g.residueFieldMap a).hom.toAlgebra
    letI := (f.residueFieldMap (i a)).hom.toAlgebra
    Algebra.trdeg (B.residueField (g a)) (A.residueField a) =
      Algebra.trdeg (S.residueField (f (i a))) (X.residueField (i a)) := by
  have hp : j (g a) = f (i a) := congrArg (fun k : A ⟶ S => k a) hsq
  let eX : X.residueField (i a) ≃+* A.residueField a :=
    RingEquiv.ofBijective (i.residueFieldMap a).hom (i.bijective_residueFieldMap a)
  let eB : S.residueField (j (g a)) ≃+* B.residueField (g a) :=
    RingEquiv.ofBijective (j.residueFieldMap (g a)).hom (j.bijective_residueFieldMap (g a))
  have hring : (g.residueFieldMap a).hom.comp (j.residueFieldMap (g a)).hom =
      (i.residueFieldMap a).hom.comp
        ((f.residueFieldMap (i a)).hom.comp ((S.residueFieldCongr hp).hom).hom) := by
    have h := Scheme.Hom.residueFieldMap_congr hsq a
    rw [Scheme.residueFieldMap_comp, Scheme.residueFieldMap_comp] at h
    have h' := congrArg CommRingCat.Hom.hom (by simpa [hp] using h :
      j.residueFieldMap (g a) ≫ g.residueFieldMap a =
        (S.residueFieldCongr hp).hom ≫ f.residueFieldMap (i a) ≫ i.residueFieldMap a)
    simpa [CommRingCat.hom_comp, RingHom.comp_assoc] using h'
  let : Algebra (B.residueField (g a)) (A.residueField a) := (g.residueFieldMap a).hom.toAlgebra
  let : Algebra (S.residueField (f (i a))) (X.residueField (i a)) :=
    (f.residueFieldMap (i a)).hom.toAlgebra
  refine (Algebra.trdeg_eq_of_ringEquiv
    ((S.residueFieldCongr hp).symm.commRingCatIsoToRingEquiv.trans eB) eX fun s => ?_).symm
  exact (congrArg (fun t => (i.residueFieldMap a).hom ((f.residueFieldMap (i a)).hom t))
    ((S.residueFieldCongr hp).inv_hom_id_apply s).symm).trans
      (DFunLike.congr_fun hring ((S.residueFieldCongr hp).inv s)).symm

/-- For a dominant morphism of integral schemes, the map of function fields is the map of residue
fields at the generic point. -/
private theorem residue_dominantFunctionFieldMap
    {X S : Scheme.{u}} (g : X ⟶ S) [IsIntegral X] [IsIntegral S] [IsDominant g]
    (hgen : g (genericPoint X) = genericPoint S) (a : S.functionField) :
    X.residue (genericPoint X) (dominantFunctionFieldMap g a) =
      g.residueFieldMap (genericPoint X)
        ((S.residueFieldCongr hgen.symm).hom (S.residue (genericPoint S) a)) := by
  have hcast : dominantFunctionFieldMap g =
      ((S.presheaf.stalkCongr (.of_eq hgen.symm)).hom ≫ g.stalkMap (genericPoint X)).hom := by
    dsimp [dominantFunctionFieldMap]
    rw [stalkMap_cast_target, CommRingCat.hom_comp]
  have hmaps :
      (S.residue (genericPoint S) ≫ (S.residueFieldCongr hgen.symm).hom) ≫
          g.residueFieldMap (genericPoint X) =
        ((S.presheaf.stalkCongr (.of_eq hgen.symm)).hom ≫ g.stalkMap (genericPoint X)) ≫
          X.residue (genericPoint X) := by
    rw [Scheme.residue_residueFieldCongr S hgen.symm, Category.assoc,
      Scheme.residue_residueFieldMap g (genericPoint X), Category.assoc]
  rw [hcast]
  exact (congrArg (fun k => k.hom a) hmaps).symm

/-- For a dominant morphism of integral schemes, the transcendence degree of the function fields is
that of the residue fields at the generic point. -/
theorem toENat_trdeg_functionField_eq_residueFieldTrdeg_genericPoint
    {X S : Scheme.{u}} (g : X ⟶ S) [IsIntegral X] [IsIntegral S] [IsDominant g] :
    letI := (dominantFunctionFieldMap g).toAlgebra
    Cardinal.toENat (Algebra.trdeg S.functionField X.functionField) =
      residueFieldTranscendenceDegree g (genericPoint X) := by
  have hgen : g (genericPoint X) = genericPoint S :=
    ((tfae_isDominant_of_isIntegral g).out 1 2).mp (inferInstance : IsDominant g)
  set eX : X.functionField ≃+* X.residueField (genericPoint X) :=
    RingEquiv.ofBijective (X.residue (genericPoint X)).hom
      ⟨RingHom.injective _, X.residue_surjective (genericPoint X)⟩ with heX
  set eS : S.functionField ≃+* S.residueField (g (genericPoint X)) :=
    (RingEquiv.ofBijective (S.residue (genericPoint S)).hom
      ⟨RingHom.injective _, S.residue_surjective (genericPoint S)⟩).trans
      (S.residueFieldCongr hgen.symm).commRingCatIsoToRingEquiv with heS
  let : Algebra S.functionField X.functionField := (dominantFunctionFieldMap g).toAlgebra
  let : Algebra (S.residueField (g (genericPoint X))) (X.residueField (genericPoint X)) :=
    (g.residueFieldMap (genericPoint X)).hom.toAlgebra
  have htr : Algebra.trdeg S.functionField X.functionField =
      Algebra.trdeg (S.residueField (g (genericPoint X))) (X.residueField (genericPoint X)) :=
    Algebra.trdeg_eq_of_ringEquiv eS eX (residue_dominantFunctionFieldMap g hgen)
  simpa [residueFieldTranscendenceDegree] using congrArg Cardinal.toENat htr

/-- Let `g : A ⟶ B` be a dominant morphism locally of finite type of integral schemes over `f : X ⟶
S` by morphisms surjective on stalks, with `B` locally Noetherian. The dimension formula holds for
`g` with the transcendence degrees of `f`. -/
private theorem integralSquare_localDimension_add_residueFieldTrdeg_le
    {A X B S : Scheme.{u}} (i : A ⟶ X) (j : B ⟶ S) (g : A ⟶ B) (f : X ⟶ S)
    [IsIntegral A] [IsIntegral B] [IsDominant g] [IsLocallyNoetherian B] [LocallyOfFiniteType g]
    [SurjectiveOnStalks i] [SurjectiveOnStalks j] (a : A) (hsq : g ≫ j = i ≫ f) :
    ringKrullDim (A.presheaf.stalk a) + (residueFieldTranscendenceDegree f (i a) : WithBot ℕ∞) ≤
      ringKrullDim (B.presheaf.stalk (g a)) +
        (residueFieldTranscendenceDegree f (i (genericPoint A)) : WithBot ℕ∞) := by
  let := (dominantFunctionFieldMap g).toAlgebra
  let := (g.residueFieldMap a).hom.toAlgebra
  have h02 := localDimension_add_trdeg_le g a
  have hlocal := trdeg_residueField_eq_of_square i j g f a hsq
  have hgeneric := trdeg_residueField_eq_of_square i j g f (genericPoint A) hsq
  have hfunction := toENat_trdeg_functionField_eq_residueFieldTrdeg_genericPoint g
  unfold residueFieldTranscendenceDegree
  rw [hlocal, hfunction] at h02
  unfold residueFieldTranscendenceDegree at h02
  rwa [hgeneric] at h02

/-- For `f : X ⟶ S` locally of finite type, `f` induces a dominant
morphism locally of finite type between the reduced closures of a point and of its image. -/
private theorem exists_isDominant_map_reducedPointClosure
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (η : X) :
    ∃ g : (reducedPointClosure X η).subscheme ⟶ (reducedPointClosure S (f η)).subscheme,
      g ≫ (reducedPointClosure S (f η)).subschemeι = (reducedPointClosure X η).subschemeι ≫ f ∧
        IsDominant g ∧ LocallyOfFiniteType g := by
  obtain ⟨g, hg⟩ := exists_map_reducedPointClosure f η
  refine ⟨g, hg, isDominant_map_reducedPointClosure f η g hg, ?_⟩
  have : LocallyOfFiniteType (g ≫ (reducedPointClosure S (f η)).subschemeι) := by
    rw [hg]
    infer_instance
  exact locallyOfFiniteType_of_comp g (reducedPointClosure S (f η)).subschemeι

/-- The generic point given by a minimal prime of the local ring at `x` specializes to `x`. -/
theorem genericPointOfMinimalStalkPrime_specializes {X : Scheme.{u}} (x : X)
    (p : {p : PrimeSpectrum (X.presheaf.stalk x) //
      p.asIdeal ∈ (⊥ : Ideal (X.presheaf.stalk x)).minimalPrimes}) :
    (genericPointOfMinimalStalkPrime x p).1 ⤳ x := by
  have hmem : (genericPointOfMinimalStalkPrime x p).1 ∈ Set.range (X.fromSpecStalk x) :=
    ⟨_, rfl⟩
  rwa [Scheme.range_fromSpecStalk] at hmem

/-- The dimension formula for the irreducible component of `X` through `x` given by a minimal prime
of `𝒪_{X,x}`. -/
theorem minimalPrime_localDimension_add_residueFieldTrdeg_le
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) [IsLocallyNoetherian S] [LocallyOfFiniteType f]
    (p : {p : PrimeSpectrum (X.presheaf.stalk x) //
      p.asIdeal ∈ (⊥ : Ideal (X.presheaf.stalk x)).minimalPrimes}) :
    ringKrullDim (X.presheaf.stalk x ⧸ p.1.asIdeal) +
        (residueFieldTranscendenceDegree f x : WithBot ℕ∞) ≤
      ringKrullDim (S.presheaf.stalk (f x)) +
        (genericResidueFieldTranscendenceDegreeAt f x : WithBot ℕ∞) := by
  have hηx := genericPointOfMinimalStalkPrime_specializes x p
  set η : X := (genericPointOfMinimalStalkPrime x p).1
  obtain ⟨z, hzx⟩ : x ∈ Set.range (reducedPointClosure X η).subschemeι :=
    mem_range_subschemeι_reducedPointClosure (specializes_iff_mem_closure.mp hηx)
  have hdim := ringKrullDim_stalk_subscheme_eq_ringKrullDim_quotient x
    (reducedPointClosure X η) z hzx p (subschemeι_reducedPointClosure_genericPoint X η).symm
  obtain ⟨g, hg, _, _⟩ := exists_isDominant_map_reducedPointClosure f η
  have : IsLocallyNoetherian (reducedPointClosure S (f η)).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (reducedPointClosure S (f η)).subschemeι
  have hformula := integralSquare_localDimension_add_residueFieldTrdeg_le
    (reducedPointClosure X η).subschemeι (reducedPointClosure S (f η)).subschemeι g f z hg
  rw [subschemeι_reducedPointClosure_genericPoint] at hformula
  have hjx : (reducedPointClosure S (f η)).subschemeι (g z) = f x := by
    have h := congrArg (fun k : (reducedPointClosure X η).subscheme ⟶ S => k z) hg
    simpa [Scheme.Hom.comp_apply] using h.trans (congrArg f hzx)
  have htarget : ringKrullDim ((reducedPointClosure S (f η)).subscheme.presheaf.stalk (g z)) ≤
      ringKrullDim (S.presheaf.stalk (f x)) := by
    rw [← hjx]
    exact ringKrullDim_le_of_surjective
      ((reducedPointClosure S (f η)).subschemeι.stalkMap (g z)).hom
      ((reducedPointClosure S (f η)).subschemeι.stalkMap_surjective (g z))
  have htrdeg : residueFieldTranscendenceDegree f η ≤
      genericResidueFieldTranscendenceDegreeAt f x :=
    le_iSup_of_le (⟨genericPointOfMinimalStalkPrime x p, specializes_iff_mem_closure.mp hηx⟩ :
      {ξ : genericPoints X // x ∈ closure ({(ξ.1 : X)} : Set X)}) le_rfl
  rw [← hdim, ← congrArg (residueFieldTranscendenceDegree f) hzx]
  exact hformula.trans (add_le_add htarget (WithBot.coe_le_coe.mpr htrdeg))

/-- Adding an element of `ℕ∞` commutes with the supremum in `WithBot ℕ∞` of a nonempty family in
`ℕ∞`. -/
theorem withBot_iSup_add_right {ι : Sort*} [Nonempty ι] (d : ι → ℕ∞) (a : ℕ∞) :
    (⨆ i, (d i : WithBot ℕ∞)) + (a : WithBot ℕ∞) = ⨆ i, ((d i + a : ℕ∞) : WithBot ℕ∞) := by
  calc
    (⨆ i, (d i : WithBot ℕ∞)) + (a : WithBot ℕ∞) =
        (((⨆ i, d i) + a : ℕ∞) : WithBot ℕ∞) := by
          rw [← WithBot.coe_iSup (OrderTop.bddAbove _), ← WithBot.coe_add]
    _ = ((⨆ i, d i + a : ℕ∞) : WithBot ℕ∞) := by rw [ENat.iSup_add]
    _ = ⨆ i, ((d i + a : ℕ∞) : WithBot ℕ∞) := WithBot.coe_iSup (OrderTop.bddAbove _)

/-- **Stacks 0BAE.** Let `f : X ⟶ S` be locally of finite type with `S` locally Noetherian. Then
`dim 𝒪_{X,x} + trdeg_{κ(f x)} κ(x) ≤ dim 𝒪_{S,f x} + E`, where `E` is the supremum of the
transcendence degrees of the residue fields at the generic points of the irreducible components of
`X` through `x`. -/
@[stacks 0BAE,
  ega "IV 13.3.4" "partial",
  ega "IV 5.5.6" "partial",
  ega "IV 5.5.7" "more general",
  ega "IV 5.5.8" "more general",
  ega "IV 5.6.5" "more general"]
theorem ringKrullDim_stalk_add_residueFieldTranscendenceDegree_le {X S : Scheme.{u}}
    (f : X ⟶ S) (x : X)
    [IsLocallyNoetherian S] [LocallyOfFiniteType f] :
    ringKrullDim (X.presheaf.stalk x) + (residueFieldTranscendenceDegree f x : WithBot ℕ∞) ≤
      ringKrullDim (S.presheaf.stalk (f x)) +
        (genericResidueFieldTranscendenceDegreeAt f x : WithBot ℕ∞) := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hM : Nonempty {p : PrimeSpectrum (X.presheaf.stalk x) //
      p.asIdeal ∈ (⊥ : Ideal (X.presheaf.stalk x)).minimalPrimes} := by
    obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le
      (R := X.presheaf.stalk x) (I := (⊥ : Ideal (X.presheaf.stalk x)))
      (J := (⊤ : PrimeSpectrum (X.presheaf.stalk x)).asIdeal) bot_le
    exact ⟨⟨⟨q, hq.1.1⟩, hq⟩⟩
  have hdcast : ∀ p : {p : PrimeSpectrum (X.presheaf.stalk x) //
      p.asIdeal ∈ (⊥ : Ideal (X.presheaf.stalk x)).minimalPrimes},
      (((ringKrullDim (X.presheaf.stalk x ⧸ p.1.asIdeal)).unbotD 0 : ℕ∞) : WithBot ℕ∞) =
        ringKrullDim (X.presheaf.stalk x ⧸ p.1.asIdeal) := by
    intro p
    have hne : ringKrullDim (X.presheaf.stalk x ⧸ p.1.asIdeal) ≠ ⊥ := by
      intro h
      have : Nontrivial (X.presheaf.stalk x ⧸ p.1.asIdeal) :=
        Ideal.Quotient.nontrivial_iff.mpr p.1.isPrime.ne_top
      exact (not_nontrivial_iff_subsingleton.mpr
        (ringKrullDim_eq_bot_iff_subsingleton.mp h)) inferInstance
    obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp hne
    rw [← hn, WithBot.unbotD_coe]
  rw [ringKrullDim_eq_iSup_minimalPrimes_quotient.trans
      (iSup_congr fun p => (hdcast p).symm),
    withBot_iSup_add_right _ (residueFieldTranscendenceDegree f x)]
  refine iSup_le fun p => ?_
  rw [WithBot.coe_add, hdcast p]
  exact minimalPrime_localDimension_add_residueFieldTrdeg_le f x p

/-- **Stacks 0BAG.** The dimension of a scheme `X` locally of finite type over a locally Noetherian
scheme `Y` is at most `dim Y` plus the supremum of the transcendence degrees of the residue fields
at the generic points of the irreducible components of `X`. -/
@[stacks 0BAG, ega "IV 5.6.6" "more general"]
theorem topologicalKrullDim_le_add_iSup_residueFieldTrdeg
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsLocallyNoetherian Y] [LocallyOfFiniteType f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y +
      ((⨆ ξ : genericPoints X, residueFieldTranscendenceDegree f ξ.1 : ℕ∞) : WithBot ℕ∞) := by
  rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk X]
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · have : Nonempty (genericPoints X) :=
      (dense_iff_closure_eq.mpr genericPoints.closure).nonempty.to_subtype
    refine iSup_le fun x => ?_
    calc
      ringKrullDim (X.presheaf.stalk x) ≤
          ringKrullDim (Y.presheaf.stalk (f x)) +
            (genericResidueFieldTranscendenceDegreeAt f x : WithBot ℕ∞) :=
        (le_add_of_nonneg_right (WithBot.coe_nonneg.mpr zero_le)).trans
          (ringKrullDim_stalk_add_residueFieldTranscendenceDegree_le f x)
      _ ≤ topologicalKrullDim Y + _ := add_le_add
        (by
          rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk Y]
          exact le_iSup (fun y : Y => ringKrullDim (Y.presheaf.stalk y)) (f x))
        (WithBot.coe_le_coe.mpr (iSup_le fun ξ => le_iSup_of_le ξ.1 le_rfl))
end AlgebraicGeometry
