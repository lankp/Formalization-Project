/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/ResidueFieldHull/PowerTorsionFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Artinian
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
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
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.MoreOnAlgebra.Ideal.RelationsOfSequence
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable

/-!
# The power-torsion filtration of an injective hull of the residue field

Let `R` be a local ring with maximal ideal `𝔪` and residue field `κ`, and `i : κ ⟶ E` an injective
hull of `κ` over `R`.  Then `E[𝔪^(n+1)]` is an injective hull of `κ` over `R / 𝔪^(n+1)`, and these
submodules exhaust `E` when `R` is Noetherian.  A module `M` in which every element is killed by a
power of `𝔪` embeds in `E^n` when the dimension of `M[𝔪]` over `κ` is `n`.

## Main definitions

* `Dualizing.kernelTorsion`: for a surjection `f : R → S`, the `S`-module `E[ker f]`.
* `Dualizing.kernelTorsionInclusion`: the factorization through `E[ker f]` of a map from an
  `S`-module to `E`.
* `Dualizing.maximalIdealPowTorsion`: the submodule `E[𝔪^(n+1)]`.
* `Dualizing.residueFieldToMaximalIdealPowTorsion`: the map `κ → E[𝔪^(n+1)]`.

## Main results

* `Module.IsInjectiveHull.comp_iso`, `Module.IsInjectiveHull.iso_comp`: injective hulls are stable
  under isomorphisms of the target and of the source.
* `Dualizing.isInjectiveHull_kernelTorsion_of_surjective`: for a surjection `f : R → S`, the module
  `E[ker f]` is an injective hull over `S`.
* `Dualizing.isInjectiveHull_maximalIdealPowTorsion`: `E[𝔪^(n+1)]` is an injective hull of `κ` over
  `R / 𝔪^(n+1)`.
* `Dualizing.iSup_maximalIdealPowTorsion_eq_top`: `E` is the union of the `E[𝔪^(n+1)]`.
* `Dualizing.exists_injective_to_pi_injectiveHull`: the embedding of `M` in `E^n`.

## References

* [Stacks Project, Tag 08Z2](https://stacks.math.columbia.edu/tag/08Z2)
* [Stacks Project, Tag 08Z3](https://stacks.math.columbia.edu/tag/08Z3)
* [Stacks Project, Tag 08Z4](https://stacks.math.columbia.edu/tag/08Z4)
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace Module.IsInjectiveHull

variable {C : Type*} [Category C] [Limits.HasZeroObject C] [Limits.HasPullbacks C] {X Y Z : C}

/-- An injective hull followed by an isomorphism is an injective hull. -/
public theorem comp_iso (f : X ⟶ Y) [Mono f] (hf : Module.IsInjectiveHull f) (e : Y ≅ Z) :
    Module.IsInjectiveHull (f ≫ e.hom) :=
  ⟨CategoryTheory.Injective.of_iso e hf.1, Module.isEssentialMono_comp f e.hom hf.2 fun Q hQ ↦ by
    simpa [(Subobject.isIso_iff_mk_eq_top e.hom).mp inferInstance] using hQ⟩

/-- An isomorphism followed by an injective hull is an injective hull. -/
public theorem iso_comp (e : X ≅ Y) (f : Y ⟶ Z) [Mono f] (hf : Module.IsInjectiveHull f) :
    Module.IsInjectiveHull (e.hom ≫ f) :=
  ⟨hf.1, fun Q hQ ↦ by
    rw [Subobject.mk_eq_mk_of_comm (e.hom ≫ f) f e rfl]
    exact hf.2 Q hQ⟩

end Module.IsInjectiveHull

namespace Dualizing

section QuotientRing

/-- The submodule `E[ker f]` for a surjective ring homomorphism `f : R → S`, as an `S`-module. -/
public noncomputable def kernelTorsion {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Surjective f)
    (E : ModuleCat.{w} R) : ModuleCat.{w} S :=
  letI : Module S (Submodule.torsionBySet R E (RingHom.ker f)) :=
    Module.compHom _ (RingHom.quotientKerEquivOfSurjective hf).symm.toRingHom
  ModuleCat.of S (Submodule.torsionBySet R E (RingHom.ker f))

/-- A linear map from an `S`-module `K` to an `R`-module `E` has values in `E[ker f]`. -/
public theorem hom_apply_mem_torsionBySet_ker
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (f : R →+* S)
    {K : ModuleCat.{w} S} {E : ModuleCat.{w} R}
    (i : (ModuleCat.restrictScalars.{w} f).obj K ⟶ E) (x : K) :
    i.hom x ∈ Submodule.torsionBySet R E (RingHom.ker f) := by
  rw [Submodule.mem_torsionBySet_iff]
  intro ⟨r, hr⟩
  change r • i.hom x = 0
  calc
    r • i.hom x = i.hom (r • (show (ModuleCat.restrictScalars f).obj K from x)) :=
      (i.hom.map_smul r _).symm
    _ = 0 := by
      rw [ModuleCat.restrictScalars.smul_def, (RingHom.mem_ker).mp hr, zero_smul]
      exact i.hom.map_zero

/-- A map from an `S`-module `K` to an `R`-module `E`, as a map from `K` to `E[ker f]`. -/
public noncomputable def kernelTorsionInclusion
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    {K : ModuleCat.{w} S} {E : ModuleCat.{w} R}
    (i : (ModuleCat.restrictScalars.{w} f).obj K ⟶ E) :
    K ⟶ kernelTorsion f hf E := by
  letI : Module S (Submodule.torsionBySet R E (RingHom.ker f)) :=
    Module.compHom _ (RingHom.quotientKerEquivOfSurjective hf).symm.toRingHom
  have hmem := hom_apply_mem_torsionBySet_ker f i
  let j : K →ₗ[S] (kernelTorsion f hf E) :=
    { toFun := fun x ↦ ⟨i.hom x, hmem x⟩
      map_add' := fun x y ↦ Subtype.ext (map_add i.hom x y)
      map_smul' := by
        intro s x
        apply Subtype.ext
        obtain ⟨r, rfl⟩ := hf s
        change i.hom (f r • x) = _
        calc
          i.hom (f r • x) = r • i.hom x := by
            change i.hom (r • (show (ModuleCat.restrictScalars f).obj K from x)) = _
            exact i.hom.map_smul r _
          _ = _ := by
            change r • i.hom x =
              ((((RingHom.quotientKerEquivOfSurjective hf).symm (f r)) •
                (⟨i.hom x, hmem x⟩ : Submodule.torsionBySet R E (RingHom.ker f)) :
                Submodule.torsionBySet R E (RingHom.ker f)) : E)
            rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
            simp only [Submodule.torsionBySet.mk_smul, Submodule.coe_smul] }
  exact ModuleCat.ofHom j

/-- `kernelTorsionInclusion` has the values of the given map. -/
@[simp]
public theorem kernelTorsionInclusion_apply
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    {K : ModuleCat.{w} S} {E : ModuleCat.{w} R}
    (i : (ModuleCat.restrictScalars.{w} f).obj K ⟶ E) (x : K) :
    ((show Submodule.torsionBySet R E (RingHom.ker f) from
      (kernelTorsionInclusion f hf i).hom x) : E) = i.hom x := by
  unfold kernelTorsionInclusion
  rfl

/-- `kernelTorsionInclusion` of a monomorphism is a monomorphism. -/
public instance instMonoKernelTorsionInclusion
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    {K : ModuleCat.{w} S} {E : ModuleCat.{w} R}
    (i : (ModuleCat.restrictScalars.{w} f).obj K ⟶ E) [Mono i] :
    Mono (kernelTorsionInclusion f hf i) := by
  rw [ModuleCat.mono_iff_injective]
  intro x y h
  apply (ModuleCat.mono_iff_injective i).mp (inferInstance : Mono i)
  simpa only [kernelTorsionInclusion_apply] using congrArg Subtype.val h

/-- The inclusion `E[ker f] → E`. -/
private noncomputable def kernelTorsionSubtype
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (E : ModuleCat.{w} R) :
    (ModuleCat.restrictScalars.{w} f).obj (kernelTorsion f hf E) ⟶ E := by
  letI : Module S (Submodule.torsionBySet R E (RingHom.ker f)) :=
    Module.compHom _ (RingHom.quotientKerEquivOfSurjective hf).symm.toRingHom
  exact ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars f).obj (kernelTorsion f hf E)) (Y := E)
    { toFun := fun x ↦ (x : Submodule.torsionBySet R E (RingHom.ker f)).1
      map_add' := fun _ _ ↦ rfl
      map_smul' := by
        intro r x
        change ((((RingHom.quotientKerEquivOfSurjective hf).symm (f r)) •
          (show Submodule.torsionBySet R E (RingHom.ker f) from x) :
          Submodule.torsionBySet R E (RingHom.ker f)) : E) =
          r • ((show Submodule.torsionBySet R E (RingHom.ker f) from x) : E)
        rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
        rw [Submodule.torsionBySet.mk_smul]
        rfl }

/-- `E[ker f]` is injective over `S` if `E` is injective over `R`. -/
private theorem injective_kernelTorsion
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (E : ModuleCat.{w} R)
    (hE : Injective E) : Injective (kernelTorsion f hf E) := by
  refine ⟨?_⟩
  intro X Y g j hj
  let jR := (ModuleCat.restrictScalars.{w} f).map j
  let gR := (ModuleCat.restrictScalars.{w} f).map g ≫ kernelTorsionSubtype f hf E
  have hjR : Mono jR := inferInstance
  obtain ⟨hR, hhR⟩ := @Injective.factors _ _ E hE _ _ gR jR hjR
  refine ⟨kernelTorsionInclusion f hf hR, ?_⟩
  ext x
  apply Subtype.ext
  have h := congrArg (fun k : (ModuleCat.restrictScalars f).obj X ⟶ E ↦ k.hom x) hhR
  change hR.hom (j.hom x) = (g.hom x : Submodule.torsionBySet R E (RingHom.ker f)).1 at h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    kernelTorsionInclusion_apply] using h

/-- **[Stacks, Tag 08Z2].**  Let `f : R → S` be a surjective ring homomorphism and `K` an `S`-module
with an injective hull `E` over `R`.  Then `E[ker f]` is an injective hull of `K` over `S`. -/
@[stacks 08Z2]
public theorem isInjectiveHull_kernelTorsion_of_surjective
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f)
    {K : ModuleCat.{w} S} {E : ModuleCat.{w} R}
    (i : (ModuleCat.restrictScalars.{w} f).obj K ⟶ E) [Mono i]
    (hi : Module.IsInjectiveHull i) :
    Module.IsInjectiveHull (kernelTorsionInclusion f hf i) := by
  refine ⟨injective_kernelTorsion f hf E hi.1, ?_⟩
  apply (Module.isEssentialMono_iff_exists_smul_mem_range (kernelTorsionInclusion f hf i)).2
  intro x hx
  have hxE : ((show Submodule.torsionBySet R E (RingHom.ker f) from x) : E) ≠ 0 :=
    fun hz ↦ hx (Subtype.ext hz)
  obtain ⟨r, ⟨k, hk⟩, hr0⟩ :=
    (Module.isEssentialMono_iff_exists_smul_mem_range i).1 hi.2 _ hxE
  have hsmul :
      ((show Submodule.torsionBySet R E (RingHom.ker f) from f r • x) : E) =
        r • ((show Submodule.torsionBySet R E (RingHom.ker f) from x) : E) :=
    (kernelTorsionSubtype f hf E).hom.map_smul r x
  refine ⟨f r, ?_, ?_⟩
  · change ∃ k : K, (kernelTorsionInclusion f hf i).hom k = f r • x
    refine ⟨k, Subtype.ext ?_⟩
    rw [hsmul]
    exact (kernelTorsionInclusion_apply f hf i k).trans hk
  · exact fun hz ↦ hr0 (hsmul.symm.trans (congrArg Subtype.val hz))

end QuotientRing

section PowerTorsionFiltration

/-- A monomorphism through which an essential monomorphism factors is essential. -/
private theorem isEssentialMono_of_mk_le
    {C : Type*} [Category C] [Limits.HasZeroObject C] [Limits.HasPullbacks C]
    {K P E : C} (i : K ⟶ E) (j : P ⟶ E) [Mono i] [Mono j]
    (hi : Module.IsEssentialMono i)
    (hij : Subobject.mk i ≤ Subobject.mk j) :
    Module.IsEssentialMono j := by
  intro q hq hj
  exact hi q hq (le_bot_iff.mp ((inf_le_inf_left q hij).trans_eq hj))

/-- The submodule `E[𝔪^(n+1)]` of an `R`-module `E`. -/
public abbrev maximalIdealPowTorsion (R : Type u) [CommRing R] [IsLocalRing R]
    (E : ModuleCat.{v} R) (n : ℕ) : Submodule R E :=
  Submodule.torsionBySet R E ((IsLocalRing.maximalIdeal R) ^ (n + 1) : Ideal R)

/-- The residue field is killed by `𝔪^(n+1)`. -/
public theorem isTorsionBySet_residueField_maximalIdeal_pow
    (R : Type u) [CommRing R] [IsLocalRing R] (n : ℕ) :
    Module.IsTorsionBySet R (IsLocalRing.ResidueField R)
      ((IsLocalRing.maximalIdeal R) ^ (n + 1) : Ideal R) :=
  fun x a ↦ by
    rw [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq,
      (IsLocalRing.residue_eq_zero_iff (a : R)).2
      (Ideal.pow_le_self (Nat.succ_ne_zero n) a.property), zero_mul]

/-- A module isomorphic to the residue field is killed by `𝔪^(n+1)`. -/
public theorem isTorsionBySet_maximalIdeal_pow_of_equiv
    (R : Type u) [CommRing R] [IsLocalRing R] (K : ModuleCat.{v} R)
    (e : IsLocalRing.ResidueField R ≃ₗ[R] K) (n : ℕ) :
    Module.IsTorsionBySet R K
      ((IsLocalRing.maximalIdeal R) ^ (n + 1) : Ideal R) :=
  fun x a ↦ by
    rw [← e.apply_symm_apply x, ← e.map_smul]
    simpa using congrArg e
      (@isTorsionBySet_residueField_maximalIdeal_pow R _ _ n (e.symm x) a)

/-- A map `i : κ → E` as a map `κ → E[𝔪^(n+1)]` of modules over `R / 𝔪^(n+1)`, where `K` is a module
isomorphic to the residue field `κ`. -/
public noncomputable def residueFieldToMaximalIdealPowTorsion
    (R : Type u) [CommRing R] [IsLocalRing R]
    {K E : ModuleCat.{v} R} (e : IsLocalRing.ResidueField R ≃ₗ[R] K)
    (i : K ⟶ E) (n : ℕ) :
    let hK := isTorsionBySet_maximalIdeal_pow_of_equiv R K e n
    letI := hK.module
    K →ₗ[R ⧸ (IsLocalRing.maximalIdeal R) ^ (n + 1)]
      maximalIdealPowTorsion R E n := by
  let hK := isTorsionBySet_maximalIdeal_pow_of_equiv R K e n
  letI := hK.module
  exact
    { toFun := fun x ↦ ⟨i.hom x, by
        rw [Submodule.mem_torsionBySet_iff]
        intro a
        rw [← i.hom.map_smul]
        exact (congrArg i.hom <| @hK x a).trans i.hom.map_zero⟩
      map_add' := fun _ _ ↦ Subtype.ext (i.hom.map_add _ _)
      map_smul' := fun q x ↦ Quotient.inductionOn' q fun r ↦
        Subtype.ext (i.hom.map_smul r x) }

/-- The map `κ → E[𝔪^(n+1)]` is injective if `κ → E` is. -/
public theorem residueFieldToMaximalIdealPowTorsion_injective
    (R : Type u) [CommRing R] [IsLocalRing R]
    {K E : ModuleCat.{v} R} (e : IsLocalRing.ResidueField R ≃ₗ[R] K)
    (i : K ⟶ E) (hi : Function.Injective i.hom) (n : ℕ) :
    Function.Injective (residueFieldToMaximalIdealPowTorsion R e i n) :=
  fun _ _ h ↦ by
    apply hi
    have h' := congrArg Subtype.val h
    dsimp only [residueFieldToMaximalIdealPowTorsion] at h'
    exact h'

/-- The `𝔪`-primary component of `E` is the union of the `E[𝔪^(n+1)]`. -/
private theorem primaryComponent_maximalIdeal_eq_iSup
    (R : Type u) [CommRing R] [IsLocalRing R] (E : ModuleCat.{v} R) :
    Ideal.primaryComponent E (IsLocalRing.maximalIdeal R) =
      ⨆ n : ℕ, maximalIdealPowTorsion R E n := by
  let m := IsLocalRing.maximalIdeal R
  have hm : Monotone (fun n : ℕ ↦ Submodule.torsionBySet R E (m ^ n : Ideal R)) :=
    fun a b hab ↦ Submodule.torsionBySet_le_torsionBySet_pow a b hab m
  simpa only [Ideal.primaryComponent, maximalIdealPowTorsion, m] using
    (hm.iSup_nat_add 1).symm

/-- An `R`-module killed by `I` is the restriction of scalars of itself as an `R / I`-module. -/
private noncomputable def restrictScalarsQuotientIso {R : Type u} [CommRing R] (I : Ideal R)
    (K : ModuleCat.{v} R) (hK : Module.IsTorsionBySet R K I) :
    letI := hK.module
    (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj (ModuleCat.of (R ⧸ I) K) ≅ K := by
  letI : Module (R ⧸ I) K := hK.module
  let Kq : ModuleCat.{v} (R ⧸ I) := ModuleCat.of (R ⧸ I) K
  let e : (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj Kq ≃ₗ[R] K :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by
        change (Ideal.Quotient.mk I r • x : K) = r • x
        exact Module.IsTorsionBySet.mk_smul hK r x }
  exact e.toModuleIso

/-- For the projection `R → R / I`, the module `E[ker]` is `E[I]`. -/
private noncomputable def kernelTorsionQuotientEquiv {R : Type u} [CommRing R] (I : Ideal R)
    (E : ModuleCat.{v} R) :
    kernelTorsion (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective E ≃ₗ[R ⧸ I]
      ModuleCat.of (R ⧸ I) (Submodule.torsionBySet R E (I : Set R)) := by
  let f : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  let T : Submodule R E := Submodule.torsionBySet R E (I : Set R)
  have hker : RingHom.ker f = I := Ideal.mk_ker
  have hUT : Submodule.torsionBySet R E (RingHom.ker f) = T := by
    rw [hker]
  exact
    { toFun := fun x ↦ ⟨x.1, hUT.le x.prop⟩
      invFun := fun x ↦ ⟨x.1, hUT.ge x.prop⟩
      left_inv := fun x ↦ Subtype.ext rfl
      right_inv := fun x ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun q x ↦ by
        induction q using Quotient.inductionOn' with
        | h r =>
          apply Subtype.ext
          let xt : T := ⟨x.1, hUT.le x.prop⟩
          have ht : (Ideal.Quotient.mk I r : R ⧸ I) • xt = r • xt :=
            Submodule.torsionBySet.mk_smul I r xt
          exact ((kernelTorsionSubtype f hf E).hom.map_smul r x).trans
            (congrArg (fun y : T ↦ (y : E)) ht).symm }

/-- **[Stacks, Tag 08Z4], the submodules `E_n`.**  Let `E` be an injective hull over `R` of the
residue field `κ` of a local ring `R`.  Then `E[𝔪^(n+1)]` is an injective hull of `κ` over `R /
𝔪^(n+1)`.  The source states that an injective hull `E_n` over `R / 𝔪^n` is `E[𝔪^n]`. -/
@[stacks 08Z4 "the submodules E_n"]
public theorem isInjectiveHull_maximalIdealPowTorsion
    (R : Type u) [CommRing R] [IsLocalRing R]
    (K E : ModuleCat.{v} R) (e : IsLocalRing.ResidueField R ≃ₗ[R] K)
    (i : K ⟶ E) [Mono i]
    (hE : Module.IsInjectiveHull i) (n : ℕ) :
    let hK := isTorsionBySet_maximalIdeal_pow_of_equiv R K e n
    letI := hK.module
    let j := residueFieldToMaximalIdealPowTorsion R e i n
    letI : Mono (ModuleCat.ofHom j) :=
      (ModuleCat.mono_iff_injective _).2
        (residueFieldToMaximalIdealPowTorsion_injective R e i
          ((ModuleCat.mono_iff_injective i).1 (by infer_instance)) n)
    Module.IsInjectiveHull (ModuleCat.ofHom j) := by
  let I : Ideal R := (IsLocalRing.maximalIdeal R) ^ (n + 1)
  let hK := isTorsionBySet_maximalIdeal_pow_of_equiv R K e n
  let : Module (R ⧸ I) K := hK.module
  let f : R →+* R ⧸ I := Ideal.Quotient.mk I
  let Kq : ModuleCat.{v} (R ⧸ I) := ModuleCat.of (R ⧸ I) K
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  let kIso : (ModuleCat.restrictScalars f).obj Kq ≅ K := restrictScalarsQuotientIso I K hK
  have hq : Module.IsInjectiveHull (kernelTorsionInclusion f hf (kIso.hom ≫ i)) :=
    isInjectiveHull_kernelTorsion_of_surjective f hf (kIso.hom ≫ i)
      (Module.IsInjectiveHull.iso_comp kIso i hE)
  let tIso : kernelTorsion f hf E ≅ ModuleCat.of (R ⧸ I) (maximalIdealPowTorsion R E n) :=
    (kernelTorsionQuotientEquiv I E).toModuleIso
  let j := residueFieldToMaximalIdealPowTorsion R e i n
  have hj : kernelTorsionInclusion f hf (kIso.hom ≫ i) ≫ tIso.hom = ModuleCat.ofHom j :=
    ModuleCat.hom_ext (LinearMap.ext fun x ↦
      Subtype.ext (kernelTorsionInclusion_apply f hf (kIso.hom ≫ i) x))
  have : Mono (ModuleCat.ofHom j) := by
    rw [← hj]
    infer_instance
  change Module.IsInjectiveHull (ModuleCat.ofHom j)
  have hcomp := Module.IsInjectiveHull.comp_iso _ hq tIso
  exact ⟨hcomp.1, fun q hq0 ↦ by simpa only [← hj] using hcomp.2 q hq0⟩

/-- **[Stacks, Tag 08Z4], the union.**  An injective hull `E` of the residue field of a Noetherian
local ring is the union of the submodules `E[𝔪^(n+1)]`. -/
@[stacks 08Z4 "the union"]
public theorem iSup_maximalIdealPowTorsion_eq_top
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (K E : ModuleCat.{v} R) (e : IsLocalRing.ResidueField R ≃ₗ[R] K)
    (i : K ⟶ E) [Mono i]
    (hE : Module.IsInjectiveHull i) :
    (⨆ n : ℕ, maximalIdealPowTorsion R E n) = ⊤ := by
  let P : Submodule R E := Ideal.primaryComponent E (IsLocalRing.maximalIdeal R)
  have : Module.Injective R E := (Module.injective_iff_injective_object R E).mpr hE.1
  have hPInj : Module.Injective R P :=
    Module.injective_primaryComponent E (IsLocalRing.maximalIdeal R)
  have hmem (x : K) : i.hom x ∈ P := by
    change i.hom x ∈ Ideal.primaryComponent E (IsLocalRing.maximalIdeal R)
    rw [primaryComponent_maximalIdeal_eq_iSup]
    apply Submodule.mem_iSup_of_mem 0
    rw [Submodule.mem_torsionBySet_iff]
    intro a
    rw [← i.hom.map_smul]
    exact (congrArg i.hom
      (@isTorsionBySet_maximalIdeal_pow_of_equiv R _ _ K e 0 x a)).trans
      i.hom.map_zero
  let g : K ⟶ ModuleCat.of R P := ModuleCat.ofHom (i.hom.codRestrict P hmem)
  let j : ModuleCat.of R P ⟶ E := ModuleCat.ofHom P.subtype
  have : Mono j := (ModuleCat.mono_iff_injective j).2 P.subtype_injective
  have hfac : i = g ≫ j := by
    ext x
    rfl
  have hIso : IsIso j := (Module.injective_iff_isIso_essentialMono R P).mp hPInj E j
    (isEssentialMono_of_mk_le i j hE.2 (Subobject.mk_le_mk_of_comm g hfac))
  rw [← primaryComponent_maximalIdeal_eq_iSup]
  exact P.range_subtype.symm.trans
    (LinearMap.range_eq_top.mpr ((ConcreteCategory.isIso_iff_bijective j).mp hIso).2)

end PowerTorsionFiltration

section EmbedIntoHull

/-- A linear map from a module whose elements are killed by powers of `I` is injective if its kernel
contains no nonzero element killed by `I`. -/
private theorem injective_of_torsionBySet_eq_zero
    {R : Type u} [CommRing R] (I : Ideal R) {M : Type v} {N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hM : ∀ x : M, ∃ e : ℕ, ∀ r ∈ (I ^ e : Ideal R), r • x = 0)
    (hf : ∀ x ∈ Submodule.torsionBySet R M (I : Set R), f x = 0 → x = 0) :
    Function.Injective f := by
  let T : Submodule R M := LinearMap.ker f
  have hT0 : Submodule.torsionBySet R T (I : Set R) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hs : (x : M) ∈ Submodule.torsionBySet R M (I : Set R) :=
      (Submodule.mem_torsionBySet_iff _ _).mpr
        (fun a ↦ congrArg Subtype.val ((Submodule.mem_torsionBySet_iff _ _).mp hx a))
    exact Subtype.ext (hf x hs (LinearMap.mem_ker.mp x.property))
  refine (LinearMap.ker_eq_bot).mp ?_
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨e, he⟩ := hM x
  have ht : (⟨x, hx⟩ : T) ∈
      Submodule.torsionBySet R T ((I ^ e : Ideal R) : Set R) :=
    (Submodule.mem_torsionBySet_iff _ _).mpr (fun a ↦ Subtype.ext (he a a.property))
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · simpa using he 1 (by simp)
  · rw [Ideal.torsionBySet_pow_eq_bot I hT0 e he0] at ht
    exact congrArg Subtype.val ht

/-- **[Stacks, Tag 08Z3].**  Let `E` be an injective hull of the residue field `κ` of a local ring,
and `M` a module in which every element is killed by a power of `𝔪`.  If the dimension of `M[𝔪]`
over `κ` is `n`, then `M` embeds in `E^n`. -/
@[stacks 08Z3]
public theorem exists_injective_to_pi_injectiveHull
    (R : Type u) [CommRing R] [IsLocalRing R]
    (M : Type v) (E : Type u) [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    (i : ModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R) ⟶ ModuleCat.of R E) [Mono i]
    (hi : Module.IsInjectiveHull i)
    (hM : ∀ x : M, ∃ e : ℕ, ∀ r ∈ (IsLocalRing.maximalIdeal R ^ e : Ideal R),
      r • x = 0)
    (n : ℕ)
    [Module.Finite (R ⧸ IsLocalRing.maximalIdeal R)
      (Submodule.torsionBySet R M (IsLocalRing.maximalIdeal R))]
    (hn : Module.finrank (R ⧸ IsLocalRing.maximalIdeal R)
      (Submodule.torsionBySet R M (IsLocalRing.maximalIdeal R)) = n) :
    ∃ f : M →ₗ[R] (Fin n → E), Function.Injective f := by
  let I : Ideal R := IsLocalRing.maximalIdeal R
  let K := R ⧸ IsLocalRing.maximalIdeal R
  let S : Submodule R M := Submodule.torsionBySet R M I
  let : Field K := IsLocalRing.ResidueField.field R
  let moduleKS : Module K S := by dsimp [K, S, I]; infer_instance
  let : Module K S := moduleKS
  let : Module.Free K S := @Module.Free.of_divisionRing K S _ _ moduleKS
  let : Module.Injective R E := (Module.injective_iff_injective_object R E).mpr hi.1
  let e : S ≃ₗ[K] (Fin n → K) :=
    LinearEquiv.ofFinrankEq S (Fin n → K) (by simpa [S, K, I, Module.finrank_pi] using hn)
  let g : S →ₗ[R] (Fin n → E) :=
    LinearMap.pi fun j ↦ i.hom.comp (((LinearMap.proj j).comp e.toLinearMap).restrictScalars R)
  have hg : Function.Injective g := by
    intro x y hxy
    apply e.injective
    funext j
    exact (ModuleCat.mono_iff_injective i).mp inferInstance (congrFun hxy j)
  obtain ⟨f, hf⟩ := Module.Injective.extension_property R (Fin n → E)
    S M S.subtype S.subtype_injective g
  refine ⟨f, injective_of_torsionBySet_eq_zero I f hM fun x hs hx ↦ ?_⟩
  have hgx : g ⟨x, hs⟩ = 0 := (LinearMap.congr_fun hf ⟨x, hs⟩).symm.trans hx
  exact congrArg Subtype.val (hg (hgx.trans (map_zero g).symm))

end EmbedIntoHull

end Dualizing
