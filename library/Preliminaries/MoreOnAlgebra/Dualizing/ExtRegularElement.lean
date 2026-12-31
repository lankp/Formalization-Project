/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/ExtRegularElement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Regular.Category
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import Preliminaries.MoreOnAlgebra.Homology.InjectiveDimension.Noetherian
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Dimension.Equidimensional

/-!
# The long exact sequence of `Ext` for a regular element

Let `A` be a commutative ring, `f` an element that is a nonzerodivisor on a module `M`, and `K` an
object of `D(A)`. The sequence `0 → M → M → M/f → 0` gives a long exact sequence of the groups
`Ext^i(M, K)` and `Ext^i(M/f, K)`. So the quotient of `Ext^i(M, K)` by `f` embeds in
`Ext^{i+1}(M/f, K)`.

## Main definitions

* `Dualizing.moduleExtInto`: the group `Ext^i(M, K)` for a module `M`.
* `Dualizing.extFromQuotient` and `Dualizing.extConnecting`: the maps of the long exact sequence.
* `Dualizing.quotientExtEmbedding`: the embedding.

## Main results

* `Dualizing.exact_extConnecting_extFromQuotient`, `Dualizing.exact_extFromQuotient_lsmul` and
  `Dualizing.exact_lsmul_extConnecting`: the sequence is exact.
* `Dualizing.supportDim_ext_quotient_add_one`: for a dualizing complex the support of `Ext^i(M, K)`
  has at most one dimension more than that of its quotient by `f`.

## Implementation notes

Two private statements, that a ring with a dualizing complex is small and that `Ext` of a finite
module is finite, are taken from their modules by `import all`.

## References

* [Stacks Project, Tag 0A7U](https://stacks.math.columbia.edu/tag/0A7U)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated Pretriangulated.Opposite DerivedCategory
open Pointwise

attribute [local instance] HasDerivedCategory.standard

universe v u

namespace Dualizing

/-- The group `Ext^i(M, K)` of a module `M` and an object `K` of the derived category. It is an
abbreviation, since it is a case of `DerivedCategory.Ext`. -/
noncomputable abbrev moduleExtInto {A : Type u} [CommRing A]
    (M : Type v) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{v} A)) (i : ℤ) :=
  DerivedCategory.Ext
    ((DerivedCategory.singleFunctor (ModuleCat.{v} A) 0).obj (ModuleCat.of A M)) K i

/-- The map `Ext^i(M/f, K) → Ext^i(M, K)`. -/
@[simps]
noncomputable def extFromQuotient
    {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{v} A)) (f : A) (i : ℤ) :
    moduleExtInto (QuotSMulTop f M) K i →ₗ[A] moduleExtInto M K i where
  toFun x := (DerivedCategory.singleFunctor (ModuleCat.{v} A) 0).map
    (ModuleCat.ofHom (f • (⊤ : Submodule A M)).mkQ) ≫ x
  map_add' := by intros; simp
  map_smul' := by intros; simp

/-- The connecting map `Ext^i(M, K) → Ext^{i+1}(M/f, K)` of the sequence `0 → M → M → M/f → 0`. -/
noncomputable def extConnecting
    {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{v} A)) (f : A) (hreg : IsSMulRegular M f) (i : ℤ) :
    moduleExtInto M K i →ₗ[A] moduleExtInto (QuotSMulTop f M) K (i + 1) :=
  (Linear.leftComp A _
    (hreg.smulShortComplex_shortExact (M := ModuleCat.of A M)).singleTriangle.mor₃).comp
      ((Linear.rightComp A _
        ((shiftFunctorAdd' (DerivedCategory (ModuleCat.{v} A)) i 1 (i + 1) rfl).inv.app K)).comp
          ((shiftFunctor (DerivedCategory (ModuleCat.{v} A)) 1).mapLinearMap A))

/-- The opposite of the triangle of `0 → M → M → M/f → 0`. -/
private noncomputable abbrev opSingleTriangle
    {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M] (f : A)
    (hreg : IsSMulRegular M f) :=
  (Pretriangulated.triangleOpEquivalence _).functor.obj
    (Opposite.op (hreg.smulShortComplex_shortExact (M := ModuleCat.of A M)).singleTriangle)

/-- The opposite of the triangle of `0 → M → M → M/f → 0` is distinguished. -/
private theorem opSingleTriangle_distinguished
    {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M] (f : A)
    (hreg : IsSMulRegular M f) : opSingleTriangle M f hreg ∈ distTriang _ :=
  Pretriangulated.op_distinguished _ (hreg.smulShortComplex_shortExact
    (M := ModuleCat.of A M)).singleTriangle_distinguished

/-- The map `extConnecting` is the connecting map of the long exact sequence of the functor
`Hom(-, K)`. -/
private theorem coe_extConnecting_eq_homologySequenceδ
    {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{v} A)) (f : A) (hreg : IsSMulRegular M f) (i : ℤ) :
    ⇑(extConnecting M K f hreg i) = ⇑((preadditiveYoneda.obj K).homologySequenceδ
      (opSingleTriangle M f hreg) i (i + 1) rfl) := by
  funext x
  exact (Pretriangulated.preadditiveYoneda_homologySequenceδ_apply
    (T := (hreg.smulShortComplex_shortExact (M := ModuleCat.of A M)).singleTriangle)
    i (i + 1) rfl x).symm

/-- The multiplication by `f` on `Ext^i(M, K)` is the second map of the long exact sequence of
`Hom(-, K)`. -/
private theorem smul_eq_map_opSingleTriangle_mor₂
    {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{v} A)) (f : A) (hreg : IsSMulRegular M f) (i : ℤ) :
    (fun x : moduleExtInto M K i ↦ f • x) =
      ⇑(((preadditiveYoneda.obj K).shift i).map (opSingleTriangle M f hreg).mor₂) := by
  funext x
  change f • x = (DerivedCategory.singleFunctor (ModuleCat A) 0).map
    (f • 𝟙 (ModuleCat.of A M)) ≫ x
  simp [Functor.map_smul, Linear.smul_comp]

/-- The map `extFromQuotient` is the first map of the long exact sequence of `Hom(-, K)`. -/
private theorem coe_extFromQuotient_eq_map_opSingleTriangle_mor₁
    {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{v} A)) (f : A) (hreg : IsSMulRegular M f) (i : ℤ) :
    ⇑(extFromQuotient M K f i) =
      ⇑(((preadditiveYoneda.obj K).shift i).map (opSingleTriangle M f hreg).mor₁) := by
  funext x
  change (DerivedCategory.singleFunctor (ModuleCat A) 0).map
    (ModuleCat.ofHom (f • (⊤ : Submodule A M)).mkQ) ≫ x = (DerivedCategory.singleFunctor
      (ModuleCat A) 0).map (ModuleCat.smulShortComplex (ModuleCat.of A M) f).g ≫ x
  congr 1

/-- The sequence `Ext^i(M, K) → Ext^{i+1}(M/f, K) → Ext^{i+1}(M, K)` is exact. -/
theorem exact_extConnecting_extFromQuotient
    {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{v} A)) (f : A) (hreg : IsSMulRegular M f) (i : ℤ) :
    Function.Exact (extConnecting M K f hreg i) (extFromQuotient M K f (i + 1)) := by
  have h := (preadditiveYoneda.obj K).homologySequence_exact₁ _
    (opSingleTriangle_distinguished M f hreg) i (i + 1) rfl
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  rw [coe_extConnecting_eq_homologySequenceδ, coe_extFromQuotient_eq_map_opSingleTriangle_mor₁]
  exact h

/-- The sequence `Ext^i(M/f, K) → Ext^i(M, K) → Ext^i(M, K)`, the last map being the multiplication
by `f`, is exact. -/
theorem exact_extFromQuotient_lsmul
    {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{v} A)) (f : A) (hreg : IsSMulRegular M f) (i : ℤ) :
    Function.Exact (extFromQuotient M K f i)
      (LinearMap.lsmul A (moduleExtInto M K i) f) := by
  have h := (preadditiveYoneda.obj K).homologySequence_exact₂ _
    (opSingleTriangle_distinguished M f hreg) i
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  change Function.Exact (extFromQuotient M K f i) (fun x ↦ f • x)
  rw [coe_extFromQuotient_eq_map_opSingleTriangle_mor₁, smul_eq_map_opSingleTriangle_mor₂]
  exact h

/-- The sequence `Ext^i(M, K) → Ext^i(M, K) → Ext^{i+1}(M/f, K)`, the first map being the
multiplication by `f`, is exact. -/
theorem exact_lsmul_extConnecting
    {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{v} A)) (f : A) (hreg : IsSMulRegular M f) (i : ℤ) :
    Function.Exact (LinearMap.lsmul A (moduleExtInto M K i) f)
      (extConnecting M K f hreg i) := by
  have h := (preadditiveYoneda.obj K).homologySequence_exact₃ _
    (opSingleTriangle_distinguished M f hreg) i (i + 1) rfl
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  change Function.Exact (fun x : moduleExtInto M K i ↦ f • x) (extConnecting M K f hreg i)
  rw [smul_eq_map_opSingleTriangle_mor₂, coe_extConnecting_eq_homologySequenceδ]
  exact h

/-- The injective map from the quotient of `Ext^i(M, K)` by `f` to `Ext^{i+1}(M/f, K)` that is
induced by the connecting map. -/
noncomputable def quotientExtEmbedding
    {A : Type u} [CommRing A] (M : Type v) [AddCommGroup M] [Module A M]
    (K : DerivedCategory (ModuleCat.{v} A)) (f : A) (hreg : IsSMulRegular M f) (i : ℤ) :
    {ι : QuotSMulTop f (moduleExtInto M K i) →ₗ[A]
        moduleExtInto (QuotSMulTop f M) K (i + 1) //
      Function.Injective ι ∧
      (∀ x : moduleExtInto M K i,
        ι ((f • (⊤ : Submodule A (moduleExtInto M K i))).mkQ x) =
          extConnecting M K f hreg i x)} :=
  have hker : LinearMap.ker (extConnecting M K f hreg i) =
      f • (⊤ : Submodule A (moduleExtInto M K i)) := by
    rw [LinearMap.exact_iff.mp (exact_lsmul_extConnecting M K f hreg i)]
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists]
    simp [LinearMap.mem_range, LinearMap.lsmul_apply]
  ⟨Submodule.liftQ _ _ hker.ge,
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ hker.ge hker.le), fun _ ↦ rfl⟩

/-- Let `K` be a dualizing complex over a Noetherian local ring, `M` finite and `f` in the maximal
ideal. If `Ext^i(M, K) ≠ 0`, the dimension of its support is at most one more than that of its
quotient by `f`. -/
theorem supportDim_ext_quotient_add_one
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K)
    {f : A} (hf : f ∈ IsLocalRing.maximalIdeal A) (i : ℤ)
    [Nontrivial (moduleExtInto M K i)] :
    Module.supportDim A (moduleExtInto M K i) ≤
      Module.supportDim A (QuotSMulTop f (moduleExtInto M K i)) + 1 := by
  have : Module.Finite A (moduleExtInto M K i) := by
    have : Small.{v} A := small_base_from_dualizing K hK
    obtain ⟨a, b, ⟨J, hJGE, -, -, ⟨e⟩⟩⟩ := hK.finiteInjectiveDimension
    have : J.IsStrictlyGE a := hJGE
    have : K.IsGE a := DerivedCategory.TStructure.t.isGE_of_iso e.symm a
    exact DCAG.DerivedHomFiniteness.finite_ext_of_isGE (ModuleCat.of A M) K a
      hK.finiteCohomology i
  exact Module.supportDim_le_supportDim_quotSMulTop_succ hf

end Dualizing
