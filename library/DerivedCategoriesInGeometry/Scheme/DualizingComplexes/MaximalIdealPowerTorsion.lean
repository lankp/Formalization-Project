/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/MaximalIdealPowerTorsion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Normalized
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable
public import Mathlib.Algebra.Lie.OfAssociative
public import Std.Tactic.BVDecide.Normalize.Prop
import Preliminaries.MoreOnAlgebra.IPowerTorsion.Resolution
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Length.Finiteness
public import Preliminaries.CommutativeAlgebra.Support.Finite
import Preliminaries.CommutativeAlgebra.Depth.Nakayama
import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion

/-!
# The torsion of a module at the maximal ideal

Let `(A, 𝔪)` be a Noetherian local ring and `M` a finite `A`-module. The submodule `M[𝔪^∞]` of the
elements annihilated by a power of `𝔪` has finite length, and the quotient `M/M[𝔪^∞]` has positive
depth and, if the support of `M` has positive dimension, the same dimension of the support as `M`.

For an object `ω` of `D(A)`, the sequence `0 → M[𝔪^∞] → M → M/M[𝔪^∞] → 0` gives the exact sequence
`Ext⁰(M/M[𝔪^∞], ω) → Ext⁰(M, ω) → Ext⁰(M[𝔪^∞], ω) → Ext¹(M/M[𝔪^∞], ω)`. If `Ext⁰(-, ω)` is Matlis
duality on the modules of finite length, its third term is `Hom_A(M[𝔪^∞], E)`.

## Main definitions

* `Dualizing.maximalIdealPowerTorsion`, `Dualizing.quotientMaximalIdealPowerTorsion`: `M[𝔪^∞]` and
  `M/M[𝔪^∞]`.
* `Dualizing.extPrecomp`: the map `Extⁱ(N', ω) → Extⁱ(N, ω)` of a linear map `N → N'`.
* `Dualizing.extComparison`, `Dualizing.extRestriction`, `Dualizing.extBoundary`: the maps of the
  exact sequence.
* `Dualizing.NaturalMatlisExtComparison`: a natural isomorphism `Ext⁰(N, ω) = Hom_A(N, E)` on the
  modules of finite length.

## Main results

* `Dualizing.isFiniteLength_maximalIdealPowerTorsion`,
  `Dualizing.depth_quotientMaximalIdealPowerTorsion_pos`,
  `Dualizing.supportDim_quotientMaximalIdealPowerTorsion`: the properties of `M[𝔪^∞]` and
  `M/M[𝔪^∞]`.
* `Dualizing.exact_extComparison_matlisRestriction`, `Dualizing.exact_matlisRestriction_boundary`:
  the exact sequence with `Hom_A(M[𝔪^∞], E)`.

## Implementation notes

`Extⁱ(M, ω)` is `DerivedCategory.Ext`, the morphisms `M ⟶ ω⟦i⟧` of the derived category, because `ω`
is a complex.

## References

* [Stacks Project, Tag 0A7U](https://stacks.math.columbia.edu/tag/0A7U)
* [Stacks Project, Tag 0AW0](https://stacks.math.columbia.edu/tag/0AW0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Pretriangulated IsLocalRing

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- Contravariant functoriality of `Extⁱ(-, ω)` for a linear map of modules. -/
def extPrecomp {A : Type u} [CommRing A]
    {N N' : Type (max v u)} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
    (f : N →ₗ[A] N') (ω : DerivedCategory (ModuleCat.{max v u} A)) (i : ℤ) :
    DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj (ModuleCat.of A N')) ω i →+
      DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj (ModuleCat.of A N)) ω i where
  toFun x := (ShiftedHom.mk₀ 0 rfl ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map
    (ModuleCat.ofHom f))).comp x (add_zero i)
  map_zero' := ShiftedHom.comp_zero _ _ _
  map_add' x y := ShiftedHom.comp_add _ x y _

/-- The map `extPrecomp f ω i` is the composition with `f` in the derived category. -/
lemma extPrecomp_apply {A : Type u} [CommRing A]
    {N N' : Type (max v u)} [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']
    (f : N →ₗ[A] N') (ω : DerivedCategory (ModuleCat.{max v u} A)) (i : ℤ)
    (x : (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj (ModuleCat.of A N') ⟶
      ω⟦i⟧) :
    extPrecomp f ω i x =
      (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map (ModuleCat.ofHom f) ≫ x := by
  exact ShiftedHom.mk₀_comp (0 : ℤ) rfl
    ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map (ModuleCat.ofHom f)) x

/-- A natural isomorphism `Ext⁰(N, ω) = Hom_A(N, E)` on the modules `N` of finite length. For a
normalized dualizing complex `ω` and an injective hull `E` of the residue field it is given by local
duality ([Stacks, Tag 0A7Q]). -/
structure NaturalMatlisExtComparison (A : Type u) [CommRing A]
    (ω : DerivedCategory (ModuleCat.{max v u} A))
    (E : Type (max v u)) [AddCommGroup E] [Module A E] where
  /-- For each finite-length `N`, an isomorphism `Ext⁰(N, ω) ≃+ Hom_A(N, E)`. -/
  equiv : ∀ (N : Type (max v u)) [AddCommGroup N] [Module A N],
    IsFiniteLength A N →
      (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
          (ModuleCat.of A N)) ω 0 ≃+ (N →ₗ[A] E))
  /-- The isomorphisms `equiv` commute with precomposition by `A`-linear maps `N → N'`. -/
  naturality : ∀ (N N' : Type (max v u)) [AddCommGroup N] [Module A N]
    [AddCommGroup N'] [Module A N'] (hN : IsFiniteLength A N)
    (hN' : IsFiniteLength A N') (f : N →ₗ[A] N')
    (x : DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
        (ModuleCat.of A N')) ω 0),
    equiv N hN (extPrecomp f ω 0 x) = (equiv N' hN' x).comp f

section Torsion

variable {A : Type u} [CommRing A] [IsLocalRing A] (M : Type (max v u))
  [AddCommGroup M] [Module A M]

/-- The submodule `M[𝔪^∞]` of the elements annihilated by a power of the maximal ideal. It is
reducible, because it is a submodule of Mathlib. -/
abbrev maximalIdealPowerTorsion : Submodule A M :=
  Ideal.primaryComponent M (maximalIdeal A)

/-- The quotient `M/M[𝔪^∞]`. It is reducible, so that the instances of a quotient apply. -/
abbrev quotientMaximalIdealPowerTorsion :=
  M ⧸ (maximalIdealPowerTorsion M : Submodule A M)

/-! ### The exact sequence of `Ext` -/

/-- The short complex `M[𝔪^∞] → M → M/M[𝔪^∞]`. -/
def torsionShortComplex : ShortComplex (ModuleCat.{max v u} A) :=
  ModuleCat.shortComplexOfCompEqZero (maximalIdealPowerTorsion (A := A) M).subtype
    (maximalIdealPowerTorsion (A := A) M).mkQ (by ext x; simp)

/-- The sequence `0 → M[𝔪^∞] → M → M/M[𝔪^∞] → 0` is exact. -/
lemma torsionShortComplex_shortExact : (torsionShortComplex (A := A) M).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    (LinearMap.exact_subtype_mkQ (maximalIdealPowerTorsion (A := A) M))
    (maximalIdealPowerTorsion (A := A) M).injective_subtype (Submodule.mkQ_surjective _)

variable (ω : DerivedCategory (ModuleCat.{max v u} A))

/-- The map `Extⁱ(M/M[𝔪^∞], ω) → Extⁱ(M, ω)`. -/
def extComparison (i : ℤ) :
    DerivedCategory.Ext ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
        (ModuleCat.of A (quotientMaximalIdealPowerTorsion (A := A) M))) ω i →+
      DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj (ModuleCat.of A M)) ω i :=
  extPrecomp (maximalIdealPowerTorsion (A := A) M).mkQ ω i

/-- The restriction `Extⁱ(M, ω) → Extⁱ(M[𝔪^∞], ω)`. -/
def extRestriction (i : ℤ) :
    DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj (ModuleCat.of A M)) ω i →+
      DerivedCategory.Ext ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
        (ModuleCat.of A (maximalIdealPowerTorsion (A := A) M))) ω i :=
  extPrecomp (maximalIdealPowerTorsion (A := A) M).subtype ω i

/-- The connecting map `Ext⁰(M[𝔪^∞], ω) → Ext¹(M/M[𝔪^∞], ω)`. -/
def extBoundary :
    DerivedCategory.Ext ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
        (ModuleCat.of A (maximalIdealPowerTorsion (A := A) M))) ω 0 →+
      DerivedCategory.Ext ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
        (ModuleCat.of A (quotientMaximalIdealPowerTorsion (A := A) M))) ω 1 where
  toFun x := ShiftedHom.comp
    (ShortComplex.ShortExact.singleδ (torsionShortComplex_shortExact M)) x (zero_add 1)
  map_zero' := ShiftedHom.comp_zero _ _ _
  map_add' x y := ShiftedHom.comp_add _ x y _

/-- `extComparison M ω i` is the composition with the quotient map `M → M/M[𝔪^∞]`. -/
lemma extComparison_apply (i : ℤ)
    (x : (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
          (ModuleCat.of A (quotientMaximalIdealPowerTorsion (A := A) M)) ⟶
        (shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) i).obj ω) :
    extComparison (A := A) M ω i x =
      (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map
        (ModuleCat.ofHom (Submodule.mkQ (maximalIdealPowerTorsion (A := A) M))) ≫ x :=
  extPrecomp_apply _ ω i x

/-- `extRestriction M ω i` is the composition with the inclusion `M[𝔪^∞] → M`. -/
lemma extRestriction_apply (i : ℤ)
    (x : (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
          (ModuleCat.of A M) ⟶
        (shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) i).obj ω) :
    extRestriction (A := A) M ω i x =
      (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map
        (ModuleCat.ofHom (Submodule.subtype (maximalIdealPowerTorsion (A := A) M))) ≫ x :=
  extPrecomp_apply _ ω i x

/-- `extBoundary M ω` is the composition with the connecting morphism `M/M[𝔪^∞] ⟶ M[𝔪^∞]⟦1⟧`,
followed by the isomorphism of the shift by `1` with the shift by `0 + 1`. -/
lemma extBoundary_apply
    (x : (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
          (ModuleCat.of A (maximalIdealPowerTorsion (A := A) M)) ⟶
        (shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) (0 : ℤ)).obj ω) :
    extBoundary (A := A) M ω x =
      (torsionShortComplex_shortExact (A := A) M).singleδ ≫
        (shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) (1 : ℤ)).map x ≫
          (shiftFunctorAdd' (DerivedCategory (ModuleCat.{max v u} A)) 0 1 1
            (zero_add 1)).inv.app ω :=
  rfl

/-- The sequence `Extⁱ(M/M[𝔪^∞], ω) → Extⁱ(M, ω) → Extⁱ(M[𝔪^∞], ω)` is exact. -/
lemma exact_extComparison_extRestriction (i : ℤ) :
    Function.Exact (extComparison (A := A) M ω i) (extRestriction (A := A) M ω i) := by
  have hT := (torsionShortComplex_shortExact (A := A) M).singleTriangle_distinguished
  refine fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT x
      ((extRestriction_apply M ω i x).symm.trans hx)
    exact ⟨g, (extComparison_apply M ω i g).trans hg.symm⟩
  · rintro ⟨z, rfl⟩
    refine (extRestriction_apply M ω i _).trans ?_
    rw [extComparison_apply]
    exact (comp_distTriang_mor_zero₁₂_assoc _ hT z).trans Limits.zero_comp

/-- Let `X → Y → Z → X⟦1⟧` be a distinguished triangle. A morphism `f : X ⟶ W` such that the
composite `Z ⟶ X⟦1⟧ ⟶ W⟦1⟧` vanishes extends to `Y`. -/
private lemma exists_mor₁_comp_eq {C : Type*} [Category* C] [Preadditive C] [Limits.HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {T : Triangle C}
    (hT : T ∈ distTriang C) {W : C} (f : T.obj₁ ⟶ W) (hf : T.mor₃ ≫ f⟦(1 : ℤ)⟧' = 0) :
    ∃ g : T.obj₂ ⟶ W, T.mor₁ ≫ g = f := by
  obtain ⟨g', hg⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) _ hf
  obtain ⟨g, rfl⟩ : ∃ g : T.obj₂ ⟶ W, g⟦(1 : ℤ)⟧' = g' := (shiftFunctor C (1 : ℤ)).map_surjective g'
  exact ⟨-g, (shiftFunctor C (1 : ℤ)).map_injective (by
    rw [Functor.map_comp, Functor.map_neg, Preadditive.comp_neg, ← Preadditive.neg_comp]
    exact hg.symm)⟩

/-- Let `X → Y → Z → X⟦1⟧` be a distinguished triangle. The composite `Z ⟶ X⟦1⟧ ⟶ W⟦1⟧` vanishes
for every morphism `X ⟶ W` that factors through `Y`. -/
private lemma mor₃_comp_map_mor₁_comp {C : Type*} [Category* C] [Preadditive C]
    [Limits.HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] {T : Triangle C} (hT : T ∈ distTriang C) {W W' : C} (g : T.obj₂ ⟶ W)
    (h : W⟦(1 : ℤ)⟧ ⟶ W') : T.mor₃ ≫ (T.mor₁ ≫ g)⟦(1 : ℤ)⟧' ≫ h = 0 := by
  rw [Functor.map_comp, Category.assoc, comp_distTriang_mor_zero₃₁_assoc _ hT, Limits.zero_comp]

/-- The sequence `Ext⁰(M, ω) → Ext⁰(M[𝔪^∞], ω) → Ext¹(M/M[𝔪^∞], ω)` is exact. -/
lemma exact_extRestriction_extBoundary :
    Function.Exact (extRestriction (A := A) M ω 0) (extBoundary (A := A) M ω) := by
  have hT := (torsionShortComplex_shortExact (A := A) M).singleTriangle_distinguished
  refine fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · rw [extBoundary_apply, ← Category.assoc] at hx
    obtain ⟨g, hg⟩ := exists_mor₁_comp_eq hT x
      ((cancel_mono _).mp (hx.trans Limits.zero_comp.symm))
    exact ⟨g, (extRestriction_apply M ω 0 g).trans hg⟩
  · rintro ⟨y, rfl⟩
    rw [extRestriction_apply, extBoundary_apply]
    exact mor₃_comp_map_mor₁_comp hT _ _

end Torsion

/-! ### The torsion and the quotient of a finite module -/

section Algebra

variable (A : Type u) (M : Type (max v u)) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
  [AddCommGroup M] [Module A M]

/-- The support of `M[𝔪^∞]` consists of the maximal ideal at most. -/
private lemma support_maximalIdealPowerTorsion_subset :
    Module.support A (maximalIdealPowerTorsion (A := A) M) ⊆
      PrimeSpectrum.zeroLocus (maximalIdeal A : Set A) :=
  (Module.isIPowerTorsion_iff_support_subset A _ (maximalIdeal A) (IsNoetherian.noetherian _)).mp
    (IPowerTorsion.primaryComponent_isIPowerTorsion (maximalIdeal A))

/-- The module `M[𝔪^∞]` has finite length. -/
lemma isFiniteLength_maximalIdealPowerTorsion [Module.Finite A M] :
    IsFiniteLength A (maximalIdealPowerTorsion (A := A) M) := by
  obtain ⟨n, hn⟩ := (exists_pow_smul_top_eq_bot_iff_support_subset (maximalIdeal A)).mpr
    (support_maximalIdealPowerTorsion_subset A M)
  exact Module.length_ne_top_iff.mp
    (length_lt_top_of_pow_smul_eq_bot (maximalIdeal A) (IsNoetherian.noetherian _) n hn).ne

/-- The module `M/M[𝔪^∞]` has positive depth. -/
lemma depth_quotientMaximalIdealPowerTorsion_pos [Module.Finite A M] :
    0 < Module.depth A (maximalIdeal A) (quotientMaximalIdealPowerTorsion (A := A) M) := by
  refine zero_lt_one.trans_le ((Module.one_le_depth_iff_exists_isSMulRegular _).mpr
    ((Ideal.exists_mem_isSMulRegular_iff_forall_associatedPrimes_not_le _ _
      (associatedPrimes.finite A _)).mpr fun q hq hle ↦ hq.isPrime.ne_top ?_))
  obtain ⟨-, x, rfl⟩ := Submodule.isAssociatedPrime_iff.mp hq
  have hx : x ∈ Submodule.torsionBySet A (quotientMaximalIdealPowerTorsion (A := A) M)
      (maximalIdeal A : Set A) :=
    (Submodule.mem_torsionBySet_iff _ _).mpr fun a ↦ by
      simpa using Submodule.mem_colon_singleton.mp (hle a.2)
  rw [Ideal.torsionBySet_quotient_primaryComponent_eq_bot _ (IsNoetherian.noetherian _),
    Submodule.mem_bot] at hx
  exact eq_top_iff.mpr fun a _ ↦ Submodule.mem_colon_singleton.mpr (by simp [hx])

/-- The support of `M[𝔪^∞]` has dimension at most zero. -/
private lemma supportDim_maximalIdealPowerTorsion_le_zero :
    Module.supportDim A (maximalIdealPowerTorsion (A := A) M) ≤ 0 :=
  have : Subsingleton (Module.support A (maximalIdealPowerTorsion (A := A) M)) :=
    Set.subsingleton_coe _ |>.mpr <| Set.Subsingleton.anti (by
      rw [PrimeSpectrum.zeroLocus_eq_singleton]; exact Set.subsingleton_singleton)
      (support_maximalIdealPowerTorsion_subset A M)
  Order.krullDim_nonpos_of_subsingleton

/-- If the support of `M` has positive dimension, the support of `M/M[𝔪^∞]` has the same
dimension. -/
lemma supportDim_quotientMaximalIdealPowerTorsion (hdim : 0 < Module.supportDim A M) :
    Module.supportDim A (quotientMaximalIdealPowerTorsion (A := A) M) = Module.supportDim A M := by
  have h := Module.supportDim_of_exact
    (LinearMap.exact_subtype_mkQ (maximalIdealPowerTorsion (A := A) M))
    (maximalIdealPowerTorsion (A := A) M).injective_subtype (Submodule.mkQ_surjective _)
  obtain h' | h' := max_choice (Module.supportDim A (maximalIdealPowerTorsion (A := A) M))
    (Module.supportDim A (quotientMaximalIdealPowerTorsion (A := A) M))
  · exact absurd (h.trans h') ((supportDim_maximalIdealPowerTorsion_le_zero A M).trans_lt hdim).ne'
  · exact (h.trans h').symm

end Algebra

/-! ### The exact sequence with Matlis duality -/

/-- The sequence `Ext⁰(M/M[𝔪^∞], ω) → Ext⁰(M, ω) → Hom_A(M[𝔪^∞], E)` is exact. -/
lemma exact_extComparison_matlisRestriction
    (A : Type u) (M E : Type (max v u))
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (ω : DerivedCategory (ModuleCat.{max v u} A))
    [AddCommGroup E] [Module A E]
    (c : NaturalMatlisExtComparison A ω E) :
    let e := c.equiv (maximalIdealPowerTorsion (A := A) M)
      (isFiniteLength_maximalIdealPowerTorsion A M)
    Function.Exact (extComparison (A := A) M ω 0)
      (e.toAddMonoidHom.comp (extRestriction M ω 0)) := by
  intro e y
  exact e.map_eq_zero_iff.trans (exact_extComparison_extRestriction M ω 0 y)

/-- The sequence `Ext⁰(M, ω) → Hom_A(M[𝔪^∞], E) → Ext¹(M/M[𝔪^∞], ω)` is exact. -/
lemma exact_matlisRestriction_boundary
    (A : Type u) (M E : Type (max v u))
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (ω : DerivedCategory (ModuleCat.{max v u} A))
    [AddCommGroup E] [Module A E]
    (c : NaturalMatlisExtComparison A ω E) :
    let e := c.equiv (maximalIdealPowerTorsion (A := A) M)
      (isFiniteLength_maximalIdealPowerTorsion A M)
    Function.Exact (e.toAddMonoidHom.comp (extRestriction M ω 0))
      ((extBoundary M ω).comp e.symm.toAddMonoidHom) := by
  intro e b
  refine Iff.trans (exact_extRestriction_extBoundary M ω (e.symm b)) ?_
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by simp [ha]⟩, fun ⟨a, ha⟩ ↦ ⟨a, by simp [← ha]⟩⟩

end Dualizing

end
