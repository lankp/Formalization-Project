/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/ModuleSheaf/Comparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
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
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.Module.Localization.Exactness
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStructureSheaf

/-!
# The map of associated sheaves of a semilinear map of graded modules

Let `φ : 𝒜 → ℬ` be a graded ring map with `ℬ₊ ≤ 𝒜₊.map φ`, `r : Proj ℬ ⟶ Proj 𝒜` the induced
morphism and `f : M → N` a `φ`-semilinear map of graded modules.  Then `f` induces `M~ ⟶ r_*N~`,
which sends `m / s` to `f m / φ s`.

## Main definitions

* `DCAG.ProjModuleComparison.fibreMap`: the map of localizations at a point.
* `DCAG.ProjModuleComparison.sectionsMap`: the map of sections.
* `DCAG.ProjModuleComparison.pushforwardModuleMap`: the morphism `M~ ⟶ r_*N~`.

## References

* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u

attribute [local instance_reducible] ProjectiveSpectrum.top

namespace DCAG.ProjModuleComparison

/-- The natural numbers act on `ℤ` by translation. -/
local instance instVAddNatIntModule : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

variable {A B : Type u} {M N : Type u} {σ τ μ ν : Type u}
  [CommRing A] [CommRing B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike μ M] [AddSubgroupClass μ M] [SetLike ν N] [AddSubgroupClass ν N]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  {ℳ : ℤ → μ} {𝒩 : ℤ → ν} [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩]
  [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul ℬ 𝒩]
  (φ : 𝒜 →+*ᵍ ℬ) (hφ : ℬ₊ ≤ 𝒜₊.map φ)
  (f : M →ₛₗ[φ.toRingHom] N) (hf : ∀ (i : ℤ) {m : M}, m ∈ ℳ i → f m ∈ 𝒩 i)

/-- An element `s` of `A` does not vanish at the image of `y` if and only if `φ s` does not vanish
at `y`. -/
theorem notMemComapFun_iff (y : ProjectiveSpectrum ℬ) (s : A) :
    s ∉ (ProjectiveSpectrum.comapFun φ hφ y).asHomogeneousIdeal ↔
      φ s ∉ y.asHomogeneousIdeal :=
  Iff.rfl

/-- The prime ideal of the image of `y` is the inverse image of that of `y`. -/
theorem comapFun_toIdeal (y : ProjectiveSpectrum ℬ) :
    (ProjectiveSpectrum.comapFun φ hφ y).asHomogeneousIdeal.toIdeal =
      y.asHomogeneousIdeal.toIdeal.comap φ.toRingHom := rfl

/-- The map `φ` on the denominators at the image of `y`. -/
def denomMap (y : ProjectiveSpectrum ℬ) :
    (ProjectiveSpectrum.comapFun φ hφ y).asHomogeneousIdeal.toIdeal.primeCompl →*
      y.asHomogeneousIdeal.toIdeal.primeCompl where
  toFun s := ⟨φ s, (notMemComapFun_iff φ hφ y s).mp s.2⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' _ _ := Subtype.ext (map_mul φ _ _)

/-- The map `denomMap φ hφ y` is `φ`. -/
@[simp] theorem coe_denomMap (y : ProjectiveSpectrum ℬ)
    (s : (ProjectiveSpectrum.comapFun φ hφ y).asHomogeneousIdeal.toIdeal.primeCompl) :
    (denomMap φ hφ y s : B) = φ s := rfl

/-- The map `m / s ↦ f m / φ s` from the localization of `M` at the image of `y` to that of `N` at
`y`. -/
def fibreMap (y : ProjectiveSpectrum ℬ)
    (z : ModuleFiber (M := M) 𝒜 (ProjectiveSpectrum.comapFun φ hφ y)) :
    ModuleFiber (M := N) ℬ y :=
  LocalizedModule.liftOn z (fun p ↦ LocalizedModule.mk (f p.1) (denomMap φ hφ y p.2)) (by
    rintro ⟨m, s⟩ ⟨m', s'⟩ ⟨u, hu⟩
    refine LocalizedModule.mk_eq.mpr ⟨denomMap φ hφ y u, ?_⟩
    simpa only [Submonoid.smul_def, coe_denomMap, map_smulₛₗ,
      GradedRingHom.coe_toRingHom] using congrArg f hu)

/-- The map `fibreMap φ hφ f y` sends `m / s` to `f m / φ s`. -/
@[simp] theorem fibreMap_mk (y : ProjectiveSpectrum ℬ) (m : M)
    (s : (ProjectiveSpectrum.comapFun φ hφ y).asHomogeneousIdeal.toIdeal.primeCompl) :
    fibreMap φ hφ f y (LocalizedModule.mk m s) =
      LocalizedModule.mk (f m) (denomMap φ hφ y s) :=
  LocalizedModule.liftOn_mk _ m s

/-- The map `fibreMap φ hφ f y` is additive. -/
theorem fibreMap_add (y : ProjectiveSpectrum ℬ)
    (z z' : ModuleFiber (M := M) 𝒜 (ProjectiveSpectrum.comapFun φ hφ y)) :
    fibreMap φ hφ f y (z + z') = fibreMap φ hφ f y z + fibreMap φ hφ f y z' := by
  induction z, z' using LocalizedModule.induction_on₂ with
  | h m m' s s' =>
    rw [LocalizedModule.mk_add_mk, fibreMap_mk, fibreMap_mk, fibreMap_mk,
      LocalizedModule.mk_add_mk]
    refine congrArg₂ LocalizedModule.mk ?_ (map_mul (denomMap φ hφ y) s s')
    simp only [Submonoid.smul_def, coe_denomMap, map_add, map_smulₛₗ,
      GradedRingHom.coe_toRingHom]

/-- The map `fibreMap φ hφ f y` is semilinear over the map of local rings. -/
theorem fibreMap_smul (y : ProjectiveSpectrum ℬ)
    (u : Localization
      (ProjectiveSpectrum.comapFun φ hφ y).asHomogeneousIdeal.toIdeal.primeCompl)
    (z : ModuleFiber (M := M) 𝒜 (ProjectiveSpectrum.comapFun φ hφ y)) :
    fibreMap φ hφ f y (u • z) =
      Localization.localRingHom
        (ProjectiveSpectrum.comapFun φ hφ y).asHomogeneousIdeal.toIdeal
        y.asHomogeneousIdeal.toIdeal φ.toRingHom (comapFun_toIdeal φ hφ y) u •
          fibreMap φ hφ f y z := by
  induction u using Localization.induction_on with
  | H p =>
    induction z using LocalizedModule.induction_on with
    | h m s =>
      rw [Localization.localRingHom_mk, LocalizedModule.mk_smul_mk, fibreMap_mk,
        fibreMap_mk, LocalizedModule.mk_smul_mk]
      refine congrArg₂ LocalizedModule.mk ?_ (Subtype.ext ?_)
      · simp only [map_smulₛₗ, GradedRingHom.coe_toRingHom]
      · simp only [Submonoid.coe_mul, coe_denomMap, map_mul,
          GradedRingHom.coe_toRingHom]

/-- The map `fibreMap φ hφ f y` is semilinear over the map of structure sheaves, for the action of
sections `c` of `𝒪` over `U`. -/
theorem fibreMap_val_smul (U : Opens (ProjectiveSpectrum.top 𝒜))
    (c : (ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj.obj (op U))
    (y : U.comap (ProjectiveSpectrum.comap φ hφ))
    (z : ModuleFiber (M := M) 𝒜 (ProjectiveSpectrum.comapFun φ hφ y.1)) :
    fibreMap φ hφ f y.1 (HomogeneousLocalization.val
        (c.1 (⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩ : U)) • z) =
      HomogeneousLocalization.val
        (HomogeneousLocalization.localRingHom φ
          (ProjectiveSpectrum.comapFun φ hφ y.1).asHomogeneousIdeal.toIdeal
          y.1.asHomogeneousIdeal.toIdeal rfl
          (c.1 (⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩ : U))) • fibreMap φ hφ f y.1 z := by
  rw [fibreMap_smul]
  exact congrArg (· • fibreMap φ hφ f y.1 z) (HomogeneousLocalization.val_localRingHom
    (c.1 (⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩ : U))).symm

/-- The map induced by `f` on families of elements of the localizations, from an open of `Proj 𝒜` to
an open of `Proj ℬ` that maps into it. -/
def sectionFun (U : Opens (ProjectiveSpectrum.top 𝒜)) (V : Opens (ProjectiveSpectrum.top ℬ))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap φ hφ ⁻¹' U.1)
    (a : ∀ x : U, ModuleFiber (M := M) 𝒜 x.1) (y : V) : ModuleFiber (M := N) ℬ y.1 :=
  fibreMap φ hφ f y.1 (a ⟨ProjectiveSpectrum.comapFun φ hφ y.1, hUV y.2⟩)

omit [SetLike.GradedSMul 𝒜 ℳ] [SetLike.GradedSMul ℬ 𝒩] [AddSubgroupClass μ M] [AddSubgroupClass ν N]
  [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] in
include hf in
/-- The map `sectionFun` preserves the families that are locally fractions of elements of equal
degree. -/
theorem locallyModuleFraction_sectionFun (U : Opens (ProjectiveSpectrum.top 𝒜))
    (V : Opens (ProjectiveSpectrum.top ℬ))
    (hUV : V.1 ⊆ ProjectiveSpectrum.comap φ hφ ⁻¹' U.1)
    (a : ∀ x : U, ModuleFiber (M := M) 𝒜 x.1)
    (ha : (locallyModuleFraction 𝒜 ℳ).pred a) :
    (locallyModuleFraction ℬ 𝒩).pred (sectionFun φ hφ f U V hUV a) := by
  rintro ⟨p, hpV⟩
  obtain ⟨W, hmemW, iWU, k, m, s, hm, hs, hns, hfrac⟩ :=
    ha ⟨ProjectiveSpectrum.comapFun φ hφ p, hUV hpV⟩
  exact ⟨W.comap (ProjectiveSpectrum.comap φ hφ) ⊓ V, ⟨hmemW, hpV⟩, Opens.infLERight _ _,
    k, f m, φ s, hf _ hm, φ.map_mem hs,
    fun y ↦ (notMemComapFun_iff φ hφ y.1 s).mp (hns ⟨_, y.2.1⟩),
    fun y ↦ (congrArg (fibreMap φ hφ f y.1) (hfrac ⟨_, y.2.1⟩)).trans
      (fibreMap_mk φ hφ f y.1 m ⟨s, hns ⟨_, y.2.1⟩⟩)⟩

include hf in
/-- The map from the sections of `M~` over `U` to those of `N~` over the inverse image of `U`. -/
def sectionsMap (U : Opens (ProjectiveSpectrum.top 𝒜)) :
    moduleSections 𝒜 ℳ U →
      moduleSections ℬ 𝒩 (U.comap (ProjectiveSpectrum.comap φ hφ)) :=
  fun a ↦ ⟨sectionFun φ hφ f U _ Set.Subset.rfl a.1,
    locallyModuleFraction_sectionFun φ hφ f hf U _ Set.Subset.rfl a.1 a.2⟩

omit [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] in
/-- The value of `sectionsMap φ hφ f hf U a` at `y` is the image of the value of `a` at the image of
`y`. -/
@[simp] theorem sectionsMap_apply (U : Opens (ProjectiveSpectrum.top 𝒜))
    (a : moduleSections 𝒜 ℳ U) (y : U.comap (ProjectiveSpectrum.comap φ hφ)) :
    (sectionsMap φ hφ f hf U a).1 y = fibreMap φ hφ f y.1 (a.1 ⟨_, y.2⟩) := rfl

include hf in
/-- The morphism `M~ ⟶ r_*N~`, for `r = AlgebraicGeometry.Proj.map φ`. -/
def pushforwardModuleMap :
    associatedModuleSheaf 𝒜 ℳ ⟶
      (AlgebraicGeometry.Scheme.Modules.pushforward
        (AlgebraicGeometry.Proj.map φ hφ)).obj (associatedModuleSheaf ℬ 𝒩) := by
  letI : ∀ U, Module
      (((ProjectiveSpectrum.Proj.structureSheaf 𝒜).obj ⋙
        forget₂ CommRingCat.{u} RingCat.{u}).obj U)
      ((modulePresheaf 𝒜 ℳ).obj U) :=
    fun U ↦ modulePresheafModule 𝒜 ℳ U
  letI : ∀ U, Module
      (((ProjectiveSpectrum.Proj.structureSheaf ℬ).obj ⋙
        forget₂ CommRingCat.{u} RingCat.{u}).obj U)
      ((modulePresheaf ℬ 𝒩).obj U) :=
    fun U ↦ modulePresheafModule ℬ 𝒩 U
  exact
    { val :=
        { app := fun U ↦ ConcreteCategory.ofHom
            { toFun := sectionsMap φ hφ f hf U.unop
              map_add' := fun a b ↦ Subtype.ext (funext fun y ↦
                fibreMap_add φ hφ f y.1
                  (a.1 ⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩)
                  (b.1 ⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩))
              map_smul' := fun c a ↦ Subtype.ext (funext fun y ↦
                fibreMap_val_smul φ hφ f U.unop c y
                  (a.1 ⟨ProjectiveSpectrum.comapFun φ hφ y.1, y.2⟩)) }
          naturality := fun _ ↦ rfl } }

end DCAG.ProjModuleComparison
