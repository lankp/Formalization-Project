/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Smooth/CotangentQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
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
public import Mathlib.RingTheory.Radical.NatInt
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
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.Descent.QuasiCoherent.Effective
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.Smooth.TildeTransport
public import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Quasi-coherence of the pullback of the sheaf of relative differentials

Let `f : X ⟶ S` be a morphism of schemes and let `a : T ⟶ X` be a morphism from an affine scheme
into an affine open of `X` which lies over an affine open of `S`. Then `a^*Ω_{X/S}` is a
quasi-coherent module on `T`.

## Main definitions

* `DCAG.Modules.pushforwardIsoPullbackInv`: the pushforward of modules along an isomorphism of
  schemes is the pullback along its inverse.

## Main results

* `DCAG.Modules.isQuasicoherent_specModules`: the module on an affine scheme given by a module over
  its global sections is quasi-coherent.
* `DCAG.Modules.isQuasicoherent_of_splitMono`: a direct summand of a quasi-coherent module on an
  affine scheme is quasi-coherent.
* `DCAG.Smooth.isQuasicoherent_pullbackCotangentSheaf`
* `DCAG.Smooth.isQuasicoherent_pullbackCotangentSheaf_opens`: the restriction of `Ω_{X/S}` to an
  affine open over an affine open of `S` is quasi-coherent.

## References

* [Stacks Project, Lemma 17.10.4 (Tag 01BG)](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Lemma 26.7.6 (Tag 01IC)](https://stacks.math.columbia.edu/tag/01IC)
* [Stacks Project, Section 29.33 (Tag 01UM)](https://stacks.math.columbia.edu/tag/01UM)
* [Stacks Project, Lemma 37.11.7 (Tag 02H6)](https://stacks.math.columbia.edu/tag/02H6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct
open DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.Modules

/-! ### Pushforward along an isomorphism -/

/-- For an isomorphism `w : Y ≅ Z` of schemes the functors `pullback w.hom` and `pullback w.inv` on
sheaves of modules are mutually inverse equivalences, so `pullback w.inv` is a right adjoint of
`pullback w.hom`; uniqueness of right adjoints identifies it with `pushforward w.hom`. -/
noncomputable def pushforwardIsoPullbackInv {Y Z : Scheme.{u}} (w : Y ≅ Z) :
    Scheme.Modules.pushforward w.hom ≅ Scheme.Modules.pullback w.inv :=
  Adjunction.rightAdjointUniq (Scheme.Modules.pullbackPushforwardAdjunction w.hom)
    (CategoryTheory.Equivalence.mk (Scheme.Modules.pullback w.hom)
      (Scheme.Modules.pullback w.inv)
      (Scheme.Modules.pullbackComp w.inv w.hom ≪≫
        Scheme.Modules.pullbackCongr w.inv_hom_id ≪≫ Scheme.Modules.pullbackId Z).symm
      (Scheme.Modules.pullbackComp w.hom w.inv ≪≫
        Scheme.Modules.pullbackCongr w.hom_inv_id ≪≫
          Scheme.Modules.pullbackId Y)).toAdjunction

/-- By definition `DCAG.Modules.specModules M` is `M^~` pushed forward along `T.isoSpec.inv`, and
`M^~` is quasi-coherent. -/
instance isQuasicoherent_specModules {T : Scheme.{u}} [IsAffine T] (M : ModuleCat.{u} Γ(T, ⊤)) :
    (specModules M).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffinePushforward.isQuasicoherent_pushforward_of_isIso T.isoSpec.symm
    (tilde M)

/-! ### Split subobjects -/

/-- A direct summand of a quasi-coherent module on a scheme is quasi-coherent. -/
theorem isQuasicoherent_of_splitMono {T : Scheme.{u}} {M N : T.Modules}
    [N.IsQuasicoherent] (φ : M ⟶ N) (χ : N ⟶ M) (h : φ ≫ χ = 𝟙 M) : M.IsQuasicoherent := by
  have hp : (𝟙 N - χ ≫ φ) ≫ χ = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, h, Category.comp_id, sub_self]
  have hπ : χ ≫ φ ≫ cokernel.π (𝟙 N - χ ≫ φ) = cokernel.π (𝟙 N - χ ≫ φ) := by
    have hc := cokernel.condition (𝟙 N - χ ≫ φ)
    rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero, Category.assoc] at hc
    exact hc.symm
  have h1 : cokernel.desc _ χ hp ≫ (φ ≫ cokernel.π (𝟙 N - χ ≫ φ))
      = 𝟙 (cokernel (𝟙 N - χ ≫ φ)) :=
    (cancel_epi (cokernel.π (𝟙 N - χ ≫ φ))).mp (by
      simp only [Category.comp_id, cokernel.π_desc_assoc, hπ])
  have h2 : (φ ≫ cokernel.π (𝟙 N - χ ≫ φ)) ≫ cokernel.desc _ χ hp = 𝟙 M := by
    simp only [Category.assoc, cokernel.π_desc, h]
  exact DCAG.Descent.isQuasicoherent_of_iso
    ⟨cokernel.desc _ χ hp, φ ≫ cokernel.π _, h1, h2⟩
    (DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel _)

end DCAG.Modules

namespace DCAG.Smooth

open DCAG.Modules

variable {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ X) {V : S.Opens} {W : X.Opens}

/-- Let `f : X ⟶ S` be a morphism of schemes, let `V` be an affine open of `S` and `W` an affine
open of `X` with `W ≤ f ⁻¹ᵁ V`, and let `a : T ⟶ X` be a morphism from an affine scheme `T` mapping
into `W`. Then the pullback `a^*Ω_{X/S}` of the sheaf of relative differentials is a quasi-coherent
sheaf of modules on `T`. -/
theorem isQuasicoherent_pullbackCotangentSheaf [IsAffine T] (hV : IsAffineOpen V)
    (hW : IsAffineOpen W) (hWV : W ≤ f ⁻¹ᵁ V) (hUW : (⊤ : T.Opens) ≤ a ⁻¹ᵁ W) :
    (pullbackCotangentSheaf f a).IsQuasicoherent := by
  let := algebraAppLE f hWV
  let := algebraAppLE a hUW
  let Mod : ModuleCat.{u} Γ(T, ⊤) :=
    ModuleCat.of Γ(T, ⊤) (Γ(T, ⊤) ⊗[Γ(X, W)] Ω[Γ(X, W)⁄Γ(S, V)])
  let N : T.Modules := specModules Mod
  let e : Mod ≃ₗ[Γ(T, ⊤)] Γ(N, (⊤ : T.Opens)) := specModulesEquiv Mod
  let := moduleAppLE a N hUW
  let := moduleAppLEBase f a N hWV hUW
  let := isScalarTowerAppLE a N hUW
  let := isScalarTowerAppLEBase f a N hWV hUW
  -- the `Γ(S, V)`-derivation `b ↦ e (1 ⊗ d b)` of `Γ(X, W)` with values in `Γ(N, ⊤)`
  let L : Ω[Γ(X, W)⁄Γ(S, V)] →ₗ[Γ(X, W)] Γ(N, (⊤ : T.Opens)) :=
    (e.toLinearMap.restrictScalars Γ(X, W)) ∘ₗ
      (TensorProduct.mk Γ(X, W) Γ(T, ⊤) Ω[Γ(X, W)⁄Γ(S, V)] 1)
  let δ : Derivation Γ(S, V) Γ(X, W) Γ(N, (⊤ : T.Opens)) :=
    L.compDer (KaehlerDifferential.D Γ(S, V) Γ(X, W))
  have hδ : ∀ b, δ b = e (1 ⊗ₜ KaehlerDifferential.D Γ(S, V) Γ(X, W) b) := fun _ ↦ rfl
  obtain ⟨φ, hφ, -⟩ := existsUnique_hom_pullbackCotangentSheaf f a N hWV hW hUW δ hV
  -- the morphism adjoint to the comparison map is a retraction of `φ`
  let χ : N ⟶ pullbackCotangentSheaf f a :=
    specModulesLift Mod (pullbackCotangentSheaf f a) (cotangentComparison f a W hWV hUW)
  have hχ := specModulesLift_app_top Mod (pullbackCotangentSheaf f a)
    (cotangentComparison f a W hWV hUW)
  have hsection : φ ≫ χ = 𝟙 _ := by
    refine pullbackCotangentSheaf_hom_ext f a _ hW hUW fun b ↦ ?_
    change (χ.app ⊤).hom ((φ.app ⊤).hom (pullbackD f a W hUW b)) = _
    rw [hφ b, hδ b, hχ (1 ⊗ₜ KaehlerDifferential.D Γ(S, V) Γ(X, W) b),
      cotangentComparison_one_tmul_D, Scheme.Modules.Hom.id_app]
    exact rfl
  exact isQuasicoherent_of_splitMono φ χ hsection

/-- The special case `T = W` and `a = W.ι` of `DCAG.Smooth.isQuasicoherent_pullbackCotangentSheaf`:
for `W` an affine open of `X` contained in the preimage of an affine open `V` of `S`, the pullback
of `Ω_{X/S}` along the inclusion of `W` is a quasi-coherent sheaf of modules on `W`. -/
theorem isQuasicoherent_pullbackCotangentSheaf_opens (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hWV : W ≤ f ⁻¹ᵁ V) : (pullbackCotangentSheaf f W.ι).IsQuasicoherent :=
  have : IsAffine (W : Scheme.{u}) := hW
  isQuasicoherent_pullbackCotangentSheaf f W.ι hV hW hWV (by simp)

/-- The restriction of the sheaf of relative differentials to an affine open of `X` over an affine
open of `S` is quasi-coherent. -/
theorem isQuasicoherent_restrict_cotangentSheaf (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hWV : W ≤ f ⁻¹ᵁ V) : ((cotangentSheaf f).restrict W.ι).IsQuasicoherent :=
  DCAG.Descent.isQuasicoherent_of_iso
    (((Scheme.Modules.restrictFunctorIsoPullback W.ι).app (cotangentSheaf f))).symm
    (isQuasicoherent_pullbackCotangentSheaf_opens f hV hW hWV)

end DCAG.Smooth
