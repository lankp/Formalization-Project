/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CohomologyAffineFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineBaseChangePushforwardTensor
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerCohomologyReesFinite
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.AbsolutelyQuasiSeparatedAffine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.LimitPreservingOfFinitePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeLimitApproximation
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeLinear
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated

/-!
# Flat base change of cohomology over an affine base

Let `q : W ⟶ V` be a flat morphism of affine schemes, `A = Γ(V)`, `R = Γ(W)`, `X` quasi-compact and
quasi-separated over `V`, `X' = W ×_V X` and `ℱ'` the inverse image of a quasi-coherent module `ℱ`
on `X`. Then `R ⊗_A H^i(X, ℱ) ≅ H^i(X', ℱ')`, by the isomorphism
`BaseChangeDiagram.affineCohomologyBaseChangeIso` for the charts `V` and `W`.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

universe v w u

namespace AlgebraicGeometry.Space

attribute [local instance] hasInjectiveResolutions_modules

/-- Let `M` be an `A`-module by `φ : A ⟶ G` and `N` an `R`-module by `ψ : R ⟶ G'`.  An additive
isomorphism `M ⊗_A R ≅ N` that commutes with the multiplication by `R` is an isomorphism
`R ⊗_A M ≅ N` of `R`-modules. -/
private def tensorEquivOfAddEquiv {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {G G' : Type v} [Ring G] [Ring G'] (φ : A →+* G) (ψ : R →+* G') (M : ModuleCat.{w} G)
    (N : ModuleCat.{w} G') (g : ((ModuleCat.restrictScalars φ).obj M) ⊗[A] R ≃+ N)
    (hg : ∀ (r s : R) (x : (ModuleCat.restrictScalars φ).obj M),
      g (x ⊗ₜ[A] (r * s)) = ψ r • g (x ⊗ₜ[A] s)) :
    R ⊗[A] (ModuleCat.restrictScalars φ).obj M ≃ₗ[R] (ModuleCat.restrictScalars ψ).obj N :=
  AddEquiv.toLinearEquiv ((TensorProduct.comm A R
    ((ModuleCat.restrictScalars φ).obj M)).toAddEquiv.trans g) fun r z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
      | tmul s x => exact hg r s x

/-- An isomorphism `R ⊗_A M ≅ N` of `R`-modules for equal homomorphisms of rings. -/
private def tensorEquivCongr {A R : Type u} [CommRing A] [CommRing R] {G G' : Type v} [Ring G]
    [Ring G'] {f f' : A →+* R} (hf : f' = f) {φ φ' : A →+* G} (hφ : φ' = φ) {ψ ψ' : R →+* G'}
    (hψ : ψ' = ψ) (M : ModuleCat.{w} G) (N : ModuleCat.{w} G')
    (e : letI := f'.toAlgebra
      R ⊗[A] (ModuleCat.restrictScalars φ').obj M ≃ₗ[R] (ModuleCat.restrictScalars ψ').obj N) :
    letI := f.toAlgebra
    R ⊗[A] (ModuleCat.restrictScalars φ).obj M ≃ₗ[R] (ModuleCat.restrictScalars ψ).obj N := by
  subst hf hφ hψ
  exact e

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {V W : BigFppfOver B S hS}
  (q : W ⟶ V) {X : AlgebraicSpaces B S hS} (p : X ⟶ schemeSpace V)

/-- For a cartesian square with affine bases, `A = 𝒪(V₀)`, `B = 𝒪(V₀')`, a flat `g` and a
quasi-compact and quasi-separated `f`, the isomorphism `B ⊗_A H^i(X, 𝓕) ≅ H^i(X', 𝓕')` of
`B`-modules. -/
private def chartCohomologyBaseChangeEquiv (D : BaseChangeDiagram B S hS)
    (V₀ : SmallEtale B S hS D.Y.1) [IsIso V₀.obj.hom] [IsAffine (chartScheme V₀)]
    (V₀' : SmallEtale B S hS D.Y'.1) [IsIso V₀'.obj.hom] [IsAffine (chartScheme V₀')]
    (hg : IsFlat B S hS D.g.hom) (hqc : IsQuasiCompact B S hS D.f.hom)
    (hqs : IsQuasiSeparated B S hS D.f.hom) (i : ℕ) :
    letI := baseChartAlgebra B S hS D.g V₀ V₀'
    baseChartRing B S hS D.Y' V₀' ⊗[baseChartRing B S hS D.Y V₀]
        (ModuleCat.restrictScalars ((globalSectionsRingHomSite B S hS D.f).comp
          (baseChartBaseRingHom B S hS D.Y (isTerminalOfIsIsoChart B S hS D.Y V₀)))).obj
          ((spaceCohomology B S hS D.X i).obj D.F) ≃ₗ[baseChartRing B S hS D.Y' V₀']
      (ModuleCat.restrictScalars ((globalSectionsRingHomSite B S hS D.f').comp
          (baseChartBaseRingHom B S hS D.Y' (isTerminalOfIsIsoChart B S hS D.Y' V₀')))).obj
          ((spaceCohomology B S hS D.X' i).obj D.pulledBack) := by
  haveI := enoughInjectives_modules B S hS D.X.1 D.X.2
  letI := baseChartAlgebra B S hS D.g V₀ V₀'
  let e := (D.affineCohomologyBaseChangeIso hg hqc hqs V₀ V₀' i).toLinearEquiv
  refine tensorEquivOfAddEquiv _ _ _ _ e.toAddEquiv fun r s x ↦ ?_
  exact D.affineCohomologyBaseChangeIso_hom_tmul_mul V₀ V₀' hg hqc hqs i r s x

/-- The chart `V` of the algebraic space of `V`. -/
private def schemeSpaceChart (V : BigFppfOver B S hS) : SmallEtale B S hS (schemeSpace V).1 :=
  idEtaleChart B S hS V

/-- The structure morphism of `schemeSpaceChart` is an isomorphism. -/
private instance isIso_schemeSpaceChart_hom (V : BigFppfOver B S hS) :
    IsIso (schemeSpaceChart B S hS V).obj.hom :=
  inferInstanceAs (IsIso (𝟙 (yoneda.obj V)))

/-- The scheme of `schemeSpaceChart V` is `V`, so it is affine if `V` is. -/
private instance isAffine_schemeSpaceChart (V : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V)] :
    IsAffine (chartScheme (schemeSpaceChart B S hS V)) :=
  ‹IsAffine ((BigFppfOver.toScheme B S hS).obj V)›

/-- For the chart `V` of `V`, the morphism `baseChartHom` of a chart `U` of `X` is `U ⟶ X ⟶ V`. -/
private theorem baseChartHom_schemeSpaceChart (U : SmallEtale B S hS X.1) :
    baseChartHom B S hS p (schemeSpaceChart B S hS V) U = yoneda.preimage (U.obj.hom ≫ p.hom) := by
  refine yoneda.map_injective (Eq.trans ?_ (Functor.map_preimage _ _).symm)
  refine Eq.trans ?_ (yoneda_map_baseChartHom_comp B S hS p (schemeSpaceChart B S hS V) U)
  exact (Category.comp_id _).symm

/-- The homomorphism `Γ(V) ⟶ Γ(X)` of `p : X ⟶ V` is that of global functions on the algebraic
spaces, for the chart `V` of `V`. -/
private theorem globalSectionsRingHomSite_comp_baseChartBaseRingHom :
    (globalSectionsRingHomSite B S hS p).comp (baseChartBaseRingHom B S hS (schemeSpace V)
      (isTerminalOfIsIsoChart B S hS (schemeSpace V) (schemeSpaceChart B S hS V))) =
        baseFunctionsToGlobalSections B S hS p :=
  RingHom.ext fun a ↦ Subtype.ext (funext fun U ↦ (baseChartRingHom_apply B S hS p
    (isTerminalOfIsIsoChart B S hS (schemeSpace V) (schemeSpaceChart B S hS V)) U.unop a).trans
      (congrArg (fun m : _ ⟶ V ↦ ((BigFppfOver.toScheme B S hS).map m).appTop.hom a)
        (baseChartHom_schemeSpaceChart B S hS p U.unop)))

variable (F : Modules.{u, u} B S hS X.1 X.2)

/-- The cartesian square of `q : W ⟶ V` and `p : X ⟶ V`, with a quasi-coherent module on `X`. -/
private abbrev affineBaseChangeDiagram (hF : F.IsQuasicoherentOnSite) :
    BaseChangeDiagram B S hS where
  X' := pullback (schemeSpaceMap q) p
  X := X
  Y' := schemeSpace W
  Y := schemeSpace V
  g' := pullback.snd _ _
  f' := pullback.fst _ _
  f := p
  g := schemeSpaceMap q
  isPullback := (IsPullback.of_hasPullback (schemeSpaceMap q) p).flip
  F := F

/-- For the charts `V` of `V` and `W` of `W`, the morphism `baseChartHom` of `q : W ⟶ V` is `q`. -/
private theorem baseChartHom_schemeSpaceMap :
    baseChartHom B S hS (schemeSpaceMap q) (schemeSpaceChart B S hS V)
      (schemeSpaceChart B S hS W) = q := by
  rw [baseChartHom_schemeSpaceChart]
  exact yoneda.map_injective ((Functor.map_preimage _ _).trans (Category.id_comp _))

/-- The isomorphism `R ⊗_A H^i(X, ℱ) ≅ H^i(X', ℱ')` of `R`-modules, for a flat morphism `q : W ⟶ V`
of affine schemes, a quasi-compact and quasi-separated `p : X ⟶ V` and a quasi-coherent `ℱ`. -/
@[stacks 073K "part (2)"]
def cohomologyFlatBaseChangeEquiv [IsAffine ((BigFppfOver.toScheme B S hS).obj V)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj W)] [Flat ((BigFppfOver.toScheme B S hS).map q)]
    (hpc : IsQuasiCompact B S hS p.hom) (hps : IsQuasiSeparated B S hS p.hom)
    (hF : F.IsQuasicoherentOnSite) (i : ℕ) :
    letI := ((BigFppfOver.toScheme B S hS).map q).appTop.hom.toAlgebra
    Γ((BigFppfOver.toScheme B S hS).obj W, ⊤) ⊗[Γ((BigFppfOver.toScheme B S hS).obj V, ⊤)]
        cohomologyRes (baseFunctionsToGlobalSections B S hS p) i F
      ≃ₗ[Γ((BigFppfOver.toScheme B S hS).obj W, ⊤)]
      cohomologyRes (baseFunctionsToGlobalSections B S hS (pullback.fst (schemeSpaceMap q) p)) i
        ((modulePullback B S hS (pullback.snd (schemeSpaceMap q) p)).obj F) := by
  let D := affineBaseChangeDiagram B S hS q p F hF
  let e := chartCohomologyBaseChangeEquiv B S hS D (schemeSpaceChart B S hS V)
    (schemeSpaceChart B S hS W) (isFlat_yoneda_map B S hS q inferInstance) hpc hps i
  exact tensorEquivCongr (congrArg (fun m ↦ ((BigFppfOver.toScheme B S hS).map m).appTop.hom)
      (baseChartHom_schemeSpaceMap B S hS q))
    (globalSectionsRingHomSite_comp_baseChartBaseRingHom B S hS p)
    (globalSectionsRingHomSite_comp_baseChartBaseRingHom B S hS (pullback.fst (schemeSpaceMap q) p))
    ((spaceCohomology B S hS X i).obj F)
    ((spaceCohomology B S hS (pullback (schemeSpaceMap q) p) i).obj D.pulledBack) e

end AlgebraicGeometry.Space
