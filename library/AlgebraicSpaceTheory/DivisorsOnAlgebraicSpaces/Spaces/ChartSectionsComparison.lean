/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSectionsComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections

/-!
# Functoriality of the base change comparison on étale charts

The base change comparison `𝒪_F(V) ⊗_{𝒪_F(U)} G(U) ⟶ G(V)` over a morphism `V ⟶ U` of étale charts
of an algebraic space `F` is natural in the `𝒪_F`-module `G`.

## Main results

* `AlgebraicGeometry.Space.chartRestrictLinear_smul` and
  `AlgebraicGeometry.Space.chartRestrictLinear_comp`: restriction of sections is semilinear, and
  functorial in the chart morphism.
* `AlgebraicGeometry.Space.app_sectionsBaseChange`: the comparison is natural in the module.
* `AlgebraicGeometry.Space.IsCartesianOnAffineCharts.of_iso`: being cartesian on affine charts is
  invariant under isomorphism.

## Implementation notes

`AlgebraicGeometry.Space.chartRestrictLinear_smul` and
`AlgebraicGeometry.Space.chartRestrictLinear_comp` repeat Mathlib's
`PresheafOfModules.map_smul` and `PresheafOfModules.map_comp_apply` with the sections over the
smaller chart as codomain instead of their restriction of scalars, which hides the module structure
from instance search.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0CZ5](https://stacks.math.columbia.edu/tag/0CZ5)
-/

@[expose] public section

open CategoryTheory Opposite

universe u m

namespace AlgebraicGeometry.Space

/-! ### Tensoring a bijection -/

/-- A bijective linear map remains bijective after tensoring with a module on the left. -/
theorem bijective_lTensor_of_bijective {R : Type*} [CommRing R] (M : Type*) {N P : Type*}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]
    (h : N →ₗ[R] P) (hh : Function.Bijective h) :
    Function.Bijective (LinearMap.lTensor M h) :=
  (LinearEquiv.lTensor M (LinearEquiv.ofBijective h hh)).bijective

/-- If `x ∘ p = q ∘ r` with `p`, `q` and `r` bijective, then `x` is bijective. -/
private theorem bijective_of_comp_eq_comp {α β γ δ : Type*} {x : β → δ} {p : α → β} {q : γ → δ}
    {r : α → γ} (h : x ∘ p = q ∘ r) (hp : Function.Bijective p)
    (hq : Function.Bijective q) (hr : Function.Bijective r) : Function.Bijective x :=
  (Function.Bijective.of_comp_iff x hp).1 (h ▸ hq.comp hr)

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-! ### Restriction of sections along a chart morphism -/

/-- Restriction of sections along `g : W ⟶ V` is semilinear over the restriction of functions. -/
theorem chartRestrictLinear_smul (G : Modules.{u, m} B S hS F hF)
    {V W : SmallEtale B S hS F} (g : W ⟶ V) (a : chartRing B S hS F hF V)
    (y : G.val.obj (op V)) :
    chartRestrictLinear G g (a • y) =
      chartRestrict (hF := hF) g a • chartRestrictLinear G g y :=
  G.val.map_smul g.op a y

/-- Restriction of sections along `g ≫ f` is restriction along `f` and then along `g`. -/
theorem chartRestrictLinear_comp (G : Modules.{u, m} B S hS F hF)
    {U V W : SmallEtale B S hS F} (f : V ⟶ U) (g : W ⟶ V) (x : G.val.obj (op U)) :
    chartRestrictLinear G (g ≫ f) x =
      chartRestrictLinear G g (chartRestrictLinear G f x) := by
  rw [chartRestrictLinear_apply, chartRestrictLinear_apply, chartRestrictLinear_apply,
    CategoryTheory.op_comp]
  exact G.val.map_comp_apply f.op g.op x

/-! ### Naturality of the comparison -/

/-- Let `φU` and `φV` be maps between the sections of two `𝒪_F`-modules over the charts of
`f : V ⟶ U` that commute with restriction along `f`. Then they commute with the base change
comparisons over `f`. -/
theorem app_sectionsBaseChange_of_commSq {G G' : Modules.{u, m} B S hS F hF}
    {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (φU : G.val.obj (op U) ⟶ G'.val.obj (op U))
    (φV : G.val.obj (op V) ⟶ G'.val.obj (op V))
    (hsq : ∀ x : G.val.obj (op U),
      φV.hom (chartRestrictLinear G f x) = chartRestrictLinear G' f (φU.hom x)) :
    letI := chartAlgebra (hF := hF) f
    ∀ z : TensorProduct (chartRing B S hS F hF U) (chartRing B S hS F hF V)
        (G.val.obj (op U)),
      φV.hom (sectionsBaseChange G f z) =
        sectionsBaseChange G' f
          (LinearMap.lTensor (chartRing B S hS F hF V) φU.hom z) := by
  let _ := chartAlgebra (hF := hF) f
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    rw [sectionsBaseChange_tmul, LinearMap.lTensor_tmul, sectionsBaseChange_tmul, map_smul, hsq]
  | add z w hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]

/-- If `φU` and `φV` are bijective and commute with restriction along `f : V ⟶ U`, bijectivity of
the base change comparison over `f` passes from one module to the other. -/
theorem bijective_sectionsBaseChange_of_bijective_app {G G' : Modules.{u, m} B S hS F hF}
    {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (φU : G.val.obj (op U) ⟶ G'.val.obj (op U))
    (φV : G.val.obj (op V) ⟶ G'.val.obj (op V))
    (hsq : ∀ x : G.val.obj (op U),
      φV.hom (chartRestrictLinear G f x) = chartRestrictLinear G' f (φU.hom x))
    (hU : Function.Bijective φU) (hV : Function.Bijective φV)
    (hG : Function.Bijective (sectionsBaseChange G f)) :
    Function.Bijective (sectionsBaseChange G' f) := by
  let _ := chartAlgebra (hF := hF) f
  exact bijective_of_comp_eq_comp
    (funext fun z ↦ (app_sectionsBaseChange_of_commSq f φU φV hsq z).symm)
    (bijective_lTensor_of_bijective _ _ hU) hV hG

/-- The base change comparison over `f : V ⟶ U` is natural in the `𝒪_F`-module. -/
theorem app_sectionsBaseChange {G G' : Modules.{u, m} B S hS F hF} (φ : G ⟶ G')
    {U V : SmallEtale B S hS F} (f : V ⟶ U) :
    letI := chartAlgebra (hF := hF) f
    ∀ z : TensorProduct (chartRing B S hS F hF U) (chartRing B S hS F hF V)
        (G.val.obj (op U)),
      φ.val.app (op V) (sectionsBaseChange G f z) =
        sectionsBaseChange G' f
          (LinearMap.lTensor (chartRing B S hS F hF V) (φ.val.app (op U)).hom z) :=
  app_sectionsBaseChange_of_commSq f (φ.val.app (op U)) (φ.val.app (op V))
    (PresheafOfModules.naturality_apply φ.val f.op)

/-! ### Transfer along an isomorphism of modules -/

/-- If `φ ≫ ψ = 𝟙` for morphisms of `𝒪_F`-modules, the same holds for the maps of sections over
every étale chart. -/
theorem moduleHom_app_comp_eq_id {G G' : Modules.{u, m} B S hS F hF} (φ : G ⟶ G') (ψ : G' ⟶ G)
    (h : φ ≫ ψ = 𝟙 G) (U : SmallEtale B S hS F) :
    (ψ.val.app (op U)).hom.comp (φ.val.app (op U)).hom = LinearMap.id :=
  congrArg (fun α : G ⟶ G ↦ (α.val.app (op U)).hom) h

/-- An isomorphism of `𝒪_F`-modules is bijective on the sections over every étale chart. -/
theorem bijective_moduleHom_app {G G' : Modules.{u, m} B S hS F hF} (φ : G ⟶ G') (ψ : G' ⟶ G)
    (h₁ : φ ≫ ψ = 𝟙 G) (h₂ : ψ ≫ φ = 𝟙 G') (U : SmallEtale B S hS F) :
    Function.Bijective (φ.val.app (op U)) :=
  Function.bijective_iff_has_inverse.2
    ⟨ψ.val.app (op U),
      fun x ↦ congrArg (fun l ↦ l x) (moduleHom_app_comp_eq_id φ ψ h₁ U),
      fun x ↦ congrArg (fun l ↦ l x) (moduleHom_app_comp_eq_id ψ φ h₂ U)⟩

/-- Bijectivity of the base change comparison over a chart morphism is invariant under isomorphism
of `𝒪_F`-modules. -/
theorem bijective_sectionsBaseChange_of_bijective
    {G G' : Modules.{u, m} B S hS F hF} (φ : G ⟶ G') (ψ : G' ⟶ G)
    (h₁ : φ ≫ ψ = 𝟙 G) (h₂ : ψ ≫ φ = 𝟙 G') {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (hG : Function.Bijective (sectionsBaseChange G f)) :
    Function.Bijective (sectionsBaseChange G' f) :=
  bijective_sectionsBaseChange_of_bijective_app f (φ.val.app (op U)) (φ.val.app (op V))
    (PresheafOfModules.naturality_apply φ.val f.op)
    (bijective_moduleHom_app φ ψ h₁ h₂ U) (bijective_moduleHom_app φ ψ h₁ h₂ V) hG

/-- Being cartesian on affine charts is invariant under isomorphism of `𝒪_F`-modules. -/
theorem IsCartesianOnAffineCharts.of_iso {G G' : Modules.{u, m} B S hS F hF} (e : G ≅ G')
    (hG : IsCartesianOnAffineCharts G) : IsCartesianOnAffineCharts G' :=
  fun U V hU hV f ↦
    bijective_sectionsBaseChange_of_bijective e.hom e.inv e.hom_inv_id e.inv_hom_id f
      (hG U V hU hV f)

end AlgebraicGeometry.Space

end
