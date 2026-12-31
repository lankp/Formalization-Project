/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentationChartSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; the descent to
the chart is faithfully flat descent of finite presentation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineMemberBaseChange
public import SchemeTheory.Descent.BigSiteColimits.AffineFamilyDatum

/-!
# Sections of a finitely presented module over an affine étale chart

Let `F` be an algebraic space and `G` a quasi-coherent `𝒪_F`-module of finite presentation on the
small étale site. The sections of `G` over an affine étale chart `W` are a finitely presented module
over `𝒪_F(W)`.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.module_finitePresentation_sections_of_presentation`: this
  holds for a chart over which `G` has a finite global presentation.
* `AlgebraicGeometry.Space.module_finitePresentation_sections_of_isFinitePresentationOnSite`: the
  general case, by faithfully flat descent.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03C4](https://stacks.math.columbia.edu/tag/03C4)
* [Stacks Project, Tag 05VG](https://stacks.math.columbia.edu/tag/05VG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

/-! ### Modules over a finite product of rings -/

section FiniteProduct

variable {ι : Type*} (A : ι → Type*) [∀ i, CommRing (A i)]

/-- A factor of a product of rings is a finitely presented module over the product. -/
private theorem finitePresentation_factor (i : ι) :
    letI := (Pi.evalRingHom A i).toAlgebra
    Module.FinitePresentation (∀ i, A i) (A i) := by
  classical
  let _ := (Pi.evalRingHom A i).toAlgebra
  refine Module.finitePresentation_of_surjective (Algebra.linearMap (∀ i, A i) (A i))
    (Function.surjective_eval i) ⟨{1 - Pi.single i 1}, ?_⟩
  rw [Finset.coe_singleton]
  refine le_antisymm (Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_)) fun a ha ↦ ?_
  · change (1 - Pi.single i 1 : ∀ i, A i) i = 0
    simp
  · have ha' : a i = 0 := ha
    refine Submodule.mem_span_singleton.2 ⟨a, funext fun j ↦ ?_⟩
    by_cases h : j = i
    · subst h
      simp [ha']
    · simp [h]

variable [Finite ι] {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module (A i) (N i)]

/-- A finite product of finitely presented modules over the factors of a product of rings is
finitely presented over the product. -/
private theorem finitePresentation_pi [∀ i, Module.FinitePresentation (A i) (N i)] :
    Module.FinitePresentation (∀ i, A i) (∀ i, N i) := by
  let _ (i : ι) := (Pi.evalRingHom A i).toAlgebra
  let _ (i : ι) : Module (∀ i, A i) (N i) := Module.compHom _ (Pi.evalRingHom A i)
  have (i : ι) : IsScalarTower (∀ i, A i) (A i) (N i) := .of_algebraMap_smul fun _ _ ↦ rfl
  have (i : ι) : Module.FinitePresentation (∀ i, A i) (A i) := finitePresentation_factor A i
  have (i : ι) : Module.FinitePresentation (∀ i, A i) (N i) := .trans _ _ (A i)
  exact Module.FinitePresentation.pi N

/-- If `N i` is the base change of `M` to `A i` for all `i` in a finite set, then the product of the
`N i` is the base change of `M` to the product of the `A i`. -/
private theorem isBaseChange_pi {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [∀ i, Algebra R (A i)] [∀ i, Module R (N i)] [∀ i, IsScalarTower R (A i) (N i)]
    (f : ∀ i, M →ₗ[R] N i) (hf : ∀ i, Function.Bijective ((f i).liftBaseChange (A i))) :
    IsBaseChange (∀ i, A i) (LinearMap.pi f) := by
  classical
  have := Fintype.ofFinite ι
  let e := TensorProduct.piLeft R M A ≪≫ₗ
    LinearEquiv.piCongrRight fun i ↦ (LinearEquiv.ofBijective _ (hf i)).restrictScalars R
  have he : ((LinearMap.pi f).liftBaseChange (∀ i, A i)).restrictScalars R = e.toLinearMap :=
    TensorProduct.ext' fun a m ↦ by ext i; simp [e]
  have hb : Function.Bijective ((LinearMap.pi f).liftBaseChange (∀ i, A i)) :=
    (DFunLike.ext'_iff.1 he).symm ▸ e.bijective
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective _ hb) fun m ↦ by simp

end FiniteProduct

namespace AlgebraicGeometry.Space.SmallEtale

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- If an `𝒪_F`-module has a finite global presentation on the slice of the small étale site at `V`,
its sections over an affine object `W` of the slice are finitely presented over `𝒪_F(W)`. -/
theorem module_finitePresentation_sections_of_presentation (G : Modules.{u, u} B S hS F hF)
    {V : (smallEtaleRingedSite B S hS F hF).C}
    (hV : SheafOfModules.HasFiniteGlobalPresentation (G.over V)) (W : Over V)
    (hW : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj W.left))) :
    Module.FinitePresentation (chartRing B S hS F hF W.left) (G.val.obj (op W.left)) := by
  obtain ⟨n, k, P, Q, ι, κ, ⟨hP⟩, ⟨hQ⟩, a, b, hab, ⟨hcok⟩⟩ := hV
  have _ : HasSheafify ((smallEtaleRingedSite B S hS F hF).J.over V) AddCommGrpCat.{u + 1} :=
    GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1} _
  have _ : ((smallEtaleRingedSite B S hS F hF).J.over V).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} :=
    _root_.AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u}
      _
  have _ : Epi b := Cofork.IsColimit.epi hcok
  have hab' : a.val ≫ b.val = 0 := congrArg SheafOfModules.Hom.val hab
  have hsurj : Function.Surjective (b.val.app (op W)) :=
    surjective_val_app_of_isColimit_of_isAffineOver B S hS F hF κ ι hQ hP a b hab' hab hcok W hW
  have basP := tautBasisOfIsAffine B S hS F hF ι hP W hW
  have _ := Module.Free.of_basis basP
  have _ := Module.Finite.of_basis basP
  have hker : LinearMap.ker (b.val.app (op W)).hom =
      LinearMap.range (a.val.app (op W)).hom := by
    refine le_antisymm (fun z hz ↦ mem_range_val_app_of_isColimit_cokernelCofork_of_isAffineOver
      B S hS F hF κ ι hQ hP a b hab hab' hcok W hW (LinearMap.mem_ker.mp hz)) ?_
    rintro z ⟨q, rfl⟩
    exact congrArg (fun α ↦ (α.app (op W)).hom q) hab'
  have hkerfg : (LinearMap.ker (b.val.app (op W)).hom).FG := by
    rw [hker, LinearMap.range_eq_map]
    exact Submodule.FG.map _ (Module.finite_def.mp
      (Module.Finite.of_basis (tautBasisOfIsAffine B S hS F hF κ hQ W hW)))
  have hfp := Module.finitePresentation_of_free_of_surjective (b.val.app (op W)).hom hsurj hkerfg
  have : Module.FinitePresentation (chartRing B S hS F hF W.left)
      (ULift.{u + 1} (G.val.obj (op W.left) : Type u)) := hfp
  exact Module.FinitePresentation.of_equiv
    (ULift.moduleEquiv (R := chartRing B S hS F hF W.left)
      (M := (G.val.obj (op W.left) : Type u)))

end AlgebraicGeometry.Space.SmallEtale

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- The sections over an affine étale chart `W` of an `𝒪_F`-module of finite presentation that is
cartesian on affine charts are finitely presented over `𝒪_F(W)`. -/
theorem module_finitePresentation_sections_of_isCartesian_of_isFinitePresentationOnSite
    (G : Modules.{u, u} B S hS F hF) (hG : IsCartesianOnAffineCharts G)
    (hfp : SheafOfModules.IsFinitePresentationOnSite G) (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Module.FinitePresentation (chartRing B S hS F hF W) (G.val.obj (op W)) := by
  obtain ⟨I, V, fV, hcov, hpres⟩ := hfp.locally_hasFiniteGlobalPresentation W
  obtain ⟨m, z, φ, hzaff, hzmem, hff⟩ :=
    exists_finite_affine_faithfullyFlat_pi_le B S hS F hF hW hcov
  let _ (i : Fin m) : Algebra (chartRing B S hS F hF W) (chartRing B S hS F hF (z i)) :=
    chartAlgebra (hF := hF) (φ i)
  let _ (i : Fin m) : Module (chartRing B S hS F hF W) (G.val.obj (op (z i))) :=
    chartSectionsModule G (φ i)
  have (i : Fin m) : IsScalarTower (chartRing B S hS F hF W) (chartRing B S hS F hF (z i))
      (G.val.obj (op (z i))) := chartSections_isScalarTower G (φ i)
  have : Module.FaithfullyFlat (chartRing B S hS F hF W) (∀ i, chartRing B S hS F hF (z i)) := hff
  have (i : Fin m) :
      Module.FinitePresentation (chartRing B S hS F hF (z i)) (G.val.obj (op (z i))) := by
    obtain ⟨j, c, -⟩ := (Sieve.mem_ofArrows_iff V fV (φ i)).1 (hzmem i)
    exact SmallEtale.module_finitePresentation_sections_of_presentation B S hS F hF G
      (hpres j) (Over.mk c) (hzaff i)
  have := finitePresentation_pi (fun i ↦ chartRing B S hS F hF (z i))
    (N := fun i ↦ (G.val.obj (op (z i)) : Type u))
  exact Module.FinitePresentation.of_isBaseChange_of_faithfullyFlat _
    (isBaseChange_pi (fun i ↦ chartRing B S hS F hF (z i)) (fun i ↦ chartRestrictLinear G (φ i))
      fun i ↦ hG W (z i) hW (hzaff i) (φ i))

/-- The sections over an affine étale chart `W` of a quasi-coherent `𝒪_F`-module of finite
presentation are finitely presented over `𝒪_F(W)`. -/
theorem module_finitePresentation_sections_of_isFinitePresentationOnSite
    (G : Modules.{u, u} B S hS F hF) (hG : G.IsQuasicoherentOnSite)
    (hfp : SheafOfModules.IsFinitePresentationOnSite G) :
    ∀ W : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W) →
        Module.FinitePresentation (chartRing B S hS F hF W) (G.val.obj (op W)) :=
  module_finitePresentation_sections_of_isCartesian_of_isFinitePresentationOnSite G
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS F hF G hG) hfp

end AlgebraicGeometry.Space

end
