/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartSurjectivityFromCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSectionsPresheafCokernel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import Mathlib.CategoryTheory.Sites.Precoverage.Generates
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.ModulesOnSites.CartesianSheafCondition
public import SchemeTheory.Descent.BigSiteColimits.AffineCokernelDescent
public import SchemeTheory.Descent.BigSiteColimits.AffineFppfFaithfullyFlat
public import SchemeTheory.Descent.BigSiteColimits.AffineSheafCondition
public import SchemeTheory.Descent.BigSiteColimits.AffineTripleOverlap
public import SchemeTheory.Descent.BigSiteColimits.SheafifiedCokernel

/-!
# Surjectivity of epimorphisms on affine charts

Let `P ⟶ Q` be an epimorphism of modules on an algebraic space such that `P` and the kernel are
cartesian on affine charts. Then `P(W) ⟶ Q(W)` is surjective for every affine étale chart `W`: the
cokernel of the kernel as a presheaf is a sheaf for finite coverings of affine charts, by descent
along a faithfully flat ring map.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.isAffine_of_isPullback_charts`: a fibre product of affine
  charts over an affine chart is affine.
* `AlgebraicGeometry.Space.SmallEtale.faithfullyFlat_pi_chartRing`: the product of the rings of a
  finite covering of an affine chart by affine charts is faithfully flat.
* `AlgebraicGeometry.Space.SmallEtale.exists_tensorEquiv_chartRing_of_isPullback`: the ring of a
  fibre product of affine charts is the tensor product of the rings.
* `AlgebraicGeometry.Space.isSheafFor_ofArrows_of_isPresheafCokernel_of_cartesian`: the sheaf
  condition for the presheaf cokernel of a morphism of cartesian modules.
* `AlgebraicGeometry.Space.surjective_val_app_of_epi_of_cartesian`: the surjectivity.

## References

* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- A fibre product of étale charts is a fibre product of schemes. -/
theorem SmallEtale.isPullback_toScheme_of_isPullback_charts
    {W Y Z Pb : SmallEtale B S hS F} {fst : Pb ⟶ Y} {snd : Pb ⟶ Z} {f : Y ⟶ W} {g : Z ⟶ W}
    (h : IsPullback fst snd f g) :
    IsPullback
      ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).map fst)
      ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).map snd)
      ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).map f)
      ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).map g) :=
  (h.map (SmallEtale.toOver B S hS F)).map (BigFppfOver.toScheme B S hS)

/-- A fibre product of affine étale charts over an affine étale chart is affine. -/
theorem SmallEtale.isAffine_of_isPullback_charts
    {W Y Z Pb : SmallEtale B S hS F} {fst : Pb ⟶ Y} {snd : Pb ⟶ Z} {f : Y ⟶ W} {g : Z ⟶ W}
    (h : IsPullback fst snd f g)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W))
    (hY : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Y))
    (hZ : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Z)) :
    IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Pb) := by
  have _ := hW
  have _ := hY
  have _ := hZ
  exact IsAffine.of_isIso (SmallEtale.isPullback_toScheme_of_isPullback_charts h).isoPullback.hom

/-- For a finite covering of an affine étale chart by affine étale charts, the product of their
rings is faithfully flat over the ring of the chart. -/
theorem SmallEtale.faithfullyFlat_pi_chartRing
    {W : SmallEtale B S hS F} {ι : Type*} [Finite ι] (Y : ι → SmallEtale B S hS F)
    (g : ∀ i, Y i ⟶ W)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W))
    (hY : ∀ i, IsAffine
      ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (Y i)))
    (hfppf : Presieve.ofArrows
        (fun i ↦ (SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (Y i))
        (fun i ↦ (SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).map (g i)) ∈
      Scheme.fppfPrecoverage
        ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    letI : ∀ i, Algebra (chartRing B S hS F hF W) (chartRing B S hS F hF (Y i)) :=
      fun i ↦ chartAlgebra (hF := hF) (g i)
    Module.FaithfullyFlat (chartRing B S hS F hF W)
      (∀ i, chartRing B S hS F hF (Y i)) := by
  have _ := hW
  have _ : ∀ i, IsAffine
    ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (Y i)) := hY
  let : ∀ i, Algebra
      Γ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W, ⊤)
      Γ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (Y i), ⊤) := fun i ↦
    chartAlgebra (hF := hF) (g i)
  exact AlgebraicGeometry.faithfullyFlat_pi_gamma_of_ofArrows_mem_fppfPrecoverage
    (fun i ↦ (SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).map (g i))
    hfppf fun _ ↦ rfl

/-- The restriction of functions on charts along a composite. -/
private theorem chartRestrict_chartRestrict {W Y Z : SmallEtale B S hS F} (g : Y ⟶ W) (p : Z ⟶ Y)
    {h : Z ⟶ W} (hp : p ≫ g = h) (c : chartRing B S hS F hF W) :
    chartRestrict (hF := hF) p (chartRestrict (hF := hF) g c) = chartRestrict (hF := hF) h c := by
  rw [← hp]
  exact (RingHom.congr_fun (chartRestrict_comp (hF := hF) g p) c).symm

/-- The ring of a fibre product of affine étale charts over an affine étale chart is the tensor
product of the rings, by `x ⊗ y ↦ x|_{Y ×_W Z} * y|_{Y ×_W Z}`. -/
theorem SmallEtale.exists_tensorEquiv_chartRing_of_isPullback
    {W Y Z Pb : SmallEtale B S hS F} {fst : Pb ⟶ Y} {snd : Pb ⟶ Z} {f : Y ⟶ W} {g : Z ⟶ W}
    (h : IsPullback fst snd f g)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W))
    (hY : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Y))
    (hZ : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Z)) :
    letI := chartAlgebra (hF := hF) f
    letI := chartAlgebra (hF := hF) g
    letI := chartAlgebra (hF := hF) (fst ≫ f)
    ∃ e : TensorProduct (chartRing B S hS F hF W) (chartRing B S hS F hF Y)
          (chartRing B S hS F hF Z) ≃ₗ[chartRing B S hS F hF W] chartRing B S hS F hF Pb,
      ∀ x y, e (TensorProduct.tmul _ x y) =
        chartRestrict (hF := hF) fst x * chartRestrict (hF := hF) snd y := by
  have _ := hW
  have _ := hY
  have _ := hZ
  let : Algebra
      Γ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W, ⊤)
      Γ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Y, ⊤) :=
    chartAlgebra (hF := hF) f
  let : Algebra
      Γ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W, ⊤)
      Γ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Z, ⊤) :=
    chartAlgebra (hF := hF) g
  let : Algebra
      Γ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W, ⊤)
      Γ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Pb, ⊤) :=
    chartAlgebra (hF := hF) (fst ≫ f)
  exact ⟨(AlgebraicGeometry.algEquivTensorAppTopOfIsPullback
      (SmallEtale.isPullback_toScheme_of_isPullback_charts h) rfl rfl
      (chartRestrict_chartRestrict f fst rfl)
      (chartRestrict_chartRestrict g snd h.w.symm)).toLinearEquiv,
    fun x y ↦ AlgebraicGeometry.algEquivTensorAppTopOfIsPullback_tmul
      (SmallEtale.isPullback_toScheme_of_isPullback_charts h) rfl rfl
      (chartRestrict_chartRestrict f fst rfl) (chartRestrict_chartRestrict g snd h.w.symm) x y⟩

/-- A semilinear map between two base changes of a module `N` that is compatible with the maps from
`N` is the base change of the ring map. -/
private theorem semilinear_tensorEquiv_eq_map {R A B N M₁ M₂ : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] [AddCommGroup N] [Module R N] [AddCommGroup M₁]
    {_ : Module A M₁} [AddCommGroup M₂] {_ : Module B M₂} (l : A →ₐ[R] B)
    (ρ : M₁ →ₛₗ[(l : A →+* B)] M₂) (e₁ : A ⊗[R] N ≃ₗ[A] M₁) (e₂ : B ⊗[R] N ≃ₗ[B] M₂)
    (h : ∀ n, ρ (e₁ (1 ⊗ₜ n)) = e₂ (1 ⊗ₜ n)) (x : A ⊗[R] N) :
    ρ (e₁ x) = e₂ (TensorProduct.map l.toLinearMap LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c n =>
    rw [TensorProduct.map_tmul, ← mul_one c, ← smul_eq_mul, ← TensorProduct.smul_tmul',
      map_smul, map_smulₛₗ, h, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul]
    simp
  | add x y hx hy => simp [hx, hy]

/-- Let `Z ⟶ Y ⟶ W` be morphisms of charts, and let the sections of `C` over `Y` and `Z` be the base
changes of those over `W`. Then the restriction from `Y` to `Z` is the base change of the
restriction of functions. -/
private theorem restrict_tensorEquiv_eq_map
    (C : PresheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj)
    {W Y Z : SmallEtale B S hS F} (g : Y ⟶ W) (p : Z ⟶ Y) (h : Z ⟶ W) (hp : p ≫ g = h) :
    letI := chartAlgebra (hF := hF) g
    letI := chartAlgebra (hF := hF) h
    ∀ (e₁ : chartRing B S hS F hF Y ⊗[chartRing B S hS F hF W] C.obj (op W)
          ≃ₗ[chartRing B S hS F hF Y] (C.obj (op Y) : Type u))
      (_ : ∀ n, e₁ (1 ⊗ₜ n) = C.map g.op n)
      (e₂ : chartRing B S hS F hF Z ⊗[chartRing B S hS F hF W] C.obj (op W)
          ≃ₗ[chartRing B S hS F hF Z] (C.obj (op Z) : Type u))
      (_ : ∀ n, e₂ (1 ⊗ₜ n) = C.map h.op n)
      (x : chartRing B S hS F hF Y ⊗[chartRing B S hS F hF W] C.obj (op W)),
      C.restrictₛₗ p.op (e₁ x) = e₂ (TensorProduct.map (AlgHom.mk (chartRestrict (hF := hF) p)
        (chartRestrict_chartRestrict g p hp)).toLinearMap LinearMap.id x) := by
  let _ := chartAlgebra (hF := hF) g
  let _ := chartAlgebra (hF := hF) h
  intro e₁ he₁ e₂ he₂ x
  refine semilinear_tensorEquiv_eq_map (AlgHom.mk (chartRestrict (hF := hF) p)
    (chartRestrict_chartRestrict g p hp)) (C.restrictₛₗ p.op) e₁ e₂ (fun n ↦ ?_) x
  refine (congrArg _ (he₁ n)).trans (((he₂ n).trans ?_).symm)
  subst hp
  exact C.map_comp_apply g.op p.op n

/-- The statement of `isSheafFor_ofArrows_of_isPresheafCokernel_of_cartesian`, for given fibre
products of the charts. -/
private theorem isSheafFor_ofArrows_of_isPresheafCokernel_of_isPullback
    {K P : Modules.{u, u} B S hS F hF}
    {C : PresheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj}
    (a : K ⟶ P) (π : P.val ⟶ C) (hπ : PresheafOfModules.IsPresheafCokernel a.val π)
    (hK : IsCartesianOnAffineCharts K) (hP : IsCartesianOnAffineCharts P)
    {W : SmallEtale B S hS F}
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W))
    {ι : Type*} [Finite ι] (Y : ι → SmallEtale B S hS F) (g : ∀ i, Y i ⟶ W)
    (hY : ∀ i, IsAffine
      ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (Y i)))
    (hfppf : Presieve.ofArrows
        (fun i ↦ (SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (Y i))
        (fun i ↦ (SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).map (g i)) ∈
      Scheme.fppfPrecoverage
        ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W))
    {Z : ι → ι → SmallEtale B S hS F} (p : ∀ i j, Z i j ⟶ Y i) (q : ∀ i j, Z i j ⟶ Y j)
    (hpq : ∀ i j, IsPullback (p i j) (q i j) (g i) (g j)) :
    Presieve.IsSheafFor (C.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u})
      (Presieve.ofArrows Y g) := by
  classical
  have hZ (i j : ι) : IsAffine
      ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (Z i j)) :=
    SmallEtale.isAffine_of_isPullback_charts (hpq i j) hW (hY i) (hY j)
  let _ (i : ι) : Algebra (chartRing B S hS F hF W) (chartRing B S hS F hF (Y i)) :=
    chartAlgebra (hF := hF) (g i)
  let _ (i j : ι) : Algebra (chartRing B S hS F hF W) (chartRing B S hS F hF (Z i j)) :=
    chartAlgebra (hF := hF) (p i j ≫ g i)
  have : Module.FaithfullyFlat (chartRing B S hS F hF W) (∀ i, chartRing B S hS F hF (Y i)) :=
    SmallEtale.faithfullyFlat_pi_chartRing (hF := hF) Y g hW hY hfppf
  let l (i j : ι) : chartRing B S hS F hF (Y i) →ₐ[chartRing B S hS F hF W]
      chartRing B S hS F hF (Z i j) :=
    AlgHom.mk (chartRestrict (hF := hF) (p i j)) (chartRestrict_chartRestrict (g i) (p i j) rfl)
  let r (i j : ι) : chartRing B S hS F hF (Y j) →ₐ[chartRing B S hS F hF W]
      chartRing B S hS F hF (Z i j) := AlgHom.mk (chartRestrict (hF := hF) (q i j))
    (chartRestrict_chartRestrict (g j) (q i j) (hpq i j).w.symm)
  choose e he using fun i j ↦ SmallEtale.exists_tensorEquiv_chartRing_of_isPullback
    (hF := hF) (hpq i j) hW (hY i) (hY j)
  choose e₁ he₁ using fun i ↦ exists_baseChangeEquiv_sections_of_isPresheafCokernel a π hπ (g i)
    (hK W (Y i) hW (hY i) (g i)) (hP W (Y i) hW (hY i) (g i))
  choose e₂ he₂ using fun i j ↦ exists_baseChangeEquiv_sections_of_isPresheafCokernel a π hπ
    (p i j ≫ g i) (hK W (Z i j) hW (hZ i j) _) (hP W (Z i j) hW (hZ i j) _)
  exact DCAG.Sites.isSheafFor_of_finite_tensor_descent _ Y g Z p q (fun i j ↦ (hpq i j).w)
    (chartRing B S hS F hF W) (fun i ↦ chartRing B S hS F hF (Y i))
    (fun i j ↦ chartRing B S hS F hF (Z i j)) (C.obj (op W)) e l r he (Equiv.refl _)
    (fun i ↦ (e₁ i).toEquiv) (fun i j ↦ (e₂ i j).toEquiv) (fun i n ↦ (he₁ i n).symm)
    (fun i j ↦ restrict_tensorEquiv_eq_map C (g i) (p i j) _ rfl _ (he₁ i) _ (he₂ i j))
    (fun i j ↦ restrict_tensorEquiv_eq_map C (g j) (q i j) _ (hpq i j).w.symm _ (he₁ j) _
      (he₂ i j))

/-- Let `C` be the presheaf cokernel of a morphism of `𝒪_F`-modules that are cartesian on affine
charts. Then `C` satisfies the sheaf condition for a finite family of affine étale charts that is an
fppf covering of an affine chart. -/
theorem isSheafFor_ofArrows_of_isPresheafCokernel_of_cartesian
    {K P : Modules.{u, u} B S hS F hF}
    {C : PresheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj}
    (a : K ⟶ P) (π : P.val ⟶ C) (hπ : PresheafOfModules.IsPresheafCokernel a.val π)
    (hK : IsCartesianOnAffineCharts K) (hP : IsCartesianOnAffineCharts P)
    {W : SmallEtale B S hS F}
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W))
    {ι : Type*} [Finite ι] (Y : ι → SmallEtale B S hS F) (g : ∀ i, Y i ⟶ W)
    (hY : ∀ i, IsAffine
      ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (Y i)))
    (hfppf : Presieve.ofArrows
        (fun i ↦ (SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (Y i))
        (fun i ↦ (SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).map (g i)) ∈
      Scheme.fppfPrecoverage
        ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Presieve.IsSheafFor (C.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u})
      (Presieve.ofArrows Y g) :=
  isSheafFor_ofArrows_of_isPresheafCokernel_of_isPullback a π hπ hK hP hW Y g hY hfppf
    (fun i j ↦ pullback.fst (g i) (g j)) (fun i j ↦ pullback.snd (g i) (g j))
    fun i j ↦ IsPullback.of_hasPullback (g i) (g j)

/-- The presheaf cokernel of a morphism of `𝒪_F`-modules that are cartesian on affine charts is
separated for every covering sieve of an affine étale chart. -/
theorem isSeparatedFor_of_isPresheafCokernel_of_cartesian
    {K P : Modules.{u, u} B S hS F hF}
    {C : PresheafOfModules.{u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj}
    (a : K ⟶ P) (π : P.val ⟶ C) (hπ : PresheafOfModules.IsPresheafCokernel a.val π)
    (hK : IsCartesianOnAffineCharts K) (hP : IsCartesianOnAffineCharts P)
    (Z : SmallEtale B S hS F)
    (hZ : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Z))
    (T : Sieve Z) (hT : T ∈ SmallEtale.topology B S hS F Z) :
    Presieve.IsSeparatedFor (C.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{u})
      (T : Presieve Z) := by
  obtain ⟨k, V, φ, hVaff, hmem, hcov, het⟩ :=
    SmallEtale.exists_finite_affine_etale_ofArrows_le B S hS F hZ hT
  exact Presheaf.isSeparatedFor_of_exists_isSeparatedFor_le _ T φ hmem
    (isSheafFor_ofArrows_of_isPresheafCokernel_of_cartesian a π hπ hK hP hZ V φ hVaff
      (Scheme.etalePrecoverage_le_fppfPrecoverage _ het)).isSeparatedFor

/-- The chosen fibre product of affine étale charts over an affine étale chart is affine. -/
theorem SmallEtale.isAffine_pullback_charts {W Y Z : SmallEtale B S hS F} (f : Y ⟶ W) (g : Z ⟶ W)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W))
    (hY : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Y))
    (hZ : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj Z)) :
    IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj
      (CategoryTheory.Limits.pullback f g)) :=
  SmallEtale.isAffine_of_isPullback_charts (IsPullback.of_hasPullback f g) hW hY hZ

/-- For an epimorphism of `𝒪_F`-modules, the morphisms along which a section of the target lifts to
the source form a covering sieve. -/
theorem mem_topology_imageSieve_of_epi
    {P Q : Modules.{u, u} B S hS F hF} (q : P ⟶ Q) [Epi q] (W : SmallEtale B S hS F)
    (n : Q.val.obj (op W)) :
    Presheaf.imageSieve ((PresheafOfModules.toPresheaf
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj).map
          q.val) n ∈
      SmallEtale.topology B S hS F W := by
  have hsf : HasSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{u} :=
    inferInstanceAs (HasSheafify (SmallEtale.topology B S hS F) AddCommGrpCat.{u})
  have hwb : (smallEtaleRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
    inferInstanceAs ((SmallEtale.topology B S hS F).WEqualsLocallyBijective AddCommGrpCat.{u})
  have hls := DCAG.SheafOfModules.EpiMono.isLocallySurjective_of_epi
    (J := (smallEtaleRingedSite B S hS F hF).J) q
  exact Presheaf.imageSieve_mem (smallEtaleRingedSite B S hS F hF).J
    ((PresheafOfModules.toPresheaf
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)).obj).map
        q.val) (U := op W) n

/-- For an epimorphism of `𝒪_F`-modules, a section of the target over an affine étale chart lifts to
the source over the members of a finite fppf covering by affine étale charts. -/
theorem exists_finite_affine_ofArrows_lift_of_epi
    {P Q : Modules.{u, u} B S hS F hF} (q : P ⟶ Q) [Epi q] (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W))
    (n : Q.val.obj (op W)) :
    ∃ (k : ℕ) (Z : Fin k → SmallEtale B S hS F) (φ : ∀ i, Z i ⟶ W),
      (∀ i, IsAffine
        ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (Z i))) ∧
        Sieve.ofArrows Z φ ∈ SmallEtale.topology B S hS F W ∧
        Presieve.ofArrows
            (fun i ↦ (SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (Z i))
            (fun i ↦ (SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).map (φ i)) ∈
          Scheme.fppfPrecoverage
            ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W) ∧
        ∀ i, ∃ s : P.val.obj (op (Z i)),
          q.val.app (op (Z i)) s = Q.val.map (φ i).op n := by
  obtain ⟨k, Z, φ, hZaff, hφS, hφcov, hφet⟩ :=
    SmallEtale.exists_finite_affine_etale_ofArrows_le B S hS F hW
      (mem_topology_imageSieve_of_epi q W n)
  exact ⟨k, Z, φ, hZaff, hφcov,
    Scheme.etalePrecoverage_le_fppfPrecoverage _ hφet, fun i ↦ hφS i⟩

/-- A section in the image of `q : P ⟶ Q` lies in the image of the map from the presheaf cokernel of
the kernel of `q`. -/
theorem exists_cokernelDesc_app_eq_of_exists_val_app_eq
    {P Q : Modules.{u, u} B S hS F hF} (q : P ⟶ Q)
    (hab' : (kernel.ι q).val ≫ q.val = 0) (X : SmallEtale B S hS F) (m : Q.val.obj (op X))
    (h : ∃ s : P.val.obj (op X), q.val.app (op X) s = m) :
    ∃ t : (cokernel (kernel.ι q).val).obj (op X),
      (cokernel.desc (kernel.ι q).val q.val hab').app (op X) t = m := by
  obtain ⟨s, hs⟩ := h
  exact ⟨(cokernel.π (kernel.ι q).val).app (op X) s,
    (SheafOfModules.cokernelDesc_app_π_app (kernel.ι q) q hab' (op X) s).trans hs⟩

/-- Let `P ⟶ Q` be an epimorphism of `𝒪_F`-modules such that `P` and the kernel are cartesian on
affine charts. Then it is surjective on the sections over every affine étale chart. -/
theorem surjective_val_app_of_epi_of_cartesian
    {P Q : Modules.{u, u} B S hS F hF} (q : P ⟶ Q) [Epi q]
    (hP : IsCartesianOnAffineCharts P)
    (hker : IsCartesianOnAffineCharts (kernel q))
    (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Function.Surjective (q.val.app (op W)) := by
  have hab' : (kernel.ι q).val ≫ q.val = 0 :=
    congrArg SheafOfModules.Hom.val (kernel.condition q)
  have hπ := PresheafOfModules.isPresheafCokernel_cokernelπ (kernel.ι q).val
  have hpb : HasPullbacks (smallEtaleRingedSite B S hS F hF).C :=
    SmallEtale.instHasPullbacks B S hS F
  refine SheafOfModules.surjective_val_app_of_forall_exists_isSheafFor_arrows (kernel.ι q) q hab'
    (fun Z s t hst ↦ SheafOfModules.exists_mem_forall_map_eq_of_cokernelDesc_app_eq
      (kernel.ι q) q _ (Abelian.epiIsCokernelOfKernel
        (KernelFork.ofι (kernel.ι q) (kernel.condition q)) (kernelIsKernel q)) hab' Z s t hst)
    fun n ↦ ?_
  obtain ⟨k, Z, φ, hZaff, hφcov, hφppf, hlift⟩ :=
    exists_finite_affine_ofArrows_lift_of_epi q W hW n
  exact ⟨Fin k, Z, φ, ⟨fun _ _ ↦ have := hpb; inferInstance⟩,
    isSheafFor_ofArrows_of_isPresheafCokernel_of_cartesian (kernel.ι q)
      (cokernel.π (kernel.ι q).val) hπ hker hP hW Z φ hZaff hφppf,
    hφcov, (fun i j T hT ↦ isSeparatedFor_of_isPresheafCokernel_of_cartesian (kernel.ι q)
      (cokernel.π (kernel.ι q).val) hπ hker hP _
      (SmallEtale.isAffine_pullback_charts (φ i) (φ j) hW (hZaff i) (hZaff j)) T hT),
    fun i ↦ exists_cokernelDesc_app_eq_of_exists_val_app_eq q hab' (Z i) _ (hlift i)⟩

end AlgebraicGeometry.Space
