/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/AffineSectionsOfColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartSurjectivityFromDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSumEffective
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import Preliminaries.ModulesOnSites.ColimitLocalSections

/-!
# Sections over an affine chart of a filtered colimit of modules on an algebraic space

Let `M` be the colimit of a filtered diagram `D` of modules on the small étale site of an algebraic
space. A section of `M` over an affine étale chart is the image of a section of a member of `D` if
the legs of the cocone are monomorphisms, or if `M` and the members are quasi-coherent.

## Main results

* `AlgebraicGeometry.Space.exists_mem_of_directed_of_locally`: a section over an affine chart that
  lies locally in the members of a directed family of submodules lies in one of them.
* `AlgebraicGeometry.Space.exists_eq_of_isColimit_of_mono`: let `M` be a filtered colimit of modules
  with monomorphisms `D k ⟶ M`. A section of `M` over an affine chart comes from some `D k`.
* `AlgebraicGeometry.Space.exists_eq_of_isColimit_of_isQuasicoherentOnSite`: let a quasi-coherent
  module `M` be a filtered colimit of quasi-coherent modules `D k`. A section of `M` over an affine
  chart comes from some `D k`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- A section over an affine chart that lies locally in the members of a directed family of
submodules lies in one of them. -/
theorem exists_mem_of_directed_of_locally {M : Modules.{u, u} B S hS F hF} {ι : Type w}
    [Nonempty ι] (N : ι → M.Submodule) (hdir : Directed (· ≤ ·) N) {U : SmallEtale B S hS F}
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U)))
    (x : M.val.obj (op U)) {R : Sieve U} (hR : R ∈ SmallEtale.topology B S hS F U)
    (hx : ∀ ⦃V : SmallEtale B S hS F⦄ (g : V ⟶ U), R g →
      ∃ i, M.val.map g.op x ∈ (N i).obj (op V)) :
    ∃ i, x ∈ (N i).obj (op U) := by
  classical
  obtain ⟨n, z, φ, -, hz, hcov, -⟩ :=
    SmallEtale.exists_finite_affine_etale_ofArrows_le B S hS F hU hR
  choose idx hidx using fun i : Fin n ↦ hx (φ i) (hz i)
  obtain ⟨k, hk⟩ := hdir.finset_le (Finset.univ.image idx)
  refine ⟨k, (N k).isSheaf x ((SmallEtale.topology B S hS F).superset_covering
    ((Sieve.generate_le_iff _ _).2 ?_) hcov)⟩
  rintro V g ⟨i⟩
  exact hk (idx i) (Finset.mem_image_of_mem idx (Finset.mem_univ i)) _ (hidx i)

/-- Let `M` be a filtered colimit of modules with monomorphisms `D k ⟶ M`. A section of `M` over an
affine chart comes from some `D k`. -/
theorem exists_eq_of_isColimit_of_mono {K : Type w} [Category.{v} K] [IsFiltered K]
    {D : K ⥤ Modules.{u, u} B S hS F hF} {M : Modules.{u, u} B S hS F hF}
    (φ : D ⟶ (Functor.const K).obj M) (hc : IsColimit (Cocone.mk M φ))
    (hmono : ∀ k, Mono (φ.app k)) {U : SmallEtale B S hS F}
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U)))
    (x : M.val.obj (op U)) :
    ∃ (k : K) (y : (D.obj k).val.obj (op U)), (φ.app k).val.app (op U) y = x := by
  have : Nonempty K := IsFiltered.nonempty
  let N : K → M.Submodule := fun k ↦ DCAG.SheafOfModules.monoRange (φ.app k) (hmono k)
  have hle : ∀ {k k' : K} (g : k ⟶ k'), N k ≤ N k' := by
    rintro k k' g X x ⟨y, rfl⟩
    refine ⟨(D.map g).val.app X y, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app,
      ← SheafOfModules.comp_val, φ.naturality]
    rfl
  have hdir : Directed (· ≤ ·) N := fun k k' ↦
    ⟨IsFiltered.max k k', hle (IsFiltered.leftToMax k k'), hle (IsFiltered.rightToMax k k')⟩
  obtain ⟨k, y, hy⟩ := exists_mem_of_directed_of_locally N hdir hU x
    (SheafOfModules.mem_jointImageSieve_of_isColimit φ hc x)
    (fun V g ⟨k, y, hy⟩ ↦ ⟨k, y, hy⟩)
  exact ⟨k, y, hy⟩

/-- The abelian category of modules at the universes of this file. -/
noncomputable local instance (priority := high) abelianModules :
    Abelian (Modules.{u, u} B S hS F hF) :=
  SheafOfModules.instAbelian _

/-- The images of the members of a system of modules under a cocone increase with the index. -/
private theorem monoRange_imageSubobject_arrow_le {K : Type w} [Category.{v} K]
    {D : K ⥤ Modules.{u, u} B S hS F hF} {M : Modules.{u, u} B S hS F hF}
    (φ : D ⟶ (Functor.const K).obj M) {k k' : K} (g : k ⟶ k') :
    DCAG.SheafOfModules.monoRange (imageSubobject (φ.app k)).arrow inferInstance ≤
      DCAG.SheafOfModules.monoRange (imageSubobject (φ.app k')).arrow inferInstance := by
  rintro X x ⟨z, rfl⟩
  have h : D.map g ≫ φ.app k' = φ.app k := (φ.naturality g).trans (Category.comp_id _)
  have hI : imageSubobject (φ.app k) ≤ imageSubobject (φ.app k') :=
    h ▸ imageSubobject_comp_le (D.map g) (φ.app k')
  refine ⟨(Subobject.ofLE _ _ hI).val.app X z, ?_⟩
  rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app,
    ← SheafOfModules.comp_val, Subobject.ofLE_arrow]

/-- Let a quasi-coherent module `M` be a filtered colimit of quasi-coherent modules `D k`. A section
of `M` over an affine chart comes from some `D k`. -/
theorem exists_eq_of_isColimit_of_isQuasicoherentOnSite {K : Type w} [Category.{v} K]
    [IsFiltered K] {D : K ⥤ Modules.{u, u} B S hS F hF} {M : Modules.{u, u} B S hS F hF}
    (φ : D ⟶ (Functor.const K).obj M) (hc : IsColimit (Cocone.mk M φ))
    (hD : ∀ k, (D.obj k).IsQuasicoherentOnSite) (hM : M.IsQuasicoherentOnSite)
    {U : SmallEtale B S hS F}
    (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U)))
    (x : M.val.obj (op U)) :
    ∃ (k : K) (y : (D.obj k).val.obj (op U)), (φ.app k).val.app (op U) y = x := by
  have : Nonempty K := IsFiltered.nonempty
  let I : K → Subobject M := fun k ↦ imageSubobject (φ.app k)
  let N : K → M.Submodule := fun k ↦ DCAG.SheafOfModules.monoRange (I k).arrow inferInstance
  have hle {k k' : K} (g : k ⟶ k') : N k ≤ N k' := monoRange_imageSubobject_arrow_le φ g
  have hdir : Directed (· ≤ ·) N := fun k k' ↦
    ⟨IsFiltered.max k k', hle (IsFiltered.leftToMax k k'), hle (IsFiltered.rightToMax k k')⟩
  obtain ⟨k, z, hz⟩ := exists_mem_of_directed_of_locally N hdir hU x
    (SheafOfModules.mem_jointImageSieve_of_isColimit φ hc x)
    (fun V g ⟨k, y, hy⟩ ↦ ⟨k, (factorThruImageSubobject (φ.app k)).val.app _ y, by
      rwa [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app,
        ← SheafOfModules.comp_val, imageSubobject_arrow_comp]⟩)
  -- the image is quasi-coherent, and the factorization onto it is surjective on affine sections
  have hIq : (Subobject.underlying.obj (I k)).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_imageSubobject B S hS F hF
      (isClosedUnderKernels_quasicoherentSheaves B S hS F hF)
      (isClosedUnderCokernels_quasicoherentSheaves B S hS F hF) (φ.app k) (hD k) hM
  have hepi : Epi (factorThruImageSubobject (φ.app k)) := by
    dsimp [factorThruImageSubobject]
    apply epi_comp
  obtain ⟨y, hy⟩ := surjective_val_app_of_epi_of_isQuasicoherentOnSite
    (factorThruImageSubobject (φ.app k)) hepi (hD k) hIq U hU z
  refine ⟨k, y, ?_⟩
  rw [← hz, ← hy, ← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app,
    ← SheafOfModules.comp_val, imageSubobject_arrow_comp]

end AlgebraicGeometry.Space

end
