/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/NoetherianCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectAffine

/-!
# Coherent modules on a locally Noetherian scheme

On a locally Noetherian scheme a quasi-coherent module of finite type is coherent.  The reason is
that a quasi-coherent submodule of a quasi-coherent module of finite type is again of finite type,
since the sections over an affine open form a Noetherian module.

## Main definitions

* `specModuleMap`: the homomorphism of the sections over an affine open given by a homomorphism of
  modules.

## Main results

* `isFiniteType_of_mono`: quasi-coherent submodules of modules of finite type.
* `isFiniteType_kernel`: kernels of homomorphisms of quasi-coherent modules.
* `stacksIsCoherent_of_isQuasicoherent_of_isFiniteType`: quasi-coherent modules of finite type are
  coherent.
* `isCoherent_tilde`: the module on `Spec R` given by a finite module over a Noetherian ring is
  coherent.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01BV, 01XZ
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.SheafOfModules

/-! ### Finite type across the slice site of an open of a scheme -/

section Transport

variable {X : Scheme.{u}}

/-- A module of finite type on an open subscheme `U` is of finite type on the site of the opens in
`U`. -/
theorem isFiniteType_overEquiv_inverse (U : X.Opens) {N : U.toScheme.Modules}
    (h : SheafOfModules.IsFiniteType.{u, u, u} N) :
    SheafOfModules.IsFiniteType.{u, u, u} ((Scheme.Modules.overEquiv U).inverse.obj N) :=
  @isFiniteType_pushforward _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Opens.overEquivalence U).functor) _ _ _ _
    ((Opens.sheafRestrictSheafEquivOver (A := RingCat.{u}) U).app X.ringCatSheaf).inv
    (Iso.isIso_inv _) (Opens.sheafOfModulesEquivOverInverseUnit U X.ringCatSheaf) N h

/-- A module on the site of the opens in `U` is of finite type if the module on the open subscheme
`U` is. -/
theorem isFiniteType_of_overEquiv_functor (U : X.Opens)
    {M : SheafOfModules.{u} (X.ringCatSheaf.over U)}
    (h : SheafOfModules.IsFiniteType.{u, u, u} ((Scheme.Modules.overEquiv U).functor.obj M)) :
    SheafOfModules.IsFiniteType.{u, u, u} M := by
  have h2 := isFiniteType_overEquiv_inverse U h
  have h3 : (((Scheme.Modules.overEquiv U).functor ⋙
      (Scheme.Modules.overEquiv U).inverse).obj M).IsFiniteType := h2
  exact isFiniteType_of_iso.{u} ((Scheme.Modules.overEquiv U).unitIso.app M).symm

end Transport

end DCAG.SheafOfModules

namespace DCAG.AlgebraicGeometry.CoherentTFAE

/-! ### Monomorphisms and sections over an affine open -/

section Sections

variable {X : Scheme.{u}}

/-- On `Spec R` a monomorphism of modules is injective on global sections. -/
theorem mono_moduleSpecΓFunctor_map {R : CommRingCat.{u}} {A B : (Spec R).Modules} (g : A ⟶ B)
    [Mono g] : Mono (moduleSpecΓFunctor.map g) := by
  have happ : Mono (g.app ⊤) := by
    have hg : Mono ((Scheme.Modules.toPresheaf (Spec R)).map g) := by infer_instance
    exact (NatTrans.mono_iff_mono_app _).mp hg (Opposite.op ⊤)
  rw [ModuleCat.mono_iff_injective]
  exact fun x y hxy ↦ (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp happ hxy

/-- The homomorphism of the sections over an affine open `U` given by a homomorphism of modules. -/
noncomputable def specModuleMap {K G : X.Modules} (f : K ⟶ G) {U : X.Opens}
    (hU : IsAffineOpen U) : specModule K hU ⟶ specModule G hU :=
  moduleSpecΓFunctor.map ((Scheme.Modules.restrictFunctor hU.isoSpec.inv).map
    ((Scheme.Modules.restrictFunctor U.ι).map f))

/-- A monomorphism of modules is injective on the sections over an affine open. -/
theorem injective_specModuleMap {K G : X.Modules} (f : K ⟶ G) [Mono f] {U : X.Opens}
    (hU : IsAffineOpen U) : Function.Injective (specModuleMap f hU) := by
  have h1 : Mono ((Scheme.Modules.restrictFunctor U.ι).map f) := mono_restrictFunctor_map _ f
  have : IsOpenImmersion hU.isoSpec.inv := IsOpenImmersion.of_isIso _
  have h2 : Mono ((Scheme.Modules.restrictFunctor hU.isoSpec.inv).map
      ((Scheme.Modules.restrictFunctor U.ι).map f)) := mono_restrictFunctor_map _ _
  have h3 : Mono (specModuleMap f hU) := mono_moduleSpecΓFunctor_map _
  exact (ModuleCat.mono_iff_injective _).mp h3

/-- The sections of a quasi-coherent module of finite type over an affine open are a finite module.
-/
theorem finite_specModule_of_isFiniteType (F : X.Modules) [F.IsQuasicoherent]
    [SheafOfModules.IsFiniteType.{u, u, u} F] {U : X.Opens} (hU : IsAffineOpen U) :
    Module.Finite Γ(X, U) (specModule F hU) :=
  have : (F.restrict U.ι).IsFiniteType := isFiniteType_restrict U.ι F
  have : (specRestrict F hU).IsFiniteType := isFiniteType_restrict hU.isoSpec.inv _
  have : (specRestrict F hU).IsQuasicoherent := inferInstance
  have h : (tilde (specModule F hU)).IsFiniteType :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u} (M := specRestrict F hU)
      (asIso (specRestrict F hU).fromTildeΓ).symm
  (AlgebraicGeometry.tilde_isFiniteType_iff (specModule F hU)).mp h

end Sections

/-! ### Quasi-coherent submodules on a locally Noetherian scheme -/

section Noetherian

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- On a locally Noetherian scheme a quasi-coherent submodule of a quasi-coherent module of finite
type is of finite type. -/
theorem isFiniteType_of_mono {K G : X.Modules}
    [K.IsQuasicoherent] [G.IsQuasicoherent] [SheafOfModules.IsFiniteType.{u, u, u} G]
    (ι : K ⟶ G) [Mono ι] : SheafOfModules.IsFiniteType.{u, u, u} K := by
  have h : ∀ (U : X.Opens) (hU : IsAffineOpen U), IsFiniteTildeOn K U hU := by
    intro U hU
    have hnoeth : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    have hG : Module.Finite Γ(X, U) (specModule G hU) := finite_specModule_of_isFiniteType G hU
    have hN : _root_.IsNoetherian Γ(X, U) (specModule G hU) :=
      isNoetherian_of_isNoetherianRing_of_finite _ _
    have hfin : Module.Finite Γ(X, U) (specModule K hU) :=
      Module.Finite.of_injective (specModuleMap ι hU).hom (injective_specModuleMap ι hU)
    exact isFiniteTildeOn_of_finite_specModule K U hU hfin
  exact (isQuasicoherent_isFiniteType_of_cover_isFiniteTildeOn K
    (exists_affineOpenCover_isFiniteTildeOn K h)).2

/-- On a locally Noetherian scheme the kernel of a homomorphism from a quasi-coherent module of
finite type to a quasi-coherent module is of finite type. -/
theorem isFiniteType_kernel {G H : X.Modules} [G.IsQuasicoherent]
    [SheafOfModules.IsFiniteType.{u, u, u} G] [H.IsQuasicoherent] (φ : G ⟶ H) :
    SheafOfModules.IsFiniteType.{u, u, u} (kernel φ) :=
  isFiniteType_of_mono (K := kernel φ) (G := G) (kernel.ι φ)

end Noetherian

/-! ### The second condition of coherence over an open -/

section KernelOverOpen

variable {X : Scheme.{u}}

/-- The free module on an open subscheme `W` is the one on the site of the opens in `W`. -/
noncomputable def freeOverEquivIso (W : X.Opens) (I : Type u) :
    (free I : SheafOfModules.{u} W.toScheme.ringCatSheaf) ≅
      (Scheme.Modules.overEquiv W).functor.obj
        (free I : SheafOfModules.{u} (X.ringCatSheaf.over W)) :=
  have hpc : PreservesColimitsOfSize.{u, u} (Scheme.Modules.overEquiv W).functor := inferInstance
  have hpcd : PreservesColimitsOfShape (Discrete I) (Scheme.Modules.overEquiv W).functor :=
    hpc.preservesColimitsOfShape
  @mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _ (Scheme.Modules.overEquiv W).functor I hpcd
    (Opens.sheafOfModulesEquivOverUnit W X.ringCatSheaf).symm

variable [IsLocallyNoetherian X]

/-- Let `F` be a quasi-coherent module of finite type on a locally Noetherian scheme.  The kernel of
a homomorphism from a finite free module on an open `W` to `F|_W` is of finite type. -/
theorem isFiniteType_kernel_free_over (F : X.Modules) [F.IsQuasicoherent]
    [SheafOfModules.IsFiniteType.{u, u, u} F] (W : X.Opens) {I : Type u} [Finite I]
    (φ : (free I : SheafOfModules.{u} (X.ringCatSheaf.over W)) ⟶ F.over W) :
    SheafOfModules.IsFiniteType.{u, u, u} (kernel φ) := by
  have a : (free I : SheafOfModules.{u} W.toScheme.ringCatSheaf) ≅
      (Scheme.Modules.overEquiv W).functor.obj (free I) := freeOverEquivIso W I
  have b : (Scheme.Modules.overEquiv W).functor.obj (F.over W) ≅ F.restrict W.ι :=
    (Scheme.Modules.overFunctorEquiv W).app F
  have hq : (free (R := W.toScheme.ringCatSheaf) I).IsQuasicoherent := inferInstance
  have hqr : (F.restrict W.ι).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor W.ι F
  have hqa : ((Scheme.Modules.overEquiv W).functor.obj
      (free I : SheafOfModules.{u} (X.ringCatSheaf.over W))).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent W.toScheme.ringCatSheaf).prop_of_iso a hq
  have hfa : SheafOfModules.IsFiniteType.{u, u, u} ((Scheme.Modules.overEquiv W).functor.obj
      (free I : SheafOfModules.{u} (X.ringCatSheaf.over W))) :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u} a
  have hqb : ((Scheme.Modules.overEquiv W).functor.obj (F.over W)).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent W.toScheme.ringCatSheaf).prop_of_iso b.symm hqr
  have h1 : SheafOfModules.IsFiniteType.{u, u, u}
      (kernel ((Scheme.Modules.overEquiv W).functor.map φ)) :=
    isFiniteType_kernel _
  have h2 : SheafOfModules.IsFiniteType.{u, u, u}
      ((Scheme.Modules.overEquiv W).functor.obj (kernel φ)) :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      (M := kernel ((Scheme.Modules.overEquiv W).functor.map φ))
      (PreservesKernel.iso (Scheme.Modules.overEquiv W).functor φ).symm
  exact DCAG.SheafOfModules.isFiniteType_of_overEquiv_functor W h2

end KernelOverOpen

/-! ### The characterization of coherence -/

section Characterization

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- On a locally Noetherian scheme a quasi-coherent module of finite type is coherent. -/
theorem stacksIsCoherent_of_isQuasicoherent_of_isFiniteType (F : X.Modules) [F.IsQuasicoherent]
    [SheafOfModules.IsFiniteType.{u, u, u} F] : SheafOfModules.IsCoherent F := by
  refine DCAG.SheafOfModules.isCoherent_of_coversTop F (fun _ : PUnit.{u + 1} ↦ (⊤ : X.Opens))
    ((Opens.coversTop_iff _ _).2 (TopologicalSpace.IsOpenCover.mk (by simp)))
    (fun _ W _ ↦ ⟨DCAG.SheafOfModules.isFiniteType_over_of_isFiniteType W, ?_⟩)
  intro N σ hσ g
  have hfin := hσ
  exact DCAG.SheafOfModules.isFiniteType_kernel_of_epi_comp σ.π g
    (isFiniteType_kernel_free_over F W (σ.π ≫ g))

/-- The module on `Spec R` given by a finite module over a Noetherian ring `R` is coherent. -/
theorem isCoherent_tilde {R : CommRingCat.{u}} [IsNoetherianRing R] (M : ModuleCat.{u} R)
    [Module.Finite R M] : SheafOfModules.IsCoherent (tilde M) :=
  have : SheafOfModules.IsFiniteType.{u, u, u} (tilde M) :=
    (AlgebraicGeometry.tilde_isFiniteType_iff M).mpr inferInstance
  stacksIsCoherent_of_isQuasicoherent_of_isFiniteType _

end Characterization

end DCAG.AlgebraicGeometry.CoherentTFAE
