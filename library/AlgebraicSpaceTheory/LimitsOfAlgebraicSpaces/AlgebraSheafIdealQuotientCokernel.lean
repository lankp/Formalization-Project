/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/AlgebraSheafIdealQuotientCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AlgebraSheafIdealQuotientKernel
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AlgebraSheafIdealQuotientLift
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafImageQuasicoherent
public import Preliminaries.CohomologyOnSites.DerivedTensor.Interface
public import Preliminaries.ModulesOnSites.IdealSubsheafLocal
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels

/-!
# The quotient of an algebra sheaf by a sheaf of ideals is the cokernel of that ideal

Let `F` be an algebraic space, `A` a sheaf of commutative `𝒪_F`-algebras on its small étale site and
`I` a sheaf of ideals of `A`. The underlying `𝒪_F`-module of `A/I` is the cokernel of the inclusion
of `I`. If `A` and `I` are quasi-coherent, then so is `A/I`, and its sections over an affine étale
chart `W` are `A(W)/I(W)`.

## Main definitions

* `AlgebraicGeometry.Space.AlgebraSheaf.idealModule`: a sheaf of ideals of the sheaf of rings
  underlying `A`, as an `𝒪_F`-module.
* `AlgebraicGeometry.Space.AlgebraSheaf.idealQuotientShortComplex`: the short complex `I ⟶ A ⟶ A/I`
  of `𝒪_F`-modules.
* `AlgebraicGeometry.Space.AlgebraSheaf.underlyingModuleIdealQuotientCokernelIso`: the underlying
  `𝒪_F`-module of `A/I` is the cokernel of the inclusion of `I` into the underlying `𝒪_F`-module of
  `A`.

## Main results

* `AlgebraicGeometry.Space.AlgebraSheaf.kerSubmodule_underlyingModuleMap_toIdealQuotient`: the
  sectionwise kernel of the morphism of underlying modules of `A ⟶ A/I` is exactly `I`.
* `AlgebraicGeometry.Space.AlgebraSheaf.isLocallySurjective_toIdealQuotient`: the quotient morphism
  `A ⟶ A/I` is locally surjective.
* `AlgebraicGeometry.Space.AlgebraSheaf.exact_idealQuotientShortComplex`: the short complex
  `I ⟶ A ⟶ A/I` of `𝒪_F`-modules is exact.
* `AlgebraicGeometry.Space.AlgebraSheaf.isQuasicoherent_idealQuotient`: the quotient of a
  quasi-coherent algebra sheaf by a quasi-coherent sheaf of ideals is quasi-coherent.
* `AlgebraicGeometry.Space.AlgebraSheaf.surjective_toIdealQuotient_app`: the quotient morphism
  `A ⟶ A/I` is surjective on the sections over an affine étale chart, when `A` and `I` are
  quasi-coherent.
* `AlgebraicGeometry.Space.AlgebraSheaf.isFinitePresentation_idealQuotient`: the quotient of an
  algebra sheaf of finite presentation by a sheaf of ideals whose sections over the affine étale
  charts are finitely generated is of finite presentation.

## References

* [Stacks Project, Tag 082A](https://stacks.math.columbia.edu/tag/082A)
* [Stacks Project, Tag 086Z](https://stacks.math.columbia.edu/tag/086Z)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.AlgebraSheaf

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-! ### A sheaf of ideals as a submodule of the underlying module -/

/-- A sheaf of ideals of the sheaf of rings underlying `A`, as an objectwise submodule of the
underlying `𝒪_F`-module of `A`. -/
def idealValSubmodule (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf) :
    (underlyingModule A).val.Submodule where
  obj U :=
    { carrier := {x : (underlyingModule A).val.obj U | x ∈ I.obj U}
      add_mem' := fun {a b} hx hy ↦
        show a + b ∈ I.obj U from add_mem (s := I.obj U) hx hy
      zero_mem' := show (0 : (underlyingModule A).val.obj U) ∈ I.obj U from zero_mem _
      smul_mem' := fun r _ hx ↦ (I.obj U).smul_mem (A.algebraMap U r) hx }
  map _ _ hx := I.map_mem _ hx

/-- A sheaf of ideals and its submodule `idealValSubmodule` have the same sections. -/
theorem mem_idealValSubmodule (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf)
    (U : (SmallEtale B S hS F)ᵒᵖ) (x : (underlyingModule A).val.obj U) :
    x ∈ (idealValSubmodule A I).obj U ↔ x ∈ I.obj U :=
  Iff.rfl

/-- A sheaf of ideals of the sheaf of rings underlying `A`, as a submodule of the underlying
`𝒪_F`-module of `A`. -/
def idealSubmodule (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf) :
    (underlyingModule A).Submodule where
  toSubmodule := idealValSubmodule A I
  isSheaf := fun {_} s hs ↦ I.isSheaf s (by exact hs)

/-- A sheaf of ideals of the sheaf of rings underlying `A`, as an `𝒪_F`-module. -/
def idealModule (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf) :
    Modules.{u, u} B S hS F hF :=
  (idealSubmodule A I).toSheafOfModules

/-- The inclusion of a sheaf of ideals into the underlying `𝒪_F`-module of `A`. -/
def idealModuleι (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf) :
    idealModule A I ⟶ underlyingModule A :=
  (idealSubmodule A I).ι

/-- The inclusion of a sheaf of ideals is a monomorphism of `𝒪_F`-modules: it is sectionwise
injective. -/
instance (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf) :
    Mono (idealModuleι A I) :=
  inferInstanceAs (Mono (idealSubmodule A I).ι)

/-! ### The ideal is the kernel of the quotient morphism -/

/-- The sectionwise kernel of the morphism of underlying modules of `A ⟶ A/I` is exactly `I`. -/
theorem kerSubmodule_underlyingModuleMap_toIdealQuotient
    (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf) :
    idealSubmodule A I =
      _root_.SheafOfModules.kerSubmodule (underlyingModuleMap (A.toIdealQuotient I)) := by
  refine _root_.SheafOfModules.Submodule.ext (PresheafOfModules.Submodule.ext fun U ↦ ?_)
  refine SetLike.ext fun x ↦ ?_
  refine Iff.trans (mem_idealValSubmodule A I U x) ?_
  refine Iff.trans ?_ (_root_.SheafOfModules.mem_kerSubmodule _ U x).symm
  exact (toIdealQuotient_app_eq_zero_iff A I U x).symm

section Transport

variable {M N : Modules.{u, u} B S hS F hF}

/-- The inclusion of a submodule which is the sectionwise kernel of a morphism, followed by that
morphism, is zero. -/
theorem ι_comp_eq_zero_of_eq_kerSubmodule (q : M ⟶ N) (K : M.Submodule)
    (hK : K = _root_.SheafOfModules.kerSubmodule q) : K.ι ≫ q = 0 := by
  subst hK
  exact _root_.SheafOfModules.kerIota_comp q

/-- A submodule which is the sectionwise kernel of a morphism is a kernel of it in the category of
`𝒪_F`-modules. -/
def isLimitKernelForkOfEqKerSubmodule (q : M ⟶ N) (K : M.Submodule)
    (hK : K = _root_.SheafOfModules.kerSubmodule q) (w : K.ι ≫ q = 0) :
    IsLimit (KernelFork.ofι K.ι w) := by
  subst hK
  exact _root_.SheafOfModules.kerIsLimit q

end Transport

/-- The inclusion of `I` followed by the morphism of underlying modules of `A ⟶ A/I` vanishes. -/
theorem idealModuleι_comp_underlyingModuleMap (A : AlgebraSheaf.{u, u} B S hS F hF)
    (I : A.IdealSheaf) :
    idealModuleι A I ≫ underlyingModuleMap (A.toIdealQuotient I) = 0 :=
  ι_comp_eq_zero_of_eq_kerSubmodule _ _ (kerSubmodule_underlyingModuleMap_toIdealQuotient A I)

/-- The short complex `I ⟶ A ⟶ A/I` of `𝒪_F`-modules. -/
def idealQuotientShortComplex (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf) :
    ShortComplex (Modules.{u, u} B S hS F hF) :=
  ShortComplex.mk (idealModuleι A I) (underlyingModuleMap (A.toIdealQuotient I))
    (idealModuleι_comp_underlyingModuleMap A I)

/-- The inclusion of `I` is a kernel of the morphism of underlying modules of `A ⟶ A/I`. -/
def isLimitKernelForkIdealModuleι (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf) :
    IsLimit (KernelFork.ofι (idealQuotientShortComplex A I).f
      (idealQuotientShortComplex A I).zero) :=
  isLimitKernelForkOfEqKerSubmodule _ _
    (kerSubmodule_underlyingModuleMap_toIdealQuotient A I) _

/-! ### Local surjectivity of the quotient morphisms -/

/-- The quotient morphism `A ⟶ A/I` is locally surjective. -/
theorem isLocallySurjective_toIdealQuotient (A : AlgebraSheaf.{u, u} B S hS F hF)
    (I : A.IdealSheaf) :
    Presheaf.IsLocallySurjective (SmallEtale.topology B S hS F)
      (A.toIdealQuotient I).right.hom := by
  have h : Presheaf.IsLocallySurjective (SmallEtale.topology B S hS F)
      (DCAG.Sites.toQuotientPresheaf.{u, u + 1, u} I) :=
    Presheaf.isLocallySurjective_of_surjective _ _
      (DCAG.Sites.toQuotientPresheaf_app_surjective.{u, u + 1, u} I)
  change Presheaf.IsLocallySurjective _
    (DCAG.Sites.toQuotientPresheaf.{u, u + 1, u} I ≫
      toSheafify (SmallEtale.topology B S hS F)
        (DCAG.Sites.quotientPresheaf.{u, u + 1, u} I))
  infer_instance

/-- The comparison `A/I ⟶ A/I'` for `I ≤ I'` is locally surjective. -/
theorem isLocallySurjective_idealQuotientMapOfLE {A : AlgebraSheaf.{u, u} B S hS F hF}
    {I I' : A.IdealSheaf} (h : I ≤ I') :
    Presheaf.IsLocallySurjective (SmallEtale.topology B S hS F)
      (idealQuotientMapOfLE h).right.hom := by
  have h' : Presheaf.IsLocallySurjective (SmallEtale.topology B S hS F)
      (A.toIdealQuotient I').right.hom := isLocallySurjective_toIdealQuotient A I'
  refine Presheaf.isLocallySurjective_of_isLocallySurjective_fac
    (f₁ := (A.toIdealQuotient I).right.hom)
    (f₂ := (idealQuotientMapOfLE h).right.hom)
    (f₃ := (A.toIdealQuotient I').right.hom) _ ?_
  exact congrArg (fun k : A.right ⟶ (A.idealQuotient I').right ↦ k.hom)
    (congrArg Hom.right (toIdealQuotient_comp_idealQuotientMapOfLE A h))

/-- The morphism of underlying `𝒪_F`-modules of the quotient morphism `A ⟶ A/I` is an epimorphism.
-/
theorem epi_underlyingModuleMap_toIdealQuotient (A : AlgebraSheaf.{u, u} B S hS F hF)
    (I : A.IdealSheaf) :
    Epi (underlyingModuleMap (A.toIdealQuotient I)) :=
  epi_underlyingModuleMap_of_isLocallySurjective (A.toIdealQuotient I)
    (isLocallySurjective_toIdealQuotient A I)

/-! ### The underlying module of `A/I` is the cokernel of `I` -/

/-- The short complex `I ⟶ A ⟶ A/I` of `𝒪_F`-modules is exact. -/
theorem exact_idealQuotientShortComplex (A : AlgebraSheaf.{u, u} B S hS F hF)
    (I : A.IdealSheaf) : (idealQuotientShortComplex A I).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (isLimitKernelForkIdealModuleι A I)

/-- The underlying `𝒪_F`-module of `A/I` is the cokernel of the inclusion of `I` into the underlying
`𝒪_F`-module of `A`. -/
def underlyingModuleIdealQuotientCokernelIso (A : AlgebraSheaf.{u, u} B S hS F hF)
    (I : A.IdealSheaf) :
    cokernel (idealModuleι A I) ≅ underlyingModule (A.idealQuotient I) := by
  have hepig : Epi (idealQuotientShortComplex A I).g :=
    epi_underlyingModuleMap_toIdealQuotient A I
  have hmono : Mono (cokernel.desc (idealQuotientShortComplex A I).f
      (idealQuotientShortComplex A I).g (idealQuotientShortComplex A I).zero) :=
    (exact_idealQuotientShortComplex A I).mono_cokernelDesc
  have hepi : Epi (cokernel.desc (idealQuotientShortComplex A I).f
      (idealQuotientShortComplex A I).g (idealQuotientShortComplex A I).zero) :=
    epi_of_epi_fac (cokernel.π_desc (idealQuotientShortComplex A I).f
      (idealQuotientShortComplex A I).g (idealQuotientShortComplex A I).zero)
  have hiso : IsIso (cokernel.desc (idealQuotientShortComplex A I).f
      (idealQuotientShortComplex A I).g (idealQuotientShortComplex A I).zero) :=
    isIso_of_mono_of_epi _
  exact @asIso _ _ _ _ _ hiso

/-! ### Quasi-coherence of the quotient -/

/-- The quotient of a quasi-coherent algebra sheaf by a quasi-coherent sheaf of ideals is
quasi-coherent. -/
theorem isQuasicoherent_idealQuotient (A : AlgebraSheaf.{u, u} B S hS F hF)
    (I : A.IdealSheaf) (hA : A.IsQuasicoherent)
    (hI : (idealModule A I).IsQuasicoherentOnSite) :
    (A.idealQuotient I).IsQuasicoherent := by
  have h₂ : (underlyingModule A).IsQuasicoherentOnSite := hA
  exact _root_.SheafOfModules.IsQuasicoherentOnSite.of_iso
    (underlyingModuleIdealQuotientCokernelIso A I)
    (isQuasicoherentOnSite_cokernel B S hS F hF (idealModuleι A I))

/-! ### The sections of the quotient over an affine étale chart -/

/-- The quotient morphism `A ⟶ A/I` is surjective on the sections over an affine étale chart, when
`A` and `I` are quasi-coherent. -/
theorem surjective_toIdealQuotient_app (A : AlgebraSheaf.{u, u} B S hS F hF)
    (I : A.IdealSheaf) (hA : A.IsQuasicoherent)
    (hI : (idealModule A I).IsQuasicoherentOnSite) (W : SmallEtale B S hS F)
    (hW : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W)) :
    Function.Surjective ((A.toIdealQuotient I).right.hom.app (op W)).hom := by
  intro y
  obtain ⟨x, hx⟩ := surjective_val_app_of_epi_of_isQuasicoherentOnSite
    (underlyingModuleMap (A.toIdealQuotient I)) (epi_underlyingModuleMap_toIdealQuotient A I)
    hA (isQuasicoherent_idealQuotient A I hA hI) W hW y
  exact ⟨x, hx⟩

/-- The kernel of the quotient morphism on the sections over a chart is the ideal of sections of `I`
there. -/
theorem ker_toIdealQuotient_app (A : AlgebraSheaf.{u, u} B S hS F hF) (I : A.IdealSheaf)
    (U : (SmallEtale B S hS F)ᵒᵖ) :
    RingHom.ker ((A.toIdealQuotient I).right.hom.app U).hom =
      DCAG.Sites.sectionIdeal I U :=
  Ideal.ext fun a ↦ (RingHom.mem_ker).trans (toIdealQuotient_app_eq_zero_iff A I U a)

/-! ### Finite presentation of the quotient -/

/-- The quotient of an algebra sheaf of finite presentation by a sheaf of ideals whose sections over
the affine étale charts are finitely generated is of finite presentation. -/
theorem isFinitePresentation_idealQuotient (A : AlgebraSheaf.{u, u} B S hS F hF)
    (I : A.IdealSheaf) (hA : A.IsQuasicoherent)
    (hI : (idealModule A I).IsQuasicoherentOnSite) (hAfp : A.IsFinitePresentation)
    (hfg : ∀ W : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W) →
        (DCAG.Sites.sectionIdeal I (op W)).FG) :
    (A.idealQuotient I).IsFinitePresentation := by
  intro W hW
  rw [← comp_algebraMap (A.toIdealQuotient I) (op W)]
  refine RingHom.FinitePresentation.comp_surjective (hAfp W hW)
    (surjective_toIdealQuotient_app A I hA hI W hW) ?_
  rw [ker_toIdealQuotient_app]
  exact hfg W hW

end AlgebraicGeometry.Space.AlgebraSheaf

end
