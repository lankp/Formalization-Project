/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StrictTransformSheafBlowupComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformIsBlowup
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleEssentialImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforwardRightExact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleUnitEpi
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedQuotientNoSupportedSections
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity

/-!
# Quotients by supported sections outside the support

Let `T` be a set of points of an algebraic space `X`, and `σ : V ⟶ X` étale with image outside `T`.
The pullback to `V` of the quotient of a module by its sections supported on `T` is an isomorphism.
If `V` is the open subspace outside a closed set `T` and the pullback of `φ` to `V` is a
monomorphism, then `φ` annihilates only sections supported on `T`.

## Main results

* `AlgebraicGeometry.Space.isIso_modulePullback_map_cokernelπ_supportedSectionsSubmodule`: the
  pullback of the quotient map is an isomorphism.
* `AlgebraicGeometry.Space.kernelSectionsSupportedIn_of_mono_modulePullback_map`: the sections that
  `φ` annihilates.

## References

* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
* [Stacks Project, Tag 0864](https://stacks.math.columbia.edu/tag/0864)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `σ : V ⟶ X` be étale with image outside `T`.  Then the restriction to `V` of the inclusion
of the sections of `M` supported on `T` is zero. -/
theorem etaleModulePullback_supportedSectionsSubmodule_ι_eq_zero
    {V X : AlgebraicSpaces B S hS} (σ : V ⟶ X) (hσ : IsEtale B S hS σ.hom)
    (T : Set (points B S hS X.1))
    (hmiss : ∀ v : points B S hS V.1, pointsMap B S hS V.1 σ.hom v ∉ T)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    (etaleModulePullback.{u, u} B S hS σ hσ).map
      (supportedSectionsSubmodule B S hS X.1 X.2 T M).ι = 0 := by
  ext U x
  set W : SmallEtale B S hS X.1 := (smallEtalePostcomp B S hS σ hσ).obj U.unop with hW
  have hWhom : W.1.hom = U.unop.1.hom ≫ σ.hom := rfl
  have hsupp : supportOfSection B S hS X.1 (moduleAddSheaf B S hS X.1 X.2 M) W x.1 = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
    have hmem := (mem_supportedSectionsSubmodule_iff B S hS X.1 X.2 T M W x.1).mp x.2 hy
    refine hmiss (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS V.1).obj U.unop)) U.unop.1.hom y) ?_
    have hcomp : pointsMap B S hS
          (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom y =
        pointsMap B S hS V.1 σ.hom (pointsMap B S hS
          (yoneda.obj ((SmallEtale.toOver B S hS V.1).obj U.unop)) U.unop.1.hom y) := by
      rw [hWhom]
      exact pointsMap_comp_apply B S hS U.unop.1.hom σ.hom y
    exact hcomp ▸ hmem
  exact eq_zero_of_supportOfSection_eq_empty
    (F := moduleAddSheaf B S hS X.1 X.2 M) W x.1 hsupp

/-- Let `σ : V ⟶ X` be étale with image outside `T`.  Then the pullback to `V` of the quotient map
of `M` by its sections supported on `T` is an isomorphism. -/
theorem isIso_modulePullback_map_cokernelπ_supportedSectionsSubmodule
    {V X : AlgebraicSpaces B S hS} (σ : V ⟶ X) (hσ : IsEtale B S hS σ.hom)
    (T : Set (points B S hS X.1))
    (hmiss : ∀ v : points B S hS V.1, pointsMap B S hS V.1 σ.hom v ∉ T)
    (M : Modules.{u, u} B S hS X.1 X.2) :
    IsIso ((modulePullback B S hS σ).map
      (cokernel.π (supportedSectionsSubmodule B S hS X.1 X.2 T M).ι)) := by
  have hcolim := (modulePullbackAdjunction B S hS σ).leftAdjoint_preservesColimits.{0, 0}
  have hleft := (modulePullbackAdjunction B S hS σ).isLeftAdjoint
  have hbiprod : PreservesBinaryBiproducts (modulePullback B S hS σ) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have hadd : (modulePullback B S hS σ).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  set ι := (supportedSectionsSubmodule B S hS X.1 X.2 T M).ι with hι
  have hzero : (modulePullback B S hS σ).map ι = 0 := by
    have hnat := (modulePullbackIsoEtaleModulePullback B S hS σ hσ).hom.naturality ι
    have h0 := etaleModulePullback_supportedSectionsSubmodule_ι_eq_zero B S hS σ hσ T hmiss M
    rw [hι, h0, comp_zero] at hnat
    have := (Iso.cancel_iso_hom_right _ _
      ((modulePullbackIsoEtaleModulePullback B S hS σ hσ).app M)).1
      (hnat.trans (zero_comp).symm)
    exact this
  have hπ := PreservesCokernel.π_iso_hom (modulePullback B S hS σ) ι
  have hiso : IsIso (cokernel.π ((modulePullback B S hS σ).map ι)) :=
    cokernel.π_of_zero hzero
  have : IsIso ((modulePullback B S hS σ).map (cokernel.π ι) ≫
      (PreservesCokernel.iso (modulePullback B S hS σ) ι).hom) := by
    rw [hπ]
    exact hiso
  exact IsIso.of_isIso_comp_right _
    (PreservesCokernel.iso (modulePullback B S hS σ) ι).hom

/-- Let `T` be a closed set of points of `X`, and `j : V ⟶ X` an étale monomorphism through which
the morphisms from schemes with image outside `T` factor.  If the pullback of `φ` to `V` is a
monomorphism, then `φ` annihilates only sections supported on `T`. -/
theorem kernelSectionsSupportedIn_of_mono_modulePullback_map
    {V X : AlgebraicSpaces B S hS} (j : V ⟶ X) (hj : IsEtale B S hS j.hom) [Mono j.hom]
    (T : Set (points B S hS X.1)) (hT : IsClosed T)
    (hfac : ∀ (a : BigFppfOver B S hS) (φ : yoneda.obj a ⟶ X.1),
      Set.range (pointsMap B S hS (yoneda.obj a) φ) ⊆ Tᶜ → ∃ ψ, ψ ≫ j.hom = φ)
    {F Q : Modules.{u, u} B S hS X.1 X.2} (φ : F ⟶ Q)
    (hmono : Mono ((modulePullback B S hS j).map φ)) :
    KernelSectionsSupportedIn B S hS X T φ := by
  have hmono' : Mono ((etaleModulePullback.{u, u} B S hS j hj).map φ) :=
    ((MorphismProperty.monomorphisms _).arrow_mk_iso_iff (Arrow.isoMk
      ((modulePullbackIsoEtaleModulePullback B S hS j hj).app F)
      ((modulePullbackIsoEtaleModulePullback B S hS j hj).app Q)
      ((modulePullbackIsoEtaleModulePullback B S hS j hj).hom.naturality φ).symm)).1 hmono
  have hinj : ∀ U : SmallEtale B S hS V.1,
      Function.Injective (φ.val.app (op ((smallEtalePostcomp B S hS j hj).obj U))) := fun U ↦
    PresheafOfModules.injective_of_mono
      ((SheafOfModules.forget _).map ((etaleModulePullback.{u, u} B S hS j hj).map φ)) (op U)
  intro W s hs
  refine sectionSupportedIn_of_restrict_eq_zero_of_imageInOpen B S hS X T hT F W s
    fun U i hi ↦ ?_
  have hrange : Set.range (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.1.hom) ⊆ Tᶜ := by
    rintro y ⟨z, rfl⟩
    have hw : yoneda.map i.hom.left ≫ W.1.hom = U.1.hom := CostructuredArrow.w i.hom
    rw [← hw, pointsMap_comp]
    exact hi z
  obtain ⟨g, hg⟩ := hfac ((SmallEtale.toOver B S hS X.1).obj U) U.1.hom hrange
  obtain ⟨U', m, e, he⟩ := exists_factorisation_smallEtalePostcomp B S hS j hj i g hg
  have h0 : F.val.map m.op s = 0 := by
    have hz : φ.val.app (op ((smallEtalePostcomp B S hS j hj).obj U'))
        (F.val.map m.op s) = 0 :=
      (PresheafOfModules.naturality_apply φ.val m.op s).trans
        ((congrArg (fun y ↦ Q.val.map m.op y) hs).trans (map_zero _))
    exact hinj U' (hz.trans (map_zero _).symm)
  have hop : i.op = m.op ≫ e.op := by rw [← he]; rfl
  exact (F.val.congr_map_apply hop s).trans
    ((F.val.map_comp_apply m.op e.op s).trans
      ((congrArg (fun y ↦ F.val.map e.op y) h0).trans (map_zero _)))

end AlgebraicGeometry.Space

end
