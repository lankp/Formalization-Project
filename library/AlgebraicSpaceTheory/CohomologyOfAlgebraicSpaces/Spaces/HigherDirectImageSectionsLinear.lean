/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HigherDirectImageSectionsLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineBaseChangePushforwardTensor
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageSectionsOverAffineChart
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerCohomologyReesFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardBaseScalars
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsInitialForget

/-!
# The sections of a higher direct image over an affine chart as a module

## References

* [Stacks Project, Tag 08EX](https://stacks.math.columbia.edu/tag/08EX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] hasInjectiveResolutions_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Pushforward

variable {X Z : AlgebraicSpaces B S hS} (f : X ⟶ Z) {A : Type u} [CommRing A]
  (ρ : A →+* GlobalSectionRing
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))
  (φ : A →+* GlobalSectionRing
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
  (hφ : ∀ (a : A) (M : Modules.{u, u} B S hS X.1 X.2),
    (modulePushforward B S hS f).map (globalSmul _ (φ a) M) =
      globalSmul _ (ρ a) ((modulePushforward B S hS f).obj M))

include hφ in
/-- The isomorphism `Γ(Z, f_* M) ≅ Γ(X, M)` of `A`-modules, for compatible homomorphisms from `A` to
the global functions on `Z` and `X`. -/
def modulePushforwardSectionsLinearEquiv (M : Modules.{u, u} B S hS X.1 X.2) :
    (ModuleCat.restrictScalars ρ).obj
        ((globalSectionsFunctor.{u + 1, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O)).obj
            ((modulePushforward B S hS f).obj M))
      ≃ₗ[A] (ModuleCat.restrictScalars φ).obj
        ((globalSectionsFunctor.{u + 1, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj
            M) :=
  AddEquiv.toLinearEquiv
    ((globalSectionsModulePushforwardIso B S hS f).app M).addCommGroupIsoToAddEquiv
    fun r s ↦ by
      have h := modulePushforwardSectionsEquiv_naturality B S hS f (globalSmul _ (φ r) M) s
      rwa [hφ] at h

include hφ in
/-- The isomorphism `Γ(Z, f_* -) ≅ Γ(X, -)` of functors to `A`-modules. -/
def globalSectionsPushforwardRestrictIso :
    modulePushforward B S hS f ⋙ globalSectionsFunctor.{u + 1, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O) ⋙
      ModuleCat.restrictScalars ρ ≅
    globalSectionsFunctor.{u + 1, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) ⋙
      ModuleCat.restrictScalars φ :=
  NatIso.ofComponents (fun M ↦ (modulePushforwardSectionsLinearEquiv f ρ φ hφ M).toModuleIso)
    fun {M N} q ↦ by
      ext s
      exact modulePushforwardSectionsEquiv_naturality B S hS f q s

include hφ in
/-- The isomorphism of `A`-modules of the `q`-th derived functor of `Γ(Z, f_* -)` at `F` with
`H^q(X, F)`. -/
def rightDerivedPushforwardGlobalSectionsLinearEquiv (F : Modules.{u, u} B S hS X.1 X.2)
    (q : ℕ) :
    (ModuleCat.restrictScalars ρ).obj
        (((modulePushforward B S hS f ⋙ globalSectionsFunctor.{u + 1, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Z.1 Z.2).O)).rightDerived q).obj F)
      ≃ₗ[A] (ModuleCat.restrictScalars φ).obj (spaceCohomology B S hS X q |>.obj F) :=
  have := modulePushforward_additive B S hS f
  (((Functor.rightDerivedCompIso
      (modulePushforward B S hS f ⋙ globalSectionsFunctor.{u + 1, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O))
      (ModuleCat.restrictScalars ρ) q).app F).symm ≪≫
    (Functor.rightDerivedIsoOfNatIso (globalSectionsPushforwardRestrictIso f ρ φ hφ) q).app F ≪≫
    (Functor.rightDerivedCompIso (globalSectionsFunctor.{u + 1, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
      (ModuleCat.restrictScalars φ) q).app F).toLinearEquiv

end Pushforward

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For a scheme `T`, the homomorphism from `Γ(T, 𝒪_T)` to the global functions on its small étale
site, followed by the evaluation at `T`, is the identity. -/
theorem globalSectionEval_comp_baseFunctionsToGlobalSections_id (T : BigFppfOver B S hS) :
    (globalSectionEval (DCAG.SheafOfModules.Tensor.ringSheaf
      (smallEtaleRingedSite B S hS (schemeSpace T).1 (schemeSpace T).2).O)
        (op (idEtaleChart B S hS T))).comp
        (baseFunctionsToGlobalSections B S hS (𝟙 (schemeSpace T))) = RingHom.id _ := by
  refine RingHom.ext fun r ↦ ?_
  have h : yoneda.preimage ((idEtaleChart B S hS T).1.hom ≫
      (𝟙 (schemeSpace T) : schemeSpace T ⟶ schemeSpace T).hom) = 𝟙 T :=
    yoneda.map_injective (by rw [Functor.map_preimage]; ext; rfl)
  change (Scheme.Γ.map (op ((BigFppfOver.toScheme B S hS).map (yoneda.preimage
    ((idEtaleChart B S hS T).1.hom ≫
      (𝟙 (schemeSpace (B := B) (S := S) (hS := hS) T) :
        schemeSpace T ⟶ schemeSpace T).hom))))).hom r = r
  rw [h]
  exact (congrArg (fun g : (BigFppfOver.toScheme B S hS).obj T ⟶ _ ↦ g.appTop.hom r)
    ((BigFppfOver.toScheme B S hS).map_id T)).trans (by simp)

/-- For a scheme `T`, the sections of a module over the chart `T` are its global sections, as
`Γ(T, 𝒪_T)`-modules. -/
def globalSectionsIdEtaleChartLinearEquiv (T : BigFppfOver B S hS)
    (M : Modules.{u, u} B S hS (schemeSpace T).1 (schemeSpace T).2) :
    letI : Module Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)
        (M.val.obj (op (idEtaleChart B S hS T))) :=
      inferInstanceAs (Module (chartRing B S hS (schemeSpace T).1 (schemeSpace T).2
        (idEtaleChart B S hS T)) _)
    (ModuleCat.restrictScalars (baseFunctionsToGlobalSections B S hS (𝟙 (schemeSpace T)))).obj
        ((globalSectionsFunctor.{u + 1, u, u, u} (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS (schemeSpace T).1 (schemeSpace T).2).O)).obj M)
      ≃ₗ[Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)]
      (M.val.obj (op (idEtaleChart B S hS T)) : Type u) :=
  globalSectionsLinearEquivOfIsInitial _ M (op (idEtaleChart B S hS T))
    (isTerminalIdEtaleChart B S hS T).op _
    (RingHom.id Γ((BigFppfOver.toScheme B S hS).obj T, ⊤))
    (globalSectionEval_comp_baseFunctionsToGlobalSections_id T)

variable {X Y : AlgebraicSpaces B S hS}

/-- The sections over `V` of the restriction of `G` to a chart `V` are those of `G`, as
`Γ(V, 𝒪_V)`-modules. -/
def etaleModulePullbackChartSectionsLinearEquiv (V : SmallEtale B S hS Y.1)
    (G : Modules.{u, u} B S hS Y.1 Y.2) :
    letI : Module Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V), ⊤)
        (((etaleModulePullback B S hS (chartToSpace B S hS Y V)
          (isEtale_chartToSpace B S hS Y V)).obj G).val.obj
            (op (idEtaleChart B S hS ((SmallEtale.toOver B S hS Y.1).obj V)))) :=
      inferInstanceAs (Module (chartRing B S hS (chartSpace B S hS Y V).1 (chartSpace B S hS Y V).2
        (idEtaleChart B S hS ((SmallEtale.toOver B S hS Y.1).obj V))) _)
    letI : Module Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V), ⊤)
        (G.val.obj (op V)) := inferInstanceAs (Module (chartRing B S hS Y.1 Y.2 V) _)
    (((etaleModulePullback B S hS (chartToSpace B S hS Y V)
          (isEtale_chartToSpace B S hS Y V)).obj G).val.obj
            (op (idEtaleChart B S hS ((SmallEtale.toOver B S hS Y.1).obj V))) : Type u)
      ≃ₗ[Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V), ⊤)]
      (G.val.obj (op V) : Type u) :=
  letI : Module Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V), ⊤)
      (((etaleModulePullback B S hS (chartToSpace B S hS Y V)
        (isEtale_chartToSpace B S hS Y V)).obj G).val.obj
          (op (idEtaleChart B S hS ((SmallEtale.toOver B S hS Y.1).obj V)))) :=
    inferInstanceAs (Module (chartRing B S hS (chartSpace B S hS Y V).1 (chartSpace B S hS Y V).2
      (idEtaleChart B S hS ((SmallEtale.toOver B S hS Y.1).obj V))) _)
  letI : Module Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V), ⊤)
      (G.val.obj (op V)) := inferInstanceAs (Module (chartRing B S hS Y.1 Y.2 V) _)
  { toFun x := x
    invFun x := x
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv _ := rfl
    right_inv _ := rfl }

/-- Let `f : X ⟶ Y` be quasi-compact and quasi-separated, `F` quasi-coherent and `V` an affine chart
of `Y`. Then `H^q(V ×_Y X, F)` and the sections of `R^q f_* F` over `V` are isomorphic `Γ(V,
𝒪_V)`-modules. -/
def chartSectionsHigherDirectImageLinearEquiv (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) [F.IsQuasicoherentOnSite] (V : SmallEtale B S hS Y.1)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V)))
    (q : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    letI : Module Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V), ⊤)
        ((((modulePushforward B S hS f).rightDerived q).obj F).val.obj (op V)) :=
      inferInstanceAs (Module (chartRing B S hS Y.1 Y.2 V) _)
    cohomologyRes (baseFunctionsToGlobalSections B S hS
        (chartBaseChangeProjection B S hS f V :
          chartBaseChangeSpace B S hS f V ⟶ schemeSpace ((SmallEtale.toOver B S hS Y.1).obj V)))
        q ((chartBaseChangeModulePullback B S hS f V).obj F)
      ≃ₗ[Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V), ⊤)]
      ((((modulePushforward B S hS f).rightDerived q).obj F).val.obj (op V) : Type u) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := hasInjectiveResolutions_modules B S hS (chartBaseChangeSpace B S hS f V).1
    (chartBaseChangeSpace B S hS f V).2
  have := enoughInjectives_modules B S hS (chartBaseChangeTarget B S hS V).1
    (chartBaseChangeTarget B S hS V).2
  let G := ((modulePushforward B S hS f).rightDerived q).obj F
  let G' := (etaleModulePullback B S hS (chartToSpace B S hS Y V)
    (isEtale_chartToSpace B S hS Y V)).obj G
  let ρ := ModuleCat.restrictScalars
    (baseFunctionsToGlobalSections B S hS (𝟙 (schemeSpace ((SmallEtale.toOver B S hS Y.1).obj V))))
  let e₁ := rightDerivedPushforwardGlobalSectionsLinearEquiv (chartBaseChangeProjection B S hS f V)
    (baseFunctionsToGlobalSections B S hS (𝟙 (schemeSpace ((SmallEtale.toOver B S hS Y.1).obj V))))
    (baseFunctionsToGlobalSections B S hS (chartBaseChangeProjection B S hS f V :
      chartBaseChangeSpace B S hS f V ⟶ schemeSpace ((SmallEtale.toOver B S hS Y.1).obj V)))
    (fun a M ↦ modulePushforward_map_globalSmul_pullbackToGlobalFunctions B S hS
      (chartBaseChangeProjection B S hS f V :
        chartBaseChangeSpace B S hS f V ⟶ schemeSpace ((SmallEtale.toOver B S hS Y.1).obj V))
      (𝟙 _) M a)
    ((chartBaseChangeModulePullback B S hS f V).obj F) q
  let e₂ := (ρ.mapIso (cohomologyAffineChartIsoSectionsHigherDirectImage B S hS f hfqc hfqs F
    inferInstance V hV q)).toLinearEquiv
  let e₃ := globalSectionsIdEtaleChartLinearEquiv ((SmallEtale.toOver B S hS Y.1).obj V) G'
  let e₄ := etaleModulePullbackChartSectionsLinearEquiv V G
  letI : Module Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj V), ⊤)
      (G'.val.obj (op (idEtaleChart B S hS ((SmallEtale.toOver B S hS Y.1).obj V)))) :=
    inferInstanceAs (Module (chartRing B S hS (chartSpace B S hS Y V).1 (chartSpace B S hS Y V).2
      (idEtaleChart B S hS ((SmallEtale.toOver B S hS Y.1).obj V))) _)
  e₁.symm.trans (e₂.trans (e₃.trans e₄))

end AlgebraicGeometry.Space
